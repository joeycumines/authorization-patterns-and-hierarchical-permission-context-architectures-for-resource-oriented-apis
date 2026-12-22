//! Optional reuse of a projection across sessions (§3.8).
//!
//! The host owns the cache and supplies its two non-wire dependencies. A
//! cache miss means **compute the projection**, not "the caller has no keys".
//! Only a successful local projection can produce a [`SharedProof`]. Never
//! cache a whole response: its token, subject and deadline belong to a session.

use super::{Alias, Pin, QueryError, QueryOutput};
use crate::Name;
use crate::context::{Context, ContextError, KeySet, Profile, Query, Response, Snapshot, Stamp};
use crate::freshness::{Revision, Timestamp, push_number};
use alloc::{string::String, vec::Vec};

/// Authenticated facts used to identify a reusable projection. A change in
/// grants, descriptor delivery, or visibility must change at least one input.
pub struct Dependencies<'a> {
    /// Authority, epoch and revision of all policy data used by this proof.
    pub revision: &'a Revision,
    /// A versioned digest of every authenticated input affecting policy:
    /// delegation, ceilings, session grants, visibility, assurance, etc.
    /// Exclude session identity and wall time. Bypass caching when you cannot
    /// bound time-dependent rules by a proof expiry.
    pub claims_digest: &'a str,
}

/// A projection without a session identifier, session deadline or reply token.
pub struct SharedProof {
    key: String,
    profile: Profile,
    key_sets: Vec<KeySet>,
    contexts: Vec<Context>,
    proof_expiry: Timestamp,
}

impl SharedProof {
    /// The storage key for this entry. It includes private authorization
    /// inputs and must not be returned to a caller.
    pub fn key(&self) -> &str {
        &self.key
    }

    /// The entry must be evicted no later than this instant.
    pub fn expires(&self) -> Timestamp {
        self.proof_expiry
    }
}

fn component(key: &mut String, part: &str) {
    push_number(key, part.len() as u64);
    key.push_str(":");
    key.push_str(part);
}

fn encode(
    service: &str,
    etag: &str,
    principal: &str,
    anchor: &Name,
    profile: Profile,
    publication: u64,
    deps: Dependencies<'_>,
) -> Option<String> {
    if service.is_empty()
        || etag.is_empty()
        || principal.is_empty()
        || deps.claims_digest.is_empty()
    {
        return None;
    }
    // Every string is length-prefixed, including the canonical anchor.
    // Only the tagged root has a zero-length spelling.
    let mut key = String::from("proof/1:");
    push_number(&mut key, publication);
    key.push_str(":");
    component(&mut key, service);
    component(&mut key, etag);
    component(&mut key, deps.revision.to_token().as_str());
    component(&mut key, principal);
    component(&mut key, deps.claims_digest);
    component(&mut key, anchor.as_str());
    key.push_str(match profile {
        Profile::GrantShaped => "grant",
        Profile::ScopedClaims => "scoped",
    });
    Some(key)
}

impl QueryOutput {
    /// Cache only one canonical anchor. An alias can move or become hidden
    /// without advancing the policy revision, and an omitted or budgeted
    /// reply must not displace a complete proof.
    pub fn shared_proof(&self, deps: Dependencies<'_>) -> Option<SharedProof> {
        let reply = &self.response;
        if !self.alerts.is_empty() || reply.contexts.len() != 1 {
            return None;
        }
        let context = &reply.contexts[0];
        if context.descendants_omitted {
            return None;
        }
        let key = match encode(
            &reply.stamp.service,
            &reply.stamp.descriptor_etag,
            &self.principal,
            &context.anchor,
            reply.profile,
            self.publication,
            deps,
        ) {
            Some(key) => key,
            None => return None,
        };
        let mut contexts = reply.contexts.clone();
        // Alias spelling belongs to the delivery, never the cached proof.
        contexts[0].requested_anchors = Vec::new();
        Some(SharedProof {
            key,
            profile: reply.profile,
            contexts,
            key_sets: reply.key_sets.clone(),
            proof_expiry: self.proof_expiry,
        })
    }
}

impl Pin<'_> {
    /// Look up only a single canonical context. Resolve indirect names
    /// afresh; any omission, ambiguity or missing dependency is a miss.
    pub fn cache_key(
        &self,
        query: &Query,
        aliases: &[Alias],
        deps: Dependencies<'_>,
    ) -> Option<String> {
        let Ok(Some((key, _))) = self.delivery(query, aliases, deps) else {
            return None;
        };
        Some(key)
    }

    fn delivery(
        &self,
        query: &Query,
        aliases: &[Alias],
        deps: Dependencies<'_>,
    ) -> Result<Option<(String, Vec<Name>)>, ContextError> {
        let store = &self.server.store;
        if matches!(store.projection, crate::context::Projection::Declarations) {
            return Err(ContextError::Disabled);
        }
        let service = crate::context::validate_query(&store.catalog, query, aliases)?;
        if !crate::alias::Aliases::Verified(aliases).valid_for_catalog(&store.catalog) {
            return Err(ContextError::Fault);
        }
        let anchors = crate::context::resolve_anchors(&store.catalog, &query.anchors, aliases)?;
        if anchors.len() != 1 || !self.authority.alerts.is_empty() {
            return Ok(None);
        }
        let Some(key) = encode(
            &service,
            &self.server.descriptor_etag,
            &self.authority.principal,
            &anchors[0].0,
            store.projection.profile(query.maximum),
            store.revision(),
            deps,
        ) else {
            return Ok(None);
        };
        Ok(Some((key, anchors[0].1.clone())))
    }

    /// Recheck a cache hit against this server and authenticated caller.
    /// `Ok(None)` is a cache miss. A replica still fences the request;
    /// a hit cannot extend a deadline or roll back a revocation.
    pub fn restamp(
        &self,
        proof: &SharedProof,
        query: &Query,
        aliases: &[Alias],
        snapshot: &Snapshot,
        deps: Dependencies<'_>,
        now: Timestamp,
    ) -> Result<Option<Response>, QueryError> {
        let (key, requested) = match self.delivery(query, aliases, deps) {
            Ok(Some(hit)) => hit,
            Ok(None) => return Ok(None),
            Err(kind) => {
                return Err(QueryError {
                    kind,
                    alerts: self.authority.alerts.clone(),
                });
            }
        };
        let expires = proof.proof_expiry.earlier(snapshot.expires());
        if key != proof.key || expires.is_expired_at(now) {
            return Ok(None);
        }
        let token = match snapshot.token(query) {
            Ok(token) => token,
            Err(kind) => {
                return Err(QueryError {
                    kind,
                    alerts: self.authority.alerts.clone(),
                });
            }
        };
        let mut contexts = proof.contexts.clone();
        contexts[0].requested_anchors = requested;
        Ok(Some(Response {
            stamp: Stamp {
                service: query.service.clone(),
                descriptor_etag: self.server.descriptor_etag.clone(),
                subject: self.authority.subject.clone(),
                token,
                expires,
            },
            profile: proof.profile,
            key_sets: proof.key_sets.clone(),
            contexts,
            discarded: 0,
        }))
    }
}
