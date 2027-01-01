//! Optional reuse of projections across sessions (§3.8).
//!
//! The host owns the cache. It looks up [`Pin::cache_keys`], answers with
//! [`Pin::query_with_proofs`], and stores [`QueryOutput::shared_proofs`]. A
//! miss is computed, so a reply never depends on what the cache holds. Never
//! cache a whole response: its token, subject and deadline belong to a session.

use super::{
    Alias, Authority, Caller, Pin, QueryError, QueryOutput, ResolvedGrants, Server, digest,
};
use crate::Name;
use crate::context::{self, Group, KeySet, Profile, Query, Snapshot};
use crate::freshness::{Timestamp, push_number};
use crate::policy::spelling;
use alloc::{string::String, vec::Vec};

/// What the host supplies to answer from its cache.
pub struct Reuse<'a> {
    /// A versioned digest of every authenticated input that affects policy:
    /// delegation, visibility, assurance and so on. Exclude session identity
    /// and wall time. Leave it empty to bypass the cache, as you must where
    /// no proof expiry bounds a time-dependent rule.
    pub claims_digest: &'a str,
    /// What the cache holds under [`Pin::cache_keys`]. An entry stored for
    /// another query, caller or revision is ignored, and so is an expired one.
    pub proofs: &'a [SharedProof],
    /// The time by the server's clock.
    pub now: Timestamp,
}

/// What one canonical anchor grants, without a session identifier, session
/// deadline, reply token or requested spelling.
///
/// Only [`QueryOutput::shared_proofs`] makes one, so a cache cannot hold a
/// claim that no query computed:
/// ```compile_fail,E0451
/// use authz::{Name, server::cache::SharedProof};
/// fn moved(proof: SharedProof, anchor: Name) -> SharedProof {
///     SharedProof { anchor, ..proof }
/// }
/// ```
#[derive(Clone)]
pub struct SharedProof {
    basis: String,
    anchor: Name,
    claims: Vec<Group>,
    key_sets: Vec<KeySet>,
    expires: Timestamp,
}

impl SharedProof {
    /// The storage key of this entry. It includes private authorization
    /// inputs and must not be returned to a caller.
    pub fn key(&self) -> String {
        entry_key(&self.basis, &self.anchor)
    }

    /// The entry must be evicted no later than this instant.
    pub fn expires(&self) -> Timestamp {
        self.expires
    }

    pub(crate) fn claims(&self) -> &[Group] {
        &self.claims
    }

    pub(crate) fn key_sets(&self) -> &[KeySet] {
        &self.key_sets
    }
}

/// The tagged root alone has an empty spelling.
fn entry_key(basis: &String, anchor: &Name) -> String {
    let mut key = basis.clone();
    spelling::text(&mut key, anchor.as_str());
    key
}

fn entry_keys(basis: &String, anchors: &[(Name, Vec<Name>)]) -> Vec<String> {
    let mut keys = Vec::new();
    for anchor in anchors {
        keys.push(entry_key(basis, &anchor.0));
    }
    keys
}

/// The entry that settles this anchor, if there is one.
pub(crate) fn find(
    proofs: &[SharedProof],
    basis: &String,
    anchor: &Name,
    now: Timestamp,
) -> Option<usize> {
    if basis.is_empty() {
        return None;
    }
    let mut i = 0;
    while i < proofs.len() {
        let proof = &proofs[i];
        if proof.basis == *basis && proof.anchor == *anchor && !proof.expires.is_expired_at(now) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Everything besides the stored policy that decides a caller's rules. A key
/// holds only a digest of it, since a session may supply thousands of grants.
pub(super) fn session(caller: &Caller) -> String {
    let mut out = String::new();
    spelling::ceiling(&mut out, &caller.credential);
    spelling::sites(&mut out, &caller.sites);
    match &caller.grants {
        ResolvedGrants::Replace(grants) => {
            out.push_str("=");
            spelling::grants(&mut out, grants);
        }
        ResolvedGrants::Supplement(grants) => {
            out.push_str("+");
            spelling::grants(&mut out, grants);
        }
    }
    out
}

/// Everything besides its anchor that a proof depends on, or an empty text if
/// something is missing. An alert must reach the operator each time, so
/// nothing that raised one is reused.
pub(super) fn basis(
    server: &Server,
    authority: &Authority,
    profile: Profile,
    snapshot: &Snapshot,
    claims_digest: &str,
) -> String {
    let empty = String::new();
    let Some(service) = server.store.catalog.api_service() else {
        return empty;
    };
    let Some(revision) = snapshot.source.revision() else {
        return empty;
    };
    if claims_digest.is_empty() || !authority.alerts.is_empty() {
        return empty;
    }
    let mut basis = String::from("proof/2:");
    push_number(&mut basis, server.store.revision());
    basis.push_str(":");
    spelling::text(&mut basis, service);
    spelling::text(&mut basis, &server.descriptor_etag);
    spelling::text(&mut basis, revision.to_token().as_str());
    spelling::text(&mut basis, &authority.principal);
    spelling::text(&mut basis, &digest::quoted(authority.session.as_bytes()));
    spelling::text(&mut basis, claims_digest);
    basis.push_str(match profile {
        Profile::GrantShaped => "g",
        Profile::ScopedClaims => "s",
    });
    basis
}

impl QueryOutput {
    /// What this reply computed and another session may reuse. That excludes
    /// a context which withholds claims, and every reply that raised alerts,
    /// has no claims digest or whose source has no revision.
    pub fn shared_proofs(&self) -> Vec<SharedProof> {
        let mut proofs = Vec::new();
        if self.basis.is_empty() {
            return proofs;
        }
        for &i in self.computed.iter() {
            let context = &self.response.contexts[i];
            if context.descendants_omitted {
                continue;
            }
            let mut key_sets = Vec::new();
            let claims = context::renumber(&context.claims, &self.response.key_sets, &mut key_sets);
            proofs.push(SharedProof {
                basis: self.basis.clone(),
                anchor: context.anchor.clone(),
                claims,
                key_sets,
                expires: self.proof_expiry,
            });
        }
        proofs
    }
}

impl Pin<'_> {
    /// The storage keys of what a reply to this query can reuse, one for each
    /// canonical anchor. There are none if nothing can be reused, and none for
    /// an invalid query.
    pub fn cache_keys(
        &self,
        query: &Query,
        snapshot: &Snapshot,
        aliases: &[Alias],
        claims_digest: &str,
    ) -> Vec<String> {
        let store = &self.server.store;
        let Ok(anchors) = context::anchors(&store.catalog, query, aliases, &store.projection)
        else {
            return Vec::new();
        };
        let profile = store.projection.profile(query.maximum);
        let basis = basis(
            self.server,
            &self.authority,
            profile,
            snapshot,
            claims_digest,
        );
        if basis.is_empty() {
            return Vec::new();
        }
        entry_keys(&basis, &anchors)
    }

    /// Answer like [`Self::query_with_aliases`], reusing what the cache holds
    /// for each anchor and computing the rest. The reply expires no later than
    /// anything it reuses. The source still fences it, so a cached entry can
    /// neither roll back a revocation nor outlive its deadline.
    pub fn query_with_proofs(
        &self,
        query: &Query,
        snapshot: &Snapshot,
        aliases: &[Alias],
        reuse: Reuse<'_>,
    ) -> Result<QueryOutput, QueryError> {
        let profile = self.server.store.projection.profile(query.maximum);
        let basis = basis(
            self.server,
            &self.authority,
            profile,
            snapshot,
            reuse.claims_digest,
        );
        self.server.project(
            &self.authority,
            query,
            snapshot,
            aliases,
            basis,
            reuse.proofs,
            reuse.now,
        )
    }
}
