use crate::authn::timestamp;
use crate::{Api, Cause, Failure, Identity};
use authz::Name;
use authz::context::{ContextError, Kind, Profile, Projection, Query, Response, Scope, Snapshot};
use authz::freshness::{ReplicaState, Revision, Source};
use authz::policy::{Alert, ErrorPolicy, Policy};
use authz::server::cache::{Reuse, SharedProof};
use authz::server::{Caller, Handlers, Pin, Server};
use authz::store::Store;
use std::collections::BTreeMap;
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, SystemTime};

/// How long a client may use a context. A revocation in the meantime takes
/// effect on the server at once.
const PROOF_LIFETIME: Duration = Duration::from_secs(300);
/// The most proofs, and the most callers, that are kept, whoever asks.
const MOST_KEPT: usize = 4096;
/// The crate itself tells apart what the caller, its ceilings and the policy can
/// change. Nothing else has a part in the answers.
const CLAIMS_DIGEST: &str = "1";

/// How far a permission of a caller reaches, as far as the caller can know.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Reach {
    Nowhere,
    Somewhere,
    Everywhere,
}

/// One policy in force, with all that depends on it.
pub(crate) struct Engine {
    pub server: Server,
    pub revision: Revision,
    /// Contexts that callers with the same rights can share. They go away with
    /// the engine.
    proofs: Mutex<BTreeMap<String, SharedProof>>,
    /// What each context that was asked about holds.
    rights: Mutex<BTreeMap<String, Vec<String>>>,
}

impl Engine {
    /// Fails if the policy does not fit the API, or needs a handler that this
    /// server lacks.
    pub fn new(
        api: &Api,
        policy: Policy,
        handlers: Handlers,
        revision: Revision,
    ) -> Result<Self, Cause> {
        let projection = Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        };
        let store =
            Store::new(api.interpret()?, policy, projection).map_err(|error| error.to_string())?;
        let server = Server::register(store, handlers, ErrorPolicy::FailClosed)
            .map_err(|error| error.to_string())?;
        Ok(Self {
            server,
            revision,
            proofs: Mutex::default(),
            rights: Mutex::default(),
        })
    }

    fn snapshot(&self, caller: &Identity, now: SystemTime) -> Result<Snapshot, Failure> {
        // Another server can have published a newer policy to the same store, so
        // this one never answers a caller that has already seen more (§3.8).
        let source = Source::replica(
            self.revision.clone(),
            self.revision.epoch(),
            ReplicaState::Active,
        );
        Ok(Snapshot {
            source: source.map_err(Failure::fault)?,
            proof_expiry: timestamp(now + PROOF_LIFETIME),
            session_expiry: timestamp(caller.expiry),
        })
    }

    fn everything(&self) -> Query {
        Query {
            service: self.server.domain().to_owned(),
            anchors: vec![Name::root()],
            maximum: Profile::ScopedClaims,
            floor: None,
        }
    }

    /// Identifies all that a caller holds. There is nothing for one with an odd
    /// rule, which the operator is told about at each call.
    pub fn rights(
        &self,
        identity: &Identity,
        authority: &Caller,
        now: SystemTime,
    ) -> Result<Vec<String>, Failure> {
        let pin = self.server.pin(authority, "rights")?;
        let snapshot = self.snapshot(identity, now)?;
        Ok(pin.cache_keys(&self.everything(), &snapshot, &[], CLAIMS_DIGEST))
    }

    /// Answers callers about themselves, from the policy alone (§3.6).
    pub fn contexts(
        &self,
        context: &str,
        identity: &Identity,
        authority: &Caller,
        query: &Query,
        now: SystemTime,
    ) -> Result<Response, Failure> {
        let rights = self.rights(identity, authority, now)?;
        if !self.is_one_caller(context, rights) {
            // A client would take what one was told for the other (§3.8).
            return Err(Failure::unclear(
                "two callers have the same facts and hold different things",
            ));
        }
        let pin = self.server.pin(authority, "contexts")?;
        let snapshot = self.snapshot(identity, now)?;
        let keys = pin.cache_keys(query, &snapshot, &[], CLAIMS_DIGEST);
        let known: Vec<_> = {
            let proofs = self.proofs.lock().unwrap_or_else(PoisonError::into_inner);
            keys.iter()
                .filter_map(|key| proofs.get(key).cloned())
                .collect()
        };
        let reuse = Reuse {
            claims_digest: CLAIMS_DIGEST,
            proofs: &known,
            now: timestamp(now),
        };
        let output = pin
            .query_with_proofs(query, &snapshot, &[], reuse)
            .map_err(|error| {
                report(&error.alerts);
                match error.kind {
                    ContextError::Unavailable => Failure::Code(tonic::Code::Unavailable),
                    ContextError::Fault | ContextError::Disabled => Failure::fault(error.kind),
                    _ => Failure::invalid_argument(),
                }
            })?;
        report(output.alerts());
        self.keep(output.shared_proofs(), now);
        Ok(output.into_parts().0)
    }

    fn is_one_caller(&self, context: &str, rights: Vec<String>) -> bool {
        let mut known = self.rights.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(before) = known.get(context) {
            return *before == rights;
        }
        if known.len() >= MOST_KEPT {
            known.clear();
        }
        known.insert(context.to_owned(), rights);
        true
    }

    fn keep(&self, computed: Vec<SharedProof>, now: SystemTime) {
        let mut proofs = self.proofs.lock().unwrap_or_else(PoisonError::into_inner);
        if proofs.len() + computed.len() > MOST_KEPT {
            proofs.retain(|_, proof| !proof.expires().is_expired_at(timestamp(now)));
        }
        let room = MOST_KEPT.saturating_sub(proofs.len());
        proofs.extend(
            computed
                .into_iter()
                .take(room)
                .map(|proof| (proof.key(), proof)),
        );
    }

    /// The number of kept proofs.
    pub fn proofs(&self) -> usize {
        self.proofs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .len()
    }

    /// For a policy that decides about more than one resource. It goes by what
    /// the caller would be told, so that it shows no private rule (§3.6).
    pub fn reach(
        &self,
        pin: &Pin<'_>,
        caller: &Identity,
        key: &str,
        now: SystemTime,
    ) -> Result<Reach, Failure> {
        let output = pin
            .query_permission_contexts(&self.everything(), &self.snapshot(caller, now)?)
            .map_err(|error| Failure::fault(error.kind))?;
        let response = output.response();
        let mut reach = Reach::Nowhere;
        for context in &response.contexts {
            if context.descendants_omitted {
                reach = reach.max(Reach::Somewhere);
            }
            for group in context
                .claims
                .iter()
                .filter(|group| group.kind != Kind::Deny)
            {
                let has = |set: &authz::context::KeySet| {
                    set.id == group.key_set && set.keys.iter().any(|one| one == key)
                };
                if response.key_sets.iter().any(has) {
                    let whole = group.kind == Kind::Allow
                        && matches!(group.scope, Scope::Root)
                        && group.holes.is_empty();
                    reach = reach.max(if whole {
                        Reach::Everywhere
                    } else {
                        Reach::Somewhere
                    });
                }
            }
        }
        Ok(reach)
    }
}

/// Tells the operator, and nobody else, what is odd about the policy.
pub(crate) fn report(alerts: &[Alert]) {
    for alert in alerts {
        tracing::warn!(kind = ?alert.kind(), key = alert.key(), scope = alert.scope().as_str(), "a rule of the policy");
    }
}
