//! Permission contexts for many sessions of one user, computed once (§3.8),
//! under the plan that each tenant has bought (§3.3).

use std::collections::HashMap;

use authz::Name;
use authz::client::{Client, Delivery, Offer, Retention, Verdict};
use authz::context::{Profile, Query, Snapshot};
use authz::descriptor::{AccessClass, Catalog};
use authz::freshness::{Revision, Source};
use authz::policy::{Ceiling, Limit, ResourceType, ScopedCeiling};
use authz::request::Encoding;
use authz::server::cache::{Reuse, SharedProof};
use authz::server::{Caller, CallerIdentity, Server};

type Cache = HashMap<String, SharedProof>;

/// Alice as one of her sessions, in a tenant whose plan may be read-only.
fn session(id: &str, read_only: bool) -> Caller {
    let alice = Caller::new(CallerIdentity {
        subject: "alice",
        subject_context_id: id,
    })
    .unwrap();
    if !read_only {
        return alice;
    }
    alice.with_scoped_ceilings(vec![ScopedCeiling {
        scope: "companies/A".parse().unwrap(),
        ceiling: Ceiling::Restricted(vec![Limit {
            resource: ResourceType::Any,
            class: AccessClass::Read,
        }]),
    }])
}

/// The reply as bytes, and how many contexts it had to compute.
fn answer(server: &Server, caller: &Caller, query: &Query, cache: &mut Cache) -> (Vec<u8>, usize) {
    // One database holds the policy, so its version is the revision.
    let revision = Revision::new("primary", 1, 7).unwrap();
    let snapshot = Snapshot {
        source: Source::current_at("v1:primary:1:7", revision).unwrap(),
        proof_expiry: super::at(2_000),
        session_expiry: super::at(1_500),
    };
    let digest = "claims/1";
    let pin = server.pin(caller, "r42").unwrap();
    let keys = pin.cache_keys(query, &snapshot, &[], digest);
    let found: Vec<_> = keys
        .iter()
        .filter_map(|key| cache.get(key).cloned())
        .collect();
    let reuse = Reuse {
        claims_digest: digest,
        proofs: &found,
        now: super::at(1_000),
    };
    let output = pin.query_with_proofs(query, &snapshot, &[], reuse).unwrap();
    super::tell_operator(output.alerts());
    let computed = output.shared_proofs();
    let count = computed.len();
    cache.extend(computed.into_iter().map(|proof| (proof.key(), proof)));
    (output.response().encode_protobuf(), count)
}

pub fn run(server: &Server, descriptors: &[u8], service: &str) {
    let mut cache = Cache::new();
    let mut tab = |id: &str, read_only: bool| {
        let catalog = Catalog::interpret(descriptors, service).unwrap();
        let mut client = Client::new(catalog, id, Retention::Multi).unwrap();
        let team: Name = "companies/A/teams/B".parse().unwrap();
        let (query, ticket) = client.dispatch(vec![team], Profile::ScopedClaims).unwrap();
        let (bytes, computed) = answer(server, &session(id, read_only), &query, &mut cache);
        let reply = Delivery::RawBytes {
            encoding: Encoding::Protobuf,
            bytes,
        };
        assert!(client.finish(ticket, reply, super::at(1_000)).accepted());
        let update = super::patch(client.catalog(), "/v1/companies/A/teams/B/widgets/w1");
        let offer = client
            .at(super::at(1_000))
            .offer(update.as_call(), &Ceiling::Unrestricted);
        (computed, matches!(offer, Ok(Offer::Atomic(Verdict::Allow))))
    };
    assert_eq!(tab("alice/1", false), (1, true));
    assert_eq!(tab("alice/2", false), (0, true));
    // Another plan is another proof.
    assert_eq!(tab("alice/3", true), (1, false));
    assert_eq!(tab("alice/4", true), (0, false));
}
