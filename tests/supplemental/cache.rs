//! A cached proof answers as a computation would, and holds nothing of the
//! session that computed it (§3.8).

use crate::support::*;
use authz::Name;
use authz::context::{ContextError, Profile, Projection, Query, Response, Snapshot};
use authz::descriptor::AccessClass;
use authz::freshness::{ReplicaState, Revision, Source};
use authz::policy::{Ceiling, ErrorPolicy, Grant, Policy, ScopedCeiling, Selection};
use authz::server::cache::{Reuse, SharedProof};
use authz::server::{Alias, Caller, CallerIdentity, ResolvedGrants, Server, Visibility};

const OTHER_TEAM: &str = "companies/A/teams/B2";

fn session(subject: &str, context: &str) -> Caller {
    Caller::new(CallerIdentity {
        subject,
        subject_context_id: context,
    })
    .unwrap()
}

fn revision(epoch: u64, counter: u64) -> Revision {
    Revision::new("auth", epoch, counter).unwrap()
}

fn snapshot(token: &str, revision: Revision, proof: i64, session: i64) -> Snapshot {
    Snapshot {
        source: Source::current_at(token, revision).unwrap(),
        proof_expiry: ts(proof, 0),
        session_expiry: ts(session, 0),
    }
}

fn reuse<'a>(proofs: &'a [SharedProof], now: i64) -> Reuse<'a> {
    Reuse {
        claims_digest: "digest",
        proofs,
        now: ts(now, 0),
    }
}

fn alias(supplied: &str, target: &str, visibility: Visibility) -> Alias {
    Alias::Resolved {
        supplied: nm(supplied),
        target: nm(target),
        visibility,
    }
}

/// What the reply says besides when it expires.
fn told(reply: &Response) -> Vec<u8> {
    let mut reply = reply.clone();
    reply.stamp.expires = ts(0, 0);
    reply.encode_protobuf()
}

/// A company reader who may also update one team, but not the widgets below
/// another. So the anchors below differ in their claims and share key sets.
fn mixed() -> Server {
    let mut policy = viewer_policy(nm("companies/A"));
    let update = || vec![class_selector(AccessClass::Update)];
    policy.assign_subject("alice", permit(nm(TEAM), update()));
    policy.assign_subject("alice", permit(nm(OTHER_TEAM), update()));
    policy.assign_subject("alice", forbid(nm(OTHER_TEAM), vec![read_selector()]));
    indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed)
}

#[test]
fn a_reply_does_not_depend_on_what_the_cache_holds() {
    let server = mixed();
    let anchors = ["companies/A", "companies/A/teams/me", OTHER_TEAM, TEAM];
    let query = query_for(&anchors, Profile::ScopedClaims);
    let aliases = [alias("companies/A/teams/me", TEAM, Visibility::Readable)];
    let first = snapshot("first", revision(1, 4), 100, 40);
    let pin = server.pin(&session("alice", "one"), "r1").unwrap();
    let output = pin
        .query_with_proofs(&query, &first, &aliases, reuse(&[], 0))
        .unwrap();
    let proofs = output.shared_proofs();
    let keys = pin.cache_keys(&query, &first, &aliases, "digest");
    assert_eq!(keys.len(), 3);
    assert_eq!(
        proofs.iter().map(SharedProof::key).collect::<Vec<_>>(),
        keys
    );
    assert!(proofs.iter().all(|proof| proof.expires() == ts(100, 0)));

    // Another session of the same person, with any part of that in its cache.
    let next = snapshot("next", revision(1, 4), 200, 300);
    let pin = server.pin(&session("alice", "two"), "r1").unwrap();
    let fresh = pin.query_with_aliases(&query, &next, &aliases).unwrap();
    assert_eq!(fresh.response().stamp.subject, "two");
    assert_eq!(fresh.response().stamp.token, "next");
    for held in 0..8 {
        let parts = [(0, 1), (1, 2), (2, 4)];
        let held: Vec<_> = parts
            .iter()
            .filter(|(_, bit)| held & bit != 0)
            .map(|(i, _)| proofs[*i].clone())
            .collect();
        let output = pin
            .query_with_proofs(&query, &next, &aliases, reuse(&held, 50))
            .unwrap();
        assert_eq!(told(output.response()), told(fresh.response()));
        let end = if held.is_empty() { 200 } else { 100 };
        assert!(output.response().stamp.expires == ts(end, 0));
        // It offers what it computed, and nothing that it was given.
        let new: Vec<_> = output
            .shared_proofs()
            .iter()
            .map(SharedProof::key)
            .collect();
        let mut missing = keys.clone();
        missing.retain(|key| !held.iter().any(|proof| proof.key() == *key));
        assert_eq!(new, missing);
    }
}

#[test]
fn an_entry_that_does_not_fit_is_ignored() {
    let mut server = server_with(widgets_catalog(), viewer_policy(Name::root()));
    let query = query_for(&["companies/A/teams/me"], Profile::GrantShaped);
    let readable = [alias("companies/A/teams/me", TEAM, Visibility::Readable)];
    let at = |counter| snapshot("t", revision(1, counter), 100, 100);
    let alice = session("alice", "s");
    let pin = server.pin(&alice, "r1").unwrap();
    let output = pin
        .query_with_proofs(&query, &at(4), &readable, reuse(&[], 0))
        .unwrap();
    let proofs = output.shared_proofs();
    let used = |server: &Server, caller: &Caller, snapshot: &Snapshot, aliases: &[Alias], reuse| {
        let pin = server.pin(caller, "r1").unwrap();
        let output = pin
            .query_with_proofs(&query, snapshot, aliases, reuse)
            .unwrap();
        let fresh = pin.query_with_aliases(&query, snapshot, aliases).unwrap();
        assert_eq!(told(output.response()), told(fresh.response()));
        output.shared_proofs().is_empty()
    };
    assert!(used(&server, &alice, &at(4), &readable, reuse(&proofs, 99)));
    // It has expired, or belongs to another revision, person or digest.
    assert!(!used(
        &server,
        &alice,
        &at(4),
        &readable,
        reuse(&proofs, 100)
    ));
    assert!(!used(&server, &alice, &at(5), &readable, reuse(&proofs, 0)));
    let bob = session("bob", "s");
    assert!(!used(&server, &bob, &at(4), &readable, reuse(&proofs, 0)));
    let other = Reuse {
        claims_digest: "other",
        ..reuse(&proofs, 0)
    };
    assert!(!used(&server, &alice, &at(4), &readable, other));
    // The same name now leads elsewhere, or may not be seen to lead anywhere.
    let moved = [alias(
        "companies/A/teams/me",
        OTHER_TEAM,
        Visibility::Readable,
    )];
    assert!(!used(&server, &alice, &at(4), &moved, reuse(&proofs, 0)));
    let hidden = [alias("companies/A/teams/me", TEAM, Visibility::Hidden)];
    let pin = server.pin(&alice, "r1").unwrap();
    let reply = pin
        .query_with_proofs(&query, &at(4), &hidden, reuse(&proofs, 0))
        .unwrap();
    assert!(reply.response().contexts.is_empty());
    assert!(pin.cache_keys(&query, &at(4), &hidden, "digest").is_empty());
    // A new policy may have been published before the host moved its revision.
    server.replace_policy(Policy::new()).unwrap();
    assert!(!used(&server, &alice, &at(4), &readable, reuse(&proofs, 0)));
}

/// Two sessions of one person with the same claims digest, where one is
/// limited. Whatever the host forgot to digest, they never share a proof.
#[test]
fn what_a_session_adds_to_the_policy_is_part_of_the_key() {
    let server = server_with(suite_catalog(), viewer_policy(nm("companies/A")));
    let query = query_for(&[TEAM], Profile::GrantShaped);
    let now = snapshot("t", revision(1, 1), 100, 100);
    let none = || Ceiling::Restricted(Vec::new());
    let site = |scope: &str| ScopedCeiling {
        scope: nm(scope),
        ceiling: none(),
    };
    let get = |scope: &str| permit(nm(scope), vec![operation_selector("get")]);
    let roles = |names: &[&str]| {
        let names = names.iter().map(|name| text(name)).collect();
        Grant::permit(nm(TEAM), Selection::Roles(names))
    };
    let with = |grants: Vec<Grant>| caller().with_grants(ResolvedGrants::Supplement(grants));
    let callers = [
        caller(),
        caller().with_ceiling(read_only_ceiling()),
        caller().with_ceiling(none()),
        caller().with_scoped_ceilings(vec![site("companies/A")]),
        caller().with_scoped_ceilings(vec![site(OTHER_TEAM), site("companies/A")]),
        caller().with_grants(ResolvedGrants::Replace(Vec::new())),
        caller().with_grants(ResolvedGrants::Replace(vec![get(TEAM)])),
        with(vec![get(TEAM)]),
        with(vec![get(OTHER_TEAM)]),
        with(vec![get(TEAM), get(OTHER_TEAM)]),
        with(vec![get(TEAM).with_ceiling(none())]),
        with(vec![permit(nm(TEAM), vec![read_selector()])]),
        with(vec![roles(&["viewer"])]),
        with(vec![roles(&["viewer", "viewer"])]),
    ];
    let mut proofs = Vec::new();
    for caller in &callers {
        let pin = server.pin(caller, "r1").unwrap();
        let output = pin
            .query_with_proofs(&query, &now, &[], reuse(&proofs, 0))
            .unwrap();
        let fresh = pin.query_permission_contexts(&query, &now).unwrap();
        assert_eq!(told(output.response()), told(fresh.response()));
        let new = output.shared_proofs();
        assert_eq!(new.len(), 1);
        proofs.extend(new);
    }
    let keys = |server: &Server, digest: &str, revision, anchor: &str, maximum| {
        let pin = server.pin(&caller(), "r1").unwrap();
        let now = snapshot("t", revision, 100, 100);
        pin.cache_keys(&query_for(&[anchor], maximum), &now, &[], digest)
    };
    let shaped = Profile::GrantShaped;
    let base = keys(&server, "a:b", revision(1, 1), TEAM, shaped);
    assert_eq!(base, keys(&server, "a:b", revision(1, 1), TEAM, shaped));
    // This server offers one profile, whichever the query allows.
    assert_eq!(
        base,
        keys(&server, "a:b", revision(1, 1), TEAM, Profile::ScopedClaims)
    );
    let api = server_with(widgets_catalog(), viewer_policy(nm("companies/A")));
    for other in [
        keys(&server, "a", revision(1, 1), TEAM, shaped),
        keys(&server, "a:b", revision(2, 1), TEAM, shaped),
        keys(&server, "a:b", revision(1, 2), TEAM, shaped),
        keys(&server, "a:b", revision(1, 1), OTHER_TEAM, shaped),
        keys(&api, "a:b", revision(1, 1), TEAM, shaped),
    ] {
        assert_eq!(other.len(), 1);
        assert_ne!(base, other);
    }
}

#[test]
fn a_key_stays_short_however_much_a_session_adds() {
    let server = server_with(suite_catalog(), viewer_policy(nm("companies/A")));
    let query = query_for(&[TEAM], Profile::GrantShaped);
    let now = snapshot("t", revision(1, 1), 100, 100);
    let key = |grants: usize| {
        let grants =
            (0..grants).map(|i| permit(nm(&format!("companies/{i}")), vec![read_selector()]));
        let caller = caller().with_grants(ResolvedGrants::Supplement(grants.collect()));
        let pin = server.pin(&caller, "r1").unwrap();
        pin.cache_keys(&query, &now, &[], "digest").remove(0)
    };
    assert_eq!(key(1).len(), key(1_000).len());
    assert_ne!(key(999), key(1_000));
}

#[test]
fn a_reply_that_cannot_be_shared_offers_no_proof() {
    let server = server_with(suite_catalog(), viewer_policy(Name::root()));
    let query = query_for(&[TEAM], Profile::GrantShaped);
    let offers = |server: &Server, caller: &Caller, now: &Snapshot, digest: &str| {
        let pin = server.pin(caller, "r1").unwrap();
        let reuse = Reuse {
            claims_digest: digest,
            ..reuse(&[], 0)
        };
        let output = pin.query_with_proofs(&query, now, &[], reuse).unwrap();
        assert_eq!(output.response().contexts.len(), 1);
        let keys = pin.cache_keys(&query, now, &[], digest);
        (keys.len(), output.shared_proofs().len())
    };
    let now = snapshot("t", revision(1, 1), 100, 100);
    assert_eq!(offers(&server, &caller(), &now, "digest"), (1, 1));
    // Without a digest, or a source that names its revision, nothing says
    // what the proof depends on.
    assert_eq!(offers(&server, &caller(), &now, ""), (0, 0));
    let unnamed = snapshot_current("t", 100);
    assert_eq!(offers(&server, &caller(), &unnamed, "digest"), (0, 0));
    let plain = server.query_permission_contexts(&caller(), &query, &now);
    assert!(plain.unwrap().shared_proofs().is_empty());

    // Claims were withheld, so the proof says less than another reply might.
    let below = permit(nm(CHILD), vec![read_selector()]);
    let budget = |descendant_budget| {
        let mode = Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget,
        };
        let mut policy = viewer_policy(Name::root());
        policy.assign_subject("alice", below.clone());
        let store = authz::store::Store::new(suite_catalog(), policy, mode).unwrap();
        Server::register(store, suite_handlers(), ErrorPolicy::FailClosed).unwrap()
    };
    assert_eq!(offers(&budget(None), &caller(), &now, "digest"), (1, 1));
    assert_eq!(offers(&budget(Some(0)), &caller(), &now, "digest"), (1, 0));

    // An alert must reach the operator each time the rule that raises it counts.
    let unnamed = forbid(nm("companies/A/teams/C"), vec![read_selector()]);
    let unnamed = unnamed.when("suspended").unwrap();
    let alerting = caller().with_grants(ResolvedGrants::Supplement(vec![unnamed]));
    let indexed = budget(None);
    assert!(!indexed.pin(&alerting, "r1").unwrap().alerts().is_empty());
    assert_eq!(offers(&indexed, &alerting, &now, "digest"), (0, 0));
}

#[test]
fn a_cached_proof_does_not_get_a_query_past_its_checks() {
    let server = server_with(widgets_catalog(), viewer_policy(Name::root()));
    let query = query_for(&[TEAM], Profile::GrantShaped);
    let replica = |state| Snapshot {
        source: Source::replica(revision(1, 2), 1, state).unwrap(),
        ..snapshot("t", revision(1, 2), 100, 100)
    };
    let active = replica(ReplicaState::Active);
    let pin = server.pin(&caller(), "r1").unwrap();
    let ask = |query: &Query, now: &Snapshot, proofs: &[SharedProof]| {
        pin.query_with_proofs(query, now, &[], reuse(proofs, 0))
    };
    let proofs = ask(&query, &active, &[]).unwrap().shared_proofs();
    let hit = ask(&query, &active, &proofs).unwrap();
    assert!(hit.shared_proofs().is_empty());
    assert_eq!(hit.response().stamp.token, "v1:auth:1:2");

    let fails = |query: &Query, now: &Snapshot| ask(query, now, &proofs).err().unwrap().kind;
    let retired = replica(ReplicaState::Retired);
    assert_eq!(fails(&query, &retired), ContextError::Unavailable);
    let mut ahead = query_for(&[TEAM], Profile::GrantShaped);
    ahead.floor = Some("v1:auth:1:8".into());
    assert_eq!(fails(&ahead, &active), ContextError::Unavailable);
    let mut foreign = query_for(&[TEAM], Profile::GrantShaped);
    foreign.service = "other.example".into();
    assert_eq!(fails(&foreign, &active), ContextError::InvalidQuery);
    assert!(pin.cache_keys(&foreign, &active, &[], "digest").is_empty());
}
