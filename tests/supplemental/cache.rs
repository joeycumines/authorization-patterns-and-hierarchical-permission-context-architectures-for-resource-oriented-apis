//! Shared proofs retain policy evidence, never the session that fetched it.

use crate::support::*;
use authz::Name;
use authz::context::{ContextError, Profile, Snapshot};
use authz::freshness::{ReplicaState, Revision, Source};
use authz::server::{Caller, cache::Dependencies};

#[test]
fn a_cache_hit_rebuilds_alias_echoes_and_does_not_survive_publication() {
    use authz::server::{Alias, Visibility};
    let mut server = server_with(widgets_catalog(), viewer_policy(Name::root()));
    let revision = Revision::new("auth", 1, 4).unwrap();
    let deps = || Dependencies {
        revision: &revision,
        claims_digest: "reader",
    };
    let snapshot = snapshot_current("opaque", 500);
    let pin = server.pin(&caller(), "r4").unwrap();
    let old = query_for(&["aliases/old"], Profile::GrantShaped);
    let alias = |name, visibility| Alias::Resolved {
        supplied: nm(name),
        target: nm(TEAM),
        visibility,
    };
    let reply = pin
        .query_with_aliases(
            &old,
            &snapshot,
            &[alias("aliases/old", Visibility::Readable)],
        )
        .unwrap();
    let proof = reply.shared_proof(deps()).unwrap();
    let new = query_for(&["aliases/new"], Profile::GrantShaped);
    let visible = [alias("aliases/new", Visibility::Readable)];
    let hidden = [alias("aliases/new", Visibility::Hidden)];
    assert_eq!(
        pin.cache_key(&new, &visible, deps()).as_deref(),
        Some(proof.key())
    );
    let hit = pin
        .restamp(&proof, &new, &visible, &snapshot, deps(), ts(100, 0))
        .unwrap()
        .unwrap();
    assert_eq!(hit.contexts[0].requested_anchors, [nm("aliases/new")]);
    assert!(
        pin.restamp(&proof, &new, &hidden, &snapshot, deps(), ts(100, 0))
            .unwrap()
            .is_none()
    );
    server.replace_policy(authz::policy::Policy::new()).unwrap();
    let revoked = server.pin(&caller(), "r5").unwrap();
    assert!(
        revoked
            .restamp(&proof, &new, &visible, &snapshot, deps(), ts(100, 0))
            .unwrap()
            .is_none()
    );
}

#[test]
fn cache_key_is_complete_and_delimiter_safe() {
    let server = server_with(widgets_catalog(), viewer_policy(Name::root()));
    let q = query_for(&[TEAM], Profile::GrantShaped);
    let key = |principal: &str, digest: &str, epoch, counter, anchor: &str| {
        server
            .pin(
                &Caller::new(authz::server::CallerIdentity {
                    subject: principal,
                    subject_context_id: "session",
                })
                .unwrap(),
                "r1",
            )
            .unwrap()
            .cache_key(
                &query_for(&[anchor], Profile::GrantShaped),
                &[],
                Dependencies {
                    revision: &Revision::new("auth", epoch, counter).unwrap(),
                    claims_digest: digest,
                },
            )
    };
    let base = key("alice", "a:b", 1, 2, TEAM).unwrap();
    assert_eq!(base, key("alice", "a:b", 1, 2, TEAM).unwrap());
    for other in [
        key("alice:a", "b", 1, 2, TEAM),
        key("alice", "a:b", 2, 2, TEAM),
        key("alice", "a:b", 1, 3, TEAM),
        key("alice", "a:b", 1, 2, CHILD),
    ] {
        assert_ne!(base, other.unwrap());
    }
    assert!(key("alice", "", 1, 2, TEAM).is_none());
    // Service and ETag come from the server; revision syntax, the anchor
    // and the profile cannot be omitted from the typed inputs.
    let other = server_with(get_catalog(), viewer_policy(Name::root()));
    let revision = Revision::new("auth", 1, 2).unwrap();
    assert_ne!(
        base,
        other
            .pin(&caller(), "r1")
            .unwrap()
            .cache_key(
                &q,
                &[],
                Dependencies {
                    revision: &revision,
                    claims_digest: "a:b",
                }
            )
            .unwrap()
    );
}

#[test]
fn hit_uses_the_new_session_token_and_the_earliest_expiry() {
    let server = server_with(widgets_catalog(), viewer_policy(Name::root()));
    let q = query_for(&[TEAM], Profile::GrantShaped);
    let revision = Revision::new("auth", 1, 2).unwrap();
    let deps = || Dependencies {
        revision: &revision,
        claims_digest: "viewer",
    };
    let source = |token, session_expiry| Snapshot {
        source: Source::current(token).unwrap(),
        proof_expiry: ts(100, 0),
        session_expiry: ts(session_expiry, 0),
    };
    let first = server
        .query_permission_contexts(&caller(), &q, &source("first", 25))
        .unwrap();
    let proof = first.shared_proof(deps()).unwrap();
    assert_eq!(
        proof.key(),
        server
            .pin(&caller(), "r1")
            .unwrap()
            .cache_key(&q, &[], deps())
            .unwrap()
    );
    assert!(proof.expires() == ts(100, 0));
    let alice = Caller::new(authz::server::CallerIdentity {
        subject: "alice",
        subject_context_id: "new session",
    })
    .unwrap();
    for (session, end) in [(50, 50), (500, 100)] {
        let reply = server
            .pin(&alice, "r1")
            .unwrap()
            .restamp(
                &proof,
                &q,
                &[],
                &source("fresh", session),
                deps(),
                ts(30, 0),
            )
            .unwrap()
            .unwrap();
        assert_eq!(reply.stamp.subject, "new session");
        assert_eq!(reply.stamp.token, "fresh");
        assert_eq!(reply.stamp.descriptor_etag, server.descriptor_etag());
        assert!(reply.stamp.expires == ts(end, 0));
        assert_eq!(reply.key_sets[0].keys, first.response().key_sets[0].keys);
    }
    let next = source("fresh", 500);
    assert!(
        server
            .pin(&alice, "r1")
            .unwrap()
            .restamp(&proof, &q, &[], &next, deps(), ts(100, 0))
            .unwrap()
            .is_none()
    );
    assert!(
        server
            .pin(
                &Caller::new(authz::server::CallerIdentity {
                    subject: "bob",
                    subject_context_id: "s"
                })
                .unwrap(),
                "r1"
            )
            .unwrap()
            .restamp(&proof, &q, &[], &next, deps(), ts(30, 0))
            .unwrap()
            .is_none()
    );
    assert!(
        server
            .pin(&alice, "r1")
            .unwrap()
            .restamp(
                &proof,
                &q,
                &[],
                &next,
                Dependencies {
                    revision: &revision,
                    claims_digest: "changed",
                },
                ts(30, 0)
            )
            .unwrap()
            .is_none()
    );
    let mut fenced = q;
    fenced.floor = Some("v1:auth:1:8".into());
    let lagging = Snapshot {
        source: Source::replica(revision.clone(), 1, ReplicaState::Active).unwrap(),
        ..next
    };
    assert_eq!(
        server
            .pin(&alice, "r1")
            .unwrap()
            .restamp(&proof, &fenced, &[], &lagging, deps(), ts(30, 0))
            .err()
            .unwrap()
            .kind,
        ContextError::Unavailable
    );
}
