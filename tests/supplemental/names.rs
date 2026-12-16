use authz::freshness::{
    CacheKey, FenceError, Revision, SessionStamp, SharedProof, Source, Timestamp, accept_snapshot,
    non_repeating, restamp,
};
use authz::{Name, NameError};

use crate::corpus::{INVALID_UTF8, SEGMENTS, VALID_UNICODE};
use crate::support::{nm, text, ts};

fn fence_err(result: Result<authz::Text, FenceError>, wanted: FenceError) -> bool {
    match result {
        Ok(_) => false,
        Err(error) => error == wanted,
    }
}

#[test]
fn segment_grammar_corpus_matches_the_written_predicate() {
    for &(segment, accepted) in SEGMENTS {
        if segment.contains('/') && segment != "/" {
            // A slash separates names; it is never part of one segment.
            assert_eq!(
                Name::parse(segment.as_bytes()).unwrap().segments().len(),
                segment.split('/').count()
            );
            continue;
        }
        let result = Name::parse(segment.as_bytes());
        if accepted {
            let name = result.unwrap_or_else(|e| panic!("rejected {segment:?}: {e:?}"));
            assert_eq!(name.to_bytes(), segment.as_bytes(), "{segment:?}");
            assert_eq!(name.segments().len(), 1);
        } else {
            assert_eq!(result.err(), Some(NameError::InvalidSegment), "{segment:?}");
        }
    }
}

#[test]
fn names_reject_malformed_utf8_without_repair() {
    for bytes in INVALID_UTF8 {
        assert_eq!(
            Name::parse(bytes).err(),
            Some(NameError::InvalidUtf8),
            "{bytes:?}"
        );
    }
    for scalar in VALID_UNICODE {
        let bytes = scalar.as_bytes();
        assert_eq!(Name::parse(bytes).unwrap().to_bytes(), bytes);
    }
}

#[test]
fn name_bounds_are_inclusive() {
    for len in [65_535, 65_536, 65_537] {
        let bytes = vec![b'a'; len];
        if len <= 65_536 {
            assert_eq!(Name::parse(&bytes).unwrap().to_bytes(), bytes);
        } else {
            assert_eq!(Name::parse(&bytes).err(), Some(NameError::TooLong));
        }
    }
    for count in [255, 256, 257] {
        let joined = vec!["a"; count].join("/");
        let result = Name::parse(joined.as_bytes());
        if count <= 256 {
            assert_eq!(result.unwrap().segments().len(), count);
        } else {
            assert_eq!(result.err(), Some(NameError::TooManySegments));
        }
    }
}

#[test]
fn hierarchy_matching_stops_at_segment_boundaries_and_keeps_unicode_distinct() {
    let root = Name::root();
    let team = nm("companies/A/teams/B");
    let child = nm("companies/A/teams/B/widgets/w1");
    let sibling = nm("companies/A/teams/B2/widgets/w1");
    assert!(root.covers(&team));
    assert!(team.covers(&team));
    assert!(team.covers(&child));
    assert!(!child.covers(&team));
    assert!(!team.covers(&sibling));
    assert_eq!(team.to_bytes(), b"companies/A/teams/B");

    for bad in [
        "",
        "/",
        "companies/A/",
        "/companies/A",
        "companies//A",
        "companies/.",
        "companies/..",
        "companies/A/teams/-",
        "companies/A/teams/B/%2E%2E/C",
        "companies/A%252Fteams/B",
        "companies/A\\teams/B",
    ] {
        assert_eq!(
            Name::parse(bad.as_bytes()).err(),
            Some(NameError::InvalidSegment),
            "{bad:?}"
        );
    }

    let nfc = "companies/\u{e9}".as_bytes();
    let nfd = "companies/e\u{301}".as_bytes();
    let first = Name::parse(nfc).unwrap();
    let second = Name::parse(nfd).unwrap();
    assert_eq!(first.to_bytes(), nfc);
    assert_eq!(second.to_bytes(), nfd);
    assert!(!first.covers(&second));
    assert!(!second.covers(&first));
}

#[test]
fn revision_tokens_round_trip_and_refuse_noncanonical_forms() {
    let revision = Revision {
        authority: text("auth"),
        epoch: 1,
        counter: 9_007_199_254_740_991,
    };
    let token = revision.token().expect("valid revision");
    assert_eq!(token.as_bytes(), b"v1:auth:1:9007199254740991");
    let parsed = Revision::parse_token(&token).expect("round trip");
    assert_eq!(parsed.authority.as_bytes(), revision.authority.as_bytes());
    assert_eq!(parsed.epoch, revision.epoch);
    assert_eq!(parsed.counter, revision.counter);

    for bad in [
        "",
        "v1::1:0",
        "v1:a:0:0",
        "v1:a:01:0",
        "v1:a:1:00",
        "v1:a:1",
        "v1:a:1:0:0",
        "v2:a:1:0",
        "v1:a:b:0",
        "v1:a:1:b",
        "v1:a:9007199254740992:0",
        "v1:a:1:9007199254740992",
        "v1:a b:1:0",
        "v1:a\u{00a0}b:1:0",
        "v1:a\u{1680}b:1:0",
        "v1:a\u{2009}b:1:0",
        "v1:a\u{202f}b:1:0",
        "v1:a\u{205f}b:1:0",
        "v1:a\u{3000}b:1:0",
        "v1:a\u{feff}b:1:0",
        "v1:a\u{000b}b:1:0",
        "v1:a\u{200a}b:1:0",
    ] {
        assert!(
            Revision::parse_token(&text(bad)).is_none(),
            "accepted malformed token {bad:?}"
        );
    }
    assert!(
        Revision {
            authority: text(""),
            epoch: 1,
            counter: 0,
        }
        .token()
        .is_none()
    );
    assert!(
        Revision {
            authority: text("a"),
            epoch: 0,
            counter: 0,
        }
        .token()
        .is_none()
    );
}

#[test]
fn timestamp_bounds_expiry_and_millisecond_floor() {
    assert!(Timestamp::new(-62_135_596_801, 0).is_none());
    assert!(Timestamp::new(253_402_300_800, 0).is_none());
    assert!(Timestamp::new(0, 1_000_000_000).is_none());
    let before = ts(-1, 999_999_999);
    let epoch = ts(0, 0);
    assert_eq!(before.millis(), -1);
    assert_eq!(epoch.millis(), 0);
    assert!(before.earlier(epoch) == before);
    assert!(epoch.earlier(before) == before);
    assert!(before.is_expired_at(before));
    assert!(before.is_expired_at(epoch));
    assert!(!epoch.is_expired_at(before));
    assert!(ts(0, 1).is_expired_at(ts(0, 1)));
    assert!(!ts(0, 1).is_expired_at(ts(0, 0)));
}

#[test]
fn source_fencing_orders_floors_epochs_and_retirement() {
    let revision = Revision {
        authority: text("a"),
        epoch: 2,
        counter: 5,
    };
    let source = Source::Replica {
        revision: revision.clone(),
        current_epoch: 2,
        retired: false,
        floor_placeable: true,
    };
    assert_eq!(source.fence(None).ok().unwrap().as_bytes(), b"v1:a:2:5");
    assert_eq!(
        source
            .fence(Some(&text("v1:a:2:4")))
            .ok()
            .unwrap()
            .as_bytes(),
        b"v1:a:2:5"
    );
    assert_eq!(
        source
            .fence(Some(&text("v1:a:1:9")))
            .ok()
            .unwrap()
            .as_bytes(),
        b"v1:a:2:5"
    );
    assert_eq!(
        source
            .fence(Some(&text("v1:other:9:9")))
            .ok()
            .unwrap()
            .as_bytes(),
        b"v1:a:2:5"
    );
    assert!(fence_err(
        source.fence(Some(&text("v1:a:2:6"))),
        FenceError::Unavailable
    ));
    assert!(fence_err(
        source.fence(Some(&text("v1:a:3:0"))),
        FenceError::Unavailable
    ));
    assert!(fence_err(
        source.fence(Some(&text("v1:a:2:x"))),
        FenceError::InvalidFloor
    ));
    let unplaceable = Source::Replica {
        revision: revision.clone(),
        current_epoch: 2,
        retired: false,
        floor_placeable: false,
    };
    assert!(fence_err(
        unplaceable.fence(Some(&text("v1:a:2:5"))),
        FenceError::Unavailable
    ));
    let retired = Source::Replica {
        revision: revision.clone(),
        current_epoch: 2,
        retired: true,
        floor_placeable: true,
    };
    assert!(fence_err(retired.fence(None), FenceError::Unavailable));
    let lagging = Source::Replica {
        revision,
        current_epoch: 3,
        retired: false,
        floor_placeable: true,
    };
    assert!(fence_err(lagging.fence(None), FenceError::Unavailable));
    assert!(fence_err(
        Source::Current { token: text("") }.fence(None),
        FenceError::InvalidSource
    ));
    assert_eq!(
        Source::Current {
            token: text("opaque")
        }
        .fence(Some(&text("malformed")))
        .ok()
        .unwrap()
        .as_bytes(),
        b"opaque"
    );
}

#[test]
fn cache_keys_require_every_component_and_ignore_the_session() {
    let key = CacheKey {
        service: Some(text("widgets.example")),
        descriptor_etag: Some(text("\"e\"")),
        authority: Some(text("a")),
        epoch: Some(1),
        dependency_revision: Some(2),
        principal: Some(text("alice")),
        claims_digest: Some(text("d")),
        anchor: Some(nm("companies/A")),
        profile: Some(text("ScopedClaims")),
    };
    let first = key.build().unwrap();
    let second = key.build().unwrap();
    assert_eq!(first.as_bytes(), second.as_bytes());
    assert!(first.as_bytes().contains(&b'a'));

    for missing in 0..9 {
        let mut broken = CacheKey {
            service: key.service.clone(),
            descriptor_etag: key.descriptor_etag.clone(),
            authority: key.authority.clone(),
            epoch: key.epoch,
            dependency_revision: key.dependency_revision,
            principal: key.principal.clone(),
            claims_digest: key.claims_digest.clone(),
            anchor: key.anchor.clone(),
            profile: key.profile.clone(),
        };
        match missing {
            0 => broken.service = None,
            1 => broken.descriptor_etag = None,
            2 => broken.authority = None,
            3 => broken.epoch = None,
            4 => broken.dependency_revision = None,
            5 => broken.principal = None,
            6 => broken.claims_digest = None,
            7 => broken.anchor = None,
            _ => broken.profile = None,
        }
        assert!(broken.build().is_none(), "missing field {missing}");
    }
}

#[test]
fn shared_proofs_restamp_with_the_earlier_expiry_and_require_every_field() {
    let proof = SharedProof {
        snapshot_token: Some(text("v1:a:1:1")),
        descriptor_etag: text("etag"),
        proof_expiry: ts(100, 0),
    };
    let session = SessionStamp {
        subject_context: Some(text("alice/session")),
        snapshot_token: Some(text("fresh-token")),
        descriptor_etag: Some(text("etag")),
        session_expiry: ts(50, 0),
    };
    let (subject, token, etag, expires) = restamp(&proof, &session).unwrap();
    assert_eq!(subject.as_bytes(), b"alice/session");
    assert_eq!(token.as_bytes(), b"fresh-token");
    assert_eq!(etag.as_bytes(), b"etag");
    assert!(expires == ts(50, 0));
    let later = SessionStamp {
        session_expiry: ts(500, 0),
        ..SessionStamp {
            subject_context: session.subject_context.clone(),
            snapshot_token: session.snapshot_token.clone(),
            descriptor_etag: session.descriptor_etag.clone(),
            session_expiry: ts(50, 0),
        }
    };
    assert!(restamp(&proof, &later).unwrap().3 == ts(100, 0));
    let missing = SessionStamp {
        subject_context: None,
        snapshot_token: Some(text("fresh")),
        descriptor_etag: None,
        session_expiry: ts(50, 0),
    };
    assert!(restamp(&proof, &missing).is_none());
}

#[test]
fn snapshot_acceptance_and_non_repeating_tokens_are_exact() {
    let seen = [text("a"), text("b")];
    assert!(!non_repeating(&seen, &text("a")));
    assert!(non_repeating(&seen, &text("c")));
    assert!(!non_repeating(&seen, &text("")));
    let source = Source::Replica {
        revision: Revision {
            authority: text("a"),
            epoch: 1,
            counter: 2,
        },
        current_epoch: 1,
        retired: false,
        floor_placeable: true,
    };
    assert!(accept_snapshot(None, &source, &text("v1:a:1:2")));
    assert!(!accept_snapshot(None, &source, &text("v1:a:1:3")));
    assert!(!accept_snapshot(
        Some(&text("bad")),
        &source,
        &text("v1:a:1:2")
    ));
}
