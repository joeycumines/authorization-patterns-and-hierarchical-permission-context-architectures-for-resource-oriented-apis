use authz::freshness::{
    FenceError, ReplicaState, Revision, SnapshotToken, Source, SourceError, Timestamp,
};
use authz::{Name, NameError};

use crate::corpus::{INVALID_UTF8, SEGMENTS, VALID_UNICODE};
use crate::support::{nm, text, ts};

fn fence_err(result: Result<&SnapshotToken, FenceError>, wanted: FenceError) -> bool {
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
                Name::parse(segment).unwrap().segments().len(),
                segment.split('/').count()
            );
            continue;
        }
        let result = Name::parse(segment);
        if accepted {
            let name = result.unwrap_or_else(|e| panic!("rejected {segment:?}: {e:?}"));
            assert_eq!(name.as_str(), segment, "{segment:?}");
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
            Name::from_bytes(bytes).err(),
            Some(NameError::InvalidUtf8),
            "{bytes:?}"
        );
    }
    for scalar in VALID_UNICODE {
        let bytes = scalar.as_bytes();
        assert_eq!(Name::from_bytes(bytes).unwrap().as_str().as_bytes(), bytes);
    }
}

#[test]
fn name_bounds_are_inclusive() {
    for len in [65_535, 65_536, 65_537] {
        let bytes = vec![b'a'; len];
        if len <= 65_536 {
            assert_eq!(Name::from_bytes(&bytes).unwrap().as_str().as_bytes(), bytes);
        } else {
            assert_eq!(Name::from_bytes(&bytes).err(), Some(NameError::TooLong));
        }
    }
    for count in [255, 256, 257] {
        let joined = vec!["a"; count].join("/");
        let result = Name::parse(&joined);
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
    assert_eq!(team.as_str().as_bytes(), b"companies/A/teams/B");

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
            Name::parse(bad).err(),
            Some(NameError::InvalidSegment),
            "{bad:?}"
        );
    }

    let nfc = "companies/\u{e9}".as_bytes();
    let nfd = "companies/e\u{301}".as_bytes();
    let first = Name::from_bytes(nfc).unwrap();
    let second = Name::from_bytes(nfd).unwrap();
    assert_eq!(first.as_str().as_bytes(), nfc);
    assert_eq!(second.as_str().as_bytes(), nfd);
    assert!(!first.covers(&second));
    assert!(!second.covers(&first));
}

#[test]
fn revision_tokens_round_trip_and_refuse_noncanonical_forms() {
    let revision = Revision::new("auth", 1, 9_007_199_254_740_991).unwrap();
    let token = revision.to_token();
    assert_eq!(token.as_str(), "v1:auth:1:9007199254740991");
    let parsed = token.as_str().parse::<Revision>().expect("round trip");
    assert_eq!(parsed.authority(), revision.authority());
    assert_eq!(parsed.epoch(), revision.epoch());
    assert_eq!(parsed.counter(), revision.counter());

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
            bad.parse::<Revision>().is_err(),
            "accepted malformed token {bad:?}"
        );
    }
    assert!(Revision::new("", 1, 0).is_err());
    assert!(Revision::new("a", 0, 0).is_err());
}

#[test]
fn timestamp_bounds_expiry_and_millisecond_floor() {
    assert!(Timestamp::new(-62_135_596_801, 0).is_none());
    assert!(Timestamp::new(253_402_300_800, 0).is_none());
    assert!(Timestamp::new(0, 1_000_000_000).is_none());
    let before = ts(-1, 999_999_999);
    let epoch = ts(0, 0);
    assert_eq!(before.as_millis(), -1);
    assert_eq!(epoch.as_millis(), 0);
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
    let revision = Revision::new("a", 2, 5).unwrap();
    let source = Source::replica(revision.clone(), 2, ReplicaState::Active).unwrap();
    for floor in [
        None,
        Some("v1:a:2:4"),
        Some("v1:a:1:9"),
        Some("v1:other:9:9"),
    ] {
        assert_eq!(source.fence(floor).unwrap().as_str(), "v1:a:2:5");
    }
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
    let unplaceable = Source::replica(revision.clone(), 2, ReplicaState::FloorUnplaceable).unwrap();
    assert!(unplaceable.fence(Some("v1:a:1:999")).is_ok());
    assert!(fence_err(
        unplaceable.fence(Some(&text("v1:a:2:5"))),
        FenceError::Unavailable
    ));
    let retired = Source::replica(revision.clone(), 2, ReplicaState::Retired).unwrap();
    assert!(fence_err(retired.fence(None), FenceError::Unavailable));
    assert_eq!(
        Source::replica(revision.clone(), 1, ReplicaState::Active).err(),
        Some(SourceError::InvalidEpoch)
    );
    let lagging = Source::replica(revision, 3, ReplicaState::Active).unwrap();
    assert!(fence_err(lagging.fence(None), FenceError::Unavailable));
    assert_eq!(Source::current("").err(), Some(SourceError::EmptyToken));
    assert_eq!(
        Source::current("opaque")
            .unwrap()
            .fence(Some("malformed"))
            .unwrap()
            .as_str(),
        "opaque"
    );
}

#[test]
fn snapshot_acceptance_and_non_repeating_tokens_are_exact() {
    let seen = [
        SnapshotToken::new("a").unwrap(),
        SnapshotToken::new("b").unwrap(),
    ];
    assert!(!SnapshotToken::new("a").unwrap().is_new_to(&seen));
    assert!(SnapshotToken::new("c").unwrap().is_new_to(&seen));
    assert!(SnapshotToken::new("").is_err());
    let source =
        Source::replica(Revision::new("a", 1, 2).unwrap(), 1, ReplicaState::Active).unwrap();
    assert!(source.accepts(None, "v1:a:1:2"));
    assert!(!source.accepts(None, "v1:a:1:3"));
    assert!(!source.accepts(Some("bad"), "v1:a:1:2"));
}
