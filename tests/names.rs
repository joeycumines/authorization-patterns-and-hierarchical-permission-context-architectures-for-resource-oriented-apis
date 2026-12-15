use authz::{Name, NameError};

#[test]
fn authority_stops_at_segment_boundaries() {
    let root = Name::root();
    let team = Name::parse(b"companies/A/teams/B").unwrap();
    assert!(root.covers(&team));
    assert!(!team.covers(&root));
    assert!(team.covers(&team));
    assert!(team.covers(&Name::parse(b"companies/A/teams/B/widgets/w1").unwrap()));
    assert!(!team.covers(&Name::parse(b"companies/A/teams/B2").unwrap()));
    assert!(!team.covers(&Name::parse(b"companies/A/teams/Billing/widgets/w9").unwrap()));
}

#[test]
fn no_normalization_or_implicit_root() {
    for name in [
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
            Name::parse(name.as_bytes()).err(),
            Some(NameError::InvalidSegment),
            "{name:?}"
        );
    }
    let nfc = "companies/\u{e9}".as_bytes();
    let nfd = "companies/e\u{301}".as_bytes();
    let a = Name::parse(nfc).unwrap();
    let b = Name::parse(nfd).unwrap();
    assert_eq!(a.to_bytes(), nfc);
    assert_eq!(b.to_bytes(), nfd);
    assert!(!a.covers(&b));
    assert!(!b.covers(&a));
}

#[test]
fn reject_malformed_utf8_without_repair() {
    for bytes in [
        &[0x80][..],
        &[0xc0, 0xaf],
        &[0xe0, 0x9f, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xf0, 0x8f, 0x80, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf5, 0x80, 0x80, 0x80],
        &[0xc2],
        &[0xe1, 0x80],
        &[0xf1, 0x80, 0x80],
    ] {
        assert_eq!(Name::parse(bytes).err(), Some(NameError::InvalidUtf8));
    }
    for scalar in [
        '\u{80}',
        '\u{800}',
        '\u{d7ff}',
        '\u{e000}',
        '\u{10000}',
        '\u{10ffff}',
    ] {
        let bytes = scalar.to_string().into_bytes();
        assert_eq!(Name::parse(&bytes).unwrap().to_bytes(), bytes);
    }
}

#[test]
fn count_bytes_and_segments_before_interpreting_scope() {
    for len in [65535, 65536, 65537] {
        let bytes = vec![b'a'; len];
        if len <= 65536 {
            assert_eq!(Name::parse(&bytes).unwrap().to_bytes(), bytes);
        } else {
            assert_eq!(Name::parse(&bytes).err(), Some(NameError::TooLong));
        }
    }
    for len in [255, 256, 257] {
        let input = vec!["a"; len].join("/");
        let result = Name::parse(input.as_bytes());
        if len <= 256 {
            assert_eq!(result.unwrap().segments().len(), len);
        } else {
            assert_eq!(result.err(), Some(NameError::TooManySegments));
        }
    }
}
