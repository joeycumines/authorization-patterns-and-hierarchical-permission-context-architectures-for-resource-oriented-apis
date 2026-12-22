use authz::{Name, NameError};

#[test]
fn pattern_and_region_construction_enforce_hierarchy() {
    use authz::{Pattern, PatternError, Region, RegionError};
    for invalid in [
        "",
        "widgets/w",
        "widgets/{a}_{b}",
        "{collection}",
        "widgets/{}",
        "widgets/{x}/",
    ] {
        assert_eq!(
            Pattern::parse(invalid).err(),
            Some(PatternError::InvalidSegment)
        );
    }
    assert_eq!(
        Pattern::parse("teams/{team}/children/{team}").err(),
        Some(PatternError::RepeatedVariable)
    );
    let scope = Name::parse("teams/t").unwrap();
    let settings = Name::parse("teams/t/settings").unwrap();
    assert_eq!(
        Region::new(scope.clone(), vec![Name::parse("teams/a").unwrap()]).err(),
        Some(RegionError::InvalidHole)
    );
    let restricted = Region::new(scope, vec![settings]).unwrap();
    assert!(!restricted.intersects(&Pattern::parse("teams/{team}/settings").unwrap()));
    assert!(restricted.intersects(&Pattern::parse("teams/{team}/widgets/{widget}").unwrap()));
}

#[test]
fn reachability_requires_a_completion_within_the_name_limits() {
    use authz::{Pattern, Region};
    let pattern = Pattern::parse("a/{id}/b").unwrap();
    let prefix = |count: usize| {
        let value = format!("a/{}", "x".repeat(count));
        Name::parse(&value).unwrap()
    };
    let impossible = prefix(65_533);
    assert_eq!(impossible.as_str().len(), 65_535);
    assert!(!pattern.reaches(&impossible));
    assert!(!pattern.matches(&impossible));
    assert!(
        !Region::new(impossible, vec![])
            .unwrap()
            .intersects(&pattern)
    );

    let last = prefix(65_532);
    assert_eq!(last.as_str().len(), 65_534);
    assert!(pattern.reaches(&last));
    assert!(!pattern.matches(&last));
    assert!(
        Region::new(last.clone(), vec![])
            .unwrap()
            .intersects(&pattern)
    );

    let completion = Name::parse(&format!("a/{}/b", "x".repeat(65_532))).unwrap();
    assert_eq!(completion.as_str().len(), 65_536);
    assert!(pattern.matches(&completion));
    assert!(
        Region::new(completion.clone(), vec![])
            .unwrap()
            .intersects(&pattern)
    );
    let excluded = Region::new(last.clone(), vec![completion]).unwrap();
    assert!(!excluded.intersects(&pattern));

    let too_long_prefix = prefix(65_534);
    assert_eq!(too_long_prefix.as_str().len(), 65_536);
    assert!(!pattern.reaches(&too_long_prefix));

    let short_scope = Name::parse("a/x").unwrap();
    let deeper_hole = Name::parse("a/x/b/extra").unwrap();
    assert!(
        Region::new(short_scope, vec![deeper_hole])
            .unwrap()
            .intersects(&pattern)
    );
}

#[test]
fn open_id_holes_can_exhaust_finite_remaining_choices() {
    use authz::{Pattern, Region};
    let pattern = Pattern::parse("a/{x}/b/{y}").unwrap();
    let scope_count = 65_530;
    let scope_text = format!("a/{}", "x".repeat(scope_count));
    let scope = Name::parse(&scope_text).unwrap();
    assert_eq!(scope.as_str().len(), 65_532);
    let holes: Vec<Name> = (0u32..128)
        .filter_map(char::from_u32)
        .filter(|ch| !matches!(*ch, '.' | '-' | '%' | '/' | '\\'))
        .map(|ch| {
            let value = format!("{scope_text}/b/{ch}");
            assert_eq!(value.len(), 65_536);
            Name::parse(&value).unwrap()
        })
        .collect();
    assert_eq!(holes.len(), 123);
    assert!(pattern.reaches(&scope));
    assert!(
        Region::new(scope.clone(), holes[..122].to_vec())
            .unwrap()
            .intersects(&pattern)
    );
    assert!(
        !Region::new(scope.clone(), holes.clone())
            .unwrap()
            .intersects(&pattern)
    );

    let roomy_text = format!("a/{}", "x".repeat(scope_count - 1));
    let roomy = Name::parse(&roomy_text).unwrap();
    assert_eq!(roomy.as_str().len(), 65_531);
    let roomy_holes = holes
        .iter()
        .map(|hole| {
            let segment = hole.segments()[3].clone();
            Name::parse(&format!("{roomy_text}/b/{segment}")).unwrap()
        })
        .collect();
    assert!(
        Region::new(roomy, roomy_holes)
            .unwrap()
            .intersects(&pattern)
    );
}

#[test]
fn segment_limit_and_prefix_compatibility_are_checked_together() {
    use authz::{Pattern, Region};
    let mut pattern_parts = Vec::new();
    for i in 0..128 {
        pattern_parts.push("c".to_string());
        pattern_parts.push(format!("{{id{i}}}"));
    }
    let pattern = Pattern::parse(&pattern_parts.join("/")).unwrap();
    assert_eq!(pattern.atoms().len(), 256);
    let mut segments = Vec::new();
    for i in 0..255 {
        if i % 2 == 0 {
            segments.push("c".to_string());
        } else if i == 1 {
            segments.push("x".repeat(65_535 - 128 - 126 - 254));
        } else {
            segments.push("a".to_string());
        }
    }
    let max_scope = Name::parse(&segments.join("/")).unwrap();
    assert_eq!(max_scope.segments().len(), 255);
    assert_eq!(max_scope.as_str().len(), 65_535);
    assert!(!pattern.reaches(&max_scope));
    assert!(
        !Region::new(max_scope.clone(), vec![])
            .unwrap()
            .intersects(&pattern)
    );
    let mut smaller = segments.clone();
    smaller[1] = "x".repeat(smaller[1].len() - 1);
    let fitting = Name::parse(&smaller.join("/")).unwrap();
    assert_eq!(fitting.as_str().len(), 65_534);
    assert!(pattern.reaches(&fitting));
    assert!(
        Region::new(fitting.clone(), vec![])
            .unwrap()
            .intersects(&pattern)
    );
    let mut completed = smaller.clone();
    completed.push("z".to_string());
    let complete = Name::parse(&completed.join("/")).unwrap();
    assert_eq!(complete.as_str().len(), 65_536);
    assert!(pattern.matches(&complete));
    assert!(
        Region::new(fitting, vec![complete])
            .unwrap()
            .intersects(&pattern)
    );
}

#[test]
fn authority_stops_at_segment_boundaries() {
    let root = Name::root();
    let team = Name::parse("companies/A/teams/B").unwrap();
    assert!(root.covers(&team));
    assert!(!team.covers(&root));
    assert!(team.covers(&team));
    assert!(team.covers(&Name::parse("companies/A/teams/B/widgets/w1").unwrap()));
    assert!(!team.covers(&Name::parse("companies/A/teams/B2").unwrap()));
    assert!(!team.covers(&Name::parse("companies/A/teams/Billing/widgets/w9").unwrap()));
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
            Name::parse(name).err(),
            Some(NameError::InvalidSegment),
            "{name:?}"
        );
    }
    let nfc = "companies/\u{e9}".as_bytes();
    let nfd = "companies/e\u{301}".as_bytes();
    let a = Name::from_bytes(nfc).unwrap();
    let b = Name::from_bytes(nfd).unwrap();
    assert_eq!(a.as_str().as_bytes(), nfc);
    assert_eq!(b.as_str().as_bytes(), nfd);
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
        assert_eq!(Name::from_bytes(bytes).err(), Some(NameError::InvalidUtf8));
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
        assert_eq!(Name::from_bytes(&bytes).unwrap().as_str().as_bytes(), bytes);
    }
}

#[test]
fn count_bytes_and_segments_before_interpreting_scope() {
    for len in [65535, 65536, 65537] {
        let bytes = vec![b'a'; len];
        if len <= 65536 {
            assert_eq!(Name::from_bytes(&bytes).unwrap().as_str().as_bytes(), bytes);
        } else {
            assert_eq!(Name::from_bytes(&bytes).err(), Some(NameError::TooLong));
        }
    }
    for len in [255, 256, 257] {
        let input = vec!["a"; len].join("/");
        let result = Name::parse(&input);
        if len <= 256 {
            assert_eq!(result.unwrap().segments().len(), len);
        } else {
            assert_eq!(result.err(), Some(NameError::TooManySegments));
        }
    }
    let over = "a/".repeat(256);
    assert_eq!(Name::parse(&over).err(), Some(NameError::TooManySegments));
    assert_eq!(
        Name::from_bytes(&[over.as_bytes(), &[255]].concat()).err(),
        Some(NameError::InvalidUtf8)
    );
}
