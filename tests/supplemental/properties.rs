use proptest::prelude::*;

use authz::context::{decode_response_protobuf, decode_response_protojson};
use authz::descriptor::Catalog;
use authz::freshness::Revision;
use authz::request::Gateway;
use authz::{Atom, Name, Pattern, Region, Text};

use crate::corpus::{
    REQUEST_JSON_CASES, request_binary_cases, response_json_cases, response_json_seeds,
    timestamp_response_json,
};
use crate::support::*;

fn name_from_parts(parts: &[u8]) -> Option<Name> {
    let mut bytes = Vec::new();
    for (index, &part) in parts.iter().enumerate() {
        if index != 0 {
            bytes.push(b'/');
        }
        bytes.push(match part % 3 {
            0 => b'A',
            1 => b'B',
            _ => b'C',
        });
    }
    if bytes.is_empty() {
        return Some(Name::root());
    }
    Name::parse(&bytes).ok()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn arbitrary_bytes_parse_as_names_without_panicking_or_mutating(
        bytes in prop::collection::vec(any::<u8>(), 0..96)
    ) {
        let result = Name::parse(&bytes);
        if let Ok(name) = result {
            prop_assert_eq!(name.to_bytes(), bytes.clone());
            prop_assert!(Name::parse(&name.to_bytes()).is_ok());
        }
    }

    #[test]
    fn arbitrary_tokens_parse_without_panicking(bytes in prop::collection::vec(any::<u8>(), 0..64)) {
        if let Ok(text) = Text::parse(&bytes)
            && let Some(revision) = Revision::parse_token(&text)
        {
            prop_assert!(revision.token().is_some());
        }
    }

    #[test]
    fn arbitrary_descriptor_sets_never_panic(bytes in prop::collection::vec(any::<u8>(), 0..192)) {
        let _ = Catalog::interpret(&bytes, "etag.v1.WidgetService");
        let _ = Catalog::interpret(&bytes, "widgets.v1.WidgetService");
    }

    #[test]
    fn arbitrary_response_bytes_never_panic(bytes in prop::collection::vec(any::<u8>(), 0..192)) {
        let _ = decode_response_protobuf(&bytes);
        let _ = decode_response_protojson(&bytes);
    }

    #[test]
    fn pattern_and_region_predicates_match_the_segment_definition(
        pattern_bits in prop::collection::vec(any::<u8>(), 0..6),
        name_parts in prop::collection::vec(any::<u8>(), 0..6),
    ) {
        let pattern = Pattern {
            atoms: pattern_bits
                .iter()
                .enumerate()
                .map(|(i, byte)| if byte & 1 == 0 {
                    Atom::Literal(text(match (byte >> 1) % 3 {
                        0 => "A",
                        1 => "B",
                        _ => "C",
                    }))
                } else {
                    Atom::Id(text(&format!("id{i}")))
                })
                .collect(),
        };
        let Some(name) = name_from_parts(&name_parts) else { return Ok(()); };
        let segments: Vec<&str> = name
            .segments()
            .iter()
            .map(|seg| match seg.as_bytes() {
                b"A" => "A",
                b"B" => "B",
                _ => "C",
            })
            .collect();
        let expected = pattern.atoms.len() == segments.len()
            && pattern.atoms.iter().zip(segments.iter()).all(|(atom, segment)| {
                match atom {
                    Atom::Literal(lit) => lit.as_bytes() == segment.as_bytes(),
                    Atom::Id(_) => true,
                }
            });
        prop_assert_eq!(pattern.matches(&name), expected);

        let hole_parts = &pattern_bits[..pattern_bits.len().min(1)];
        let holes = if hole_parts.first().is_some_and(|b| b & 2 == 0) && !name.segments().is_empty() {
            vec![Name::parse(name.segments()[0].as_bytes()).unwrap()]
        } else {
            vec![]
        };
        let region = Region {
            scope: if name.segments().len() > 1 { Name::parse(name.segments()[0].as_bytes()).unwrap() } else { Name::root() },
            holes,
        };
        let expected_covers = region.scope.covers(&name)
            && region.holes.iter().all(|hole| !hole.covers(&name));
        prop_assert_eq!(region.covers(&name), expected_covers);
        if pattern.matches(&name) && region.covers(&name) {
            prop_assert!(region.intersects(&pattern));
        }
    }

    #[test]
    fn gateway_templates_and_targets_do_not_panic(
        template in "[a-zA-Z0-9_/{}*=:.-]{0,48}",
        target in "[a-zA-Z0-9_/{}?=&%.:-]{0,48}",
    ) {
        let template = text(&format!("/{template}"));
        let method = text("GET");
        let rpc = text("rpc");
        if let Some(gateway) = Gateway::parse(&method, &rpc, &template) {
            let target = text(&format!("/{target}"));
            let result = gateway.normalize(&method, &target, &[], &[]);
            if result.ok {
                prop_assert!(result.error.is_none());
            }
        }
    }

    #[test]
    fn mutating_response_json_seeds_never_panics(
        seed in 0usize..1024,
        byte in any::<u8>(),
        position in any::<usize>(),
    ) {
        let seeds = response_json_seeds();
        let mut mutated = seeds[seed % seeds.len()].clone();
        if !mutated.is_empty() {
            let at = position % mutated.len();
            mutated[at] ^= byte;
        }
        let _ = decode_response_protojson(&mutated);
    }

    #[test]
    fn mutating_response_json_seeds_can_round_trip_when_accepted(
        seed in 0usize..1024,
        byte in any::<u8>(),
        position in any::<usize>(),
    ) {
        let seeds = response_json_seeds();
        let mut mutated = seeds[seed % seeds.len()].clone();
        if !mutated.is_empty() {
            let at = position % mutated.len();
            mutated[at] ^= byte;
        }
        if let Ok(response) = decode_response_protojson(&mutated) {
            let pb = authz::context::encode_response_protobuf(&response);
            let decoded = decode_response_protobuf(&pb);
            prop_assert!(decoded.is_ok());
        }
    }

    #[test]
    fn timestamps_in_corpus_envelopes_round_trip_when_accepted(index in 0usize..64, value in "[0-9T:.+Z-]{0,32}") {
        let json = timestamp_response_json(&value);
        let _ = decode_response_protojson(json.as_bytes());
        let seeds = crate::corpus::TIMESTAMPS;
        let case = &seeds[index % seeds.len()];
        let known = timestamp_response_json(case.value);
        let result = decode_response_protojson(known.as_bytes());
        if case.millis.is_some() {
            if !case.value.contains('+') {
                let response = result.map_err(|_| TestCaseError::fail(format!("rejected {}", case.value)))?;
                prop_assert_eq!(response.stamp.expires.millis(), case.millis.unwrap());
            }
        } else {
            prop_assert!(result.is_err());
        }
    }
}

#[test]
fn deterministic_corpus_mutations_are_total() {
    // Response JSON: truncation, appended bytes, and single-byte flips at
    // boundaries for every seed.
    for (_, json, _) in response_json_cases() {
        let bytes = json.as_bytes();
        let _ = decode_response_protojson(&[]);
        let _ = decode_response_protojson(bytes);
        for cut in [1, bytes.len() / 2, bytes.len().saturating_sub(1)] {
            let _ = decode_response_protojson(&bytes[..cut.min(bytes.len())]);
        }
        let mut appended = bytes.to_vec();
        appended.push(0xff);
        let _ = decode_response_protojson(&appended);
        for at in [0, bytes.len().saturating_sub(1)] {
            if let Some(byte) = bytes.get(at) {
                let mut flipped = bytes.to_vec();
                flipped[at] = byte ^ 0x20;
                let _ = decode_response_protojson(&flipped);
            }
        }
    }

    // Descriptor fixture bytes: every truncation near a record boundary and
    // representative bit flips must return a typed error or catalog, never
    // panic.
    let fds = SUITE_PB;
    let _ = Catalog::interpret(&[], SUITE_SERVICE);
    let _ = Catalog::interpret(fds, SUITE_SERVICE);
    for cut in [1, 7, 16, fds.len() / 2, fds.len() - 1] {
        let _ = Catalog::interpret(&fds[..cut.min(fds.len())], SUITE_SERVICE);
    }
    for at in [0usize, 10, fds.len() / 3, fds.len().saturating_sub(10)] {
        if let Some(byte) = fds.get(at) {
            let mut flipped = fds.to_vec();
            flipped[at] = byte ^ 0x80;
            let _ = Catalog::interpret(&flipped, SUITE_SERVICE);
        }
    }

    // Corpus requests through the server entry point.
    let suite = server_with(suite_catalog(), viewer_policy(Name::root()));
    for &(_, request, _) in REQUEST_JSON_CASES {
        let bytes = request.as_bytes();
        let _ = suite.authorize(&caller(), &json_call(SUITE_GET, request), "r1");
        let mut flipped = bytes.to_vec();
        if let Some(last) = flipped.last_mut() {
            *last ^= 0x01;
        }
        if let Ok(text) = std::str::from_utf8(&flipped) {
            let _ = suite.authorize(&caller(), &json_call(SUITE_GET, text), "r1");
        }
    }
    let edition = server_with(edition_catalog(), {
        let mut policy = authz::store::Policy::empty();
        policy.assign(
            "alice",
            authz::policy::Grant::permit(
                Name::root(),
                authz::policy::Selection::Selectors(vec![authz::policy::Selector::class(
                    "wire.example/Widget",
                    authz::descriptor::AccessClass::Read,
                )]),
            ),
        );
        policy
    });
    for (_, body, _) in request_binary_cases() {
        let _ = edition.authorize(
            &caller(),
            &call("wire.v1.WidgetService/GetWidget", body.clone()),
            "r1",
        );
        if !body.is_empty() {
            let _ = edition.authorize(
                &caller(),
                &call(
                    "wire.v1.WidgetService/GetWidget",
                    body[..body.len() - 1].to_vec(),
                ),
                "r1",
            );
        }
    }
}
