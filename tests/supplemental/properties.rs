use authz::context::Response;
use authz::descriptor::Catalog;
use authz::freshness::Revision;
use authz::request::Gateway;
use authz::{Atom, Name, Pattern, Region};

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
    Name::from_bytes(&bytes).ok()
}

// Reproducible streams, including every length below the test bound. Use
// separate streams for correlated inputs, so equal lengths don't force
// identical contents.
fn samples(seed: u64, bound: usize) -> impl Iterator<Item = Vec<u8>> {
    let mut state = seed;
    (0..512).map(move |case| {
        (0..case % bound)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect()
    })
}

#[test]
fn arbitrary_bytes_parse_as_names_without_panicking_or_mutating() {
    for bytes in samples(1, 96) {
        let result = Name::from_bytes(&bytes);
        if let Ok(name) = result {
            assert_eq!(name.as_str().as_bytes(), bytes);
            assert_eq!(Name::parse(name.as_str()).unwrap(), name);
        }
    }
}

#[test]
fn arbitrary_tokens_parse_without_panicking() {
    for bytes in samples(2, 64) {
        if let Ok(text) = String::from_utf8(bytes)
            && let Ok(revision) = text.parse::<Revision>()
        {
            assert_eq!(revision.to_token().as_str(), text);
        }
    }
}

#[test]
fn arbitrary_descriptor_sets_never_panic() {
    for bytes in samples(3, 192) {
        let _ = Catalog::interpret(&bytes, "etag.v1.WidgetService");
        let _ = Catalog::interpret(&bytes, "widgets.v1.WidgetService");
    }
}

#[test]
fn arbitrary_response_bytes_never_panic() {
    for bytes in samples(4, 192) {
        let _ = Response::decode_protobuf(&bytes);
        let _ = Response::decode_protojson(&bytes);
    }
}

#[test]
fn pattern_and_region_predicates_match_the_segment_definition() {
    for (pattern_bits, name_parts) in samples(5, 6).zip(samples(6, 7)) {
        let mut path = String::from("A");
        for (i, byte) in pattern_bits.iter().enumerate() {
            path.push('/');
            if i % 2 == 0 {
                path.push_str(&format!("{{id{i}}}"));
            } else {
                path.push((b'A' + byte % 3) as char);
            }
        }
        let pattern = Pattern::parse(&path).unwrap();
        let name = name_from_parts(&name_parts).unwrap();
        let segments: Vec<&str> = name
            .segments()
            .iter()
            .map(|seg| match seg.as_bytes() {
                b"A" => "A",
                b"B" => "B",
                _ => "C",
            })
            .collect();
        let expected = pattern.atoms().len() == segments.len()
            && pattern
                .atoms()
                .iter()
                .zip(segments.iter())
                .all(|(atom, segment)| match atom {
                    Atom::Literal(lit) => lit.as_bytes() == segment.as_bytes(),
                    Atom::Id(_) => true,
                });
        assert_eq!(pattern.matches(&name), expected);

        let hole_parts = &pattern_bits[..pattern_bits.len().min(1)];
        let holes = if hole_parts.first().is_some_and(|b| b & 2 == 0) && !name.segments().is_empty()
        {
            vec![Name::parse(&name.segments()[0]).unwrap()]
        } else {
            vec![]
        };
        let scope = if name.segments().len() > 1 {
            Name::parse(&name.segments()[0]).unwrap()
        } else {
            Name::root()
        };
        if holes.contains(&scope) {
            assert!(Region::new(scope, holes).is_err());
            continue;
        }
        let expected_covers = scope.covers(&name) && holes.iter().all(|hole| !hole.covers(&name));
        let region = Region::new(scope, holes).unwrap();
        assert_eq!(region.covers(&name), expected_covers);
        if pattern.matches(&name) && region.covers(&name) {
            assert!(region.intersects(&pattern));
        }
    }
}

fn spellings(seed: u64, bound: usize, alphabet: &'static [u8]) -> impl Iterator<Item = String> {
    samples(seed, bound).map(|bytes| {
        bytes
            .into_iter()
            .map(|b| alphabet[b as usize % alphabet.len()] as char)
            .collect()
    })
}

#[test]
fn gateway_templates_and_targets_do_not_panic() {
    use authz::request::HttpMethod::Get;
    let catalog = widgets_catalog();
    let templates = spellings(
        7,
        49,
        b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_/{}*=:.-",
    );
    let targets = spellings(
        8,
        49,
        b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_/{}?=&%.:-",
    );
    for (template, target) in templates.zip(targets) {
        let template = text(&format!("/{template}"));
        if let Ok(gateway) = Gateway::new(&catalog, GET, Get, &template, None) {
            let target = text(&format!("/{target}"));
            if let Ok(result) = gateway.normalize(Get, &target, &[], &[]) {
                assert_eq!(result.call.rpc, GET);
            }
        }
    }
}

#[test]
fn mutating_response_json_seeds_can_round_trip_when_accepted() {
    for seed in response_json_seeds() {
        for at in 0..seed.len() {
            let mut mutated = seed.clone();
            mutated[at] ^= 1 << (at % 8);
            if let Ok(response) = Response::decode_protojson(&mutated) {
                let pb = response.encode_protobuf();
                let decoded = Response::decode_protobuf(&pb)
                    .unwrap_or_else(|_| panic!("rejected encoded response for {mutated:?}"));
                assert_eq!(decoded.encode_protobuf(), pb);
            }
        }
    }
}

#[test]
fn accepted_timestamp_spellings_round_trip() {
    let cases = crate::corpus::TIMESTAMPS.iter().map(|c| c.value.to_owned());
    for value in cases.chain(spellings(9, 33, b"0123456789T:.+Z-")) {
        let json = timestamp_response_json(&value);
        if let Ok(response) = Response::decode_protojson(json.as_bytes()) {
            let canonical = response.encode_protojson();
            let decoded = Response::decode_protojson(&canonical)
                .unwrap_or_else(|_| panic!("rejected canonical form of {value}"));
            assert!(decoded.stamp.expires == response.stamp.expires);
        }
    }
}

#[test]
fn deterministic_corpus_mutations_are_total() {
    // Response JSON: truncation, appended bytes, and single-byte flips at
    // boundaries for every seed.
    for (_, json, _) in response_json_cases() {
        let bytes = json.as_bytes();
        let _ = Response::decode_protojson(&[]);
        let _ = Response::decode_protojson(bytes);
        for cut in [1, bytes.len() / 2, bytes.len().saturating_sub(1)] {
            let _ = Response::decode_protojson(&bytes[..cut.min(bytes.len())]);
        }
        let mut appended = bytes.to_vec();
        appended.push(0xff);
        let _ = Response::decode_protojson(&appended);
        for at in [0, bytes.len().saturating_sub(1)] {
            if let Some(byte) = bytes.get(at) {
                let mut flipped = bytes.to_vec();
                flipped[at] = byte ^ 0x20;
                let _ = Response::decode_protojson(&flipped);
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
        let _ = suite
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(json_call(SUITE_GET, request).as_call()));
        let mut flipped = bytes.to_vec();
        if let Some(last) = flipped.last_mut() {
            *last ^= 0x01;
        }
        if let Ok(text) = std::str::from_utf8(&flipped) {
            let _ = suite
                .pin(&caller(), "r1")
                .and_then(|pin| pin.authorize(json_call(SUITE_GET, text).as_call()));
        }
    }
    let edition = server_with(edition_catalog(), {
        let mut policy = authz::policy::Policy::new();
        policy.assign_subject(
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
        let _ = edition.pin(&caller(), "r1").and_then(|pin| {
            pin.authorize(call("wire.v1.WidgetService/GetWidget", body.clone()).as_call())
        });
        if !body.is_empty() {
            let _ = edition.pin(&caller(), "r1").and_then(|pin| {
                pin.authorize(
                    call(
                        "wire.v1.WidgetService/GetWidget",
                        body[..body.len() - 1].to_vec(),
                    )
                    .as_call(),
                )
            });
        }
    }
}
