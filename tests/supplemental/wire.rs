use authz::context::{
    ContextError, decode_response_protobuf, decode_response_protojson, encode_response_protobuf,
    encode_response_protojson,
};
use authz::descriptor::Catalog;
use authz::policy::{Grant, Selection, Selector};
use authz::server::Server;
use authz::server::{Code, Step};
use authz::store::Policy;

use crate::corpus::{
    REQUEST_JSON_CASES, TIMESTAMPS, request_binary_cases, response_json_cases,
    timestamp_response_json,
};
use crate::support::*;

fn suite_server() -> authz::server::Server {
    let mut policy = Policy::empty();
    policy.assign(
        "alice",
        Grant::permit(
            authz::Name::root(),
            Selection::Selectors(vec![Selector::class(
                TYPE,
                authz::descriptor::AccessClass::Read,
            )]),
        ),
    );
    Server::new(suite_catalog(), policy).unwrap()
}

fn edition_server() -> authz::server::Server {
    let mut policy = Policy::empty();
    policy.assign(
        "alice",
        Grant::permit(
            authz::Name::root(),
            Selection::Selectors(vec![Selector::class(
                "wire.example/Widget",
                authz::descriptor::AccessClass::Read,
            )]),
        ),
    );
    Server::new(edition_catalog(), policy).unwrap()
}

#[test]
fn request_json_corpus_is_enforced_end_to_end() {
    let server = suite_server();
    let mut failures = Vec::new();
    for &(label, request, accepted) in REQUEST_JSON_CASES {
        let result = server.authorize(&caller(), &json_call(SUITE_GET, request), "r1");
        let ok = match (accepted, result) {
            (true, Ok(gate)) => {
                matches!(gate.begin(), Step::Read(read) if read.target().to_bytes() == CHILD.as_bytes())
            }
            (false, Err(status)) => status.code == Code::PermissionDenied,
            _ => false,
        };
        if !ok {
            failures.push(label);
        }
    }
    assert!(
        failures.is_empty(),
        "request cases mismatched: {failures:?}"
    );
}

#[test]
fn request_json_rejects_raw_invalid_utf8() {
    let server = suite_server();
    let prefix = b"{\"name\":\"companies/A/teams/B/widgets/w1\",\"note\":\"";
    let mut body = prefix.to_vec();
    body.push(0xff);
    body.extend_from_slice(b"\"}");
    let call = authz::request::Call::proto_json(SUITE_GET, body);
    assert_eq!(
        server
            .authorize(&caller(), &call, "r1")
            .err()
            .map(|s| s.code),
        Some(Code::PermissionDenied)
    );
}

#[test]
fn request_binary_corpus_is_enforced_end_to_end() {
    let server = edition_server();
    for (label, body, accepted) in request_binary_cases() {
        let result = server.authorize(
            &caller(),
            &call("wire.v1.WidgetService/GetWidget", body),
            "r1",
        );
        if accepted {
            let gate = result.unwrap_or_else(|status| {
                panic!("{label}: expected accepted, got {:?}", status.code)
            });
            match gate.begin() {
                Step::Read(read) => assert_eq!(read.target().to_bytes(), b"widgets/w1", "{label}"),
                Step::Complete(_) => panic!("{label}: expected read"),
            }
        } else {
            assert_eq!(
                result.err().map(|status| status.code),
                Some(Code::PermissionDenied),
                "{label}"
            );
        }
    }
}

#[test]
fn request_size_limits_apply_before_decoding() {
    let server = edition_server();
    let base = r#"{"name":"widgets/w1"}"#;
    for extra in [0usize, 1] {
        let target_len = 4_194_304 + extra;
        let mut body = Vec::with_capacity(target_len);
        body.extend_from_slice(base.as_bytes());
        body.resize(target_len, b' ');
        let result = server.authorize(
            &caller(),
            &json_call("wire.v1.WidgetService/GetWidget", unsafe_str(&body)),
            "r1",
        );
        if extra == 0 {
            assert!(result.is_ok(), "request at maxBytes was refused");
        } else {
            assert_eq!(result.err().map(|s| s.code), Some(Code::PermissionDenied));
        }
    }
}

fn unsafe_str(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).expect("ASCII test bytes")
}

#[test]
fn repeated_item_limits_are_inclusive() {
    let server = edition_server();
    let rpc = "wire.v1.WidgetService/GetWidget";
    for count in [9_999usize, 10_000, 10_001] {
        let mut body = bytes_field(1, b"widgets/w1");
        body.extend(bytes_field(4, &vec![0u8; count]));
        let result = server.authorize(&caller(), &call(rpc, body), "r1");
        if count <= 10_000 {
            assert!(result.is_ok(), "repeated count {count} refused");
        } else {
            assert_eq!(result.err().map(|s| s.code), Some(Code::PermissionDenied));
        }
    }
}

#[test]
fn response_codecs_round_trip_the_public_structure() {
    let response = base_response();
    let pb = encode_response_protobuf(&response);
    let decoded_pb = decode_response_protobuf(&pb)
        .ok()
        .expect("protobuf round trip");
    assert_eq!(
        decoded_pb.stamp.service.as_bytes(),
        response.stamp.service.as_bytes()
    );
    assert_eq!(
        decoded_pb.stamp.descriptor_etag.as_bytes(),
        response.stamp.descriptor_etag.as_bytes()
    );
    assert_eq!(
        decoded_pb.stamp.subject.as_bytes(),
        response.stamp.subject.as_bytes()
    );
    assert_eq!(
        decoded_pb.stamp.token.as_bytes(),
        response.stamp.token.as_bytes()
    );
    assert!(decoded_pb.stamp.expires == response.stamp.expires);
    assert!(decoded_pb.profile == response.profile);
    assert_eq!(decoded_pb.key_sets.len(), 1);
    assert_eq!(decoded_pb.contexts.len(), 1);
    assert_eq!(decoded_pb.contexts[0].anchor.to_bytes(), TEAM.as_bytes());

    let json = encode_response_protojson(&response);
    let decoded_json = decode_response_protojson(&json)
        .ok()
        .expect("protojson round trip");
    assert_eq!(
        decoded_json.stamp.service.as_bytes(),
        response.stamp.service.as_bytes()
    );
    assert_eq!(
        decoded_json.stamp.descriptor_etag.as_bytes(),
        response.stamp.descriptor_etag.as_bytes()
    );
    assert_eq!(
        decoded_json.stamp.subject.as_bytes(),
        response.stamp.subject.as_bytes()
    );
    assert_eq!(
        decoded_json.stamp.token.as_bytes(),
        response.stamp.token.as_bytes()
    );
    assert!(decoded_json.stamp.expires == response.stamp.expires);
    assert!(decoded_json.profile == response.profile);
    assert_eq!(decoded_json.contexts[0].claims[0].key_set, 1);
}

#[test]
fn response_protojson_corpus_matches_wire_compatibility_rules() {
    let mut failures = Vec::new();
    for (label, json, accepted) in response_json_cases() {
        let result = decode_response_protojson(json.as_bytes());
        if result.is_ok() != accepted {
            failures.push(label);
        }
    }
    assert!(
        failures.is_empty(),
        "response JSON cases mismatched: {failures:?}"
    );
}

#[test]
fn response_protojson_timestamps_are_rfc3339_and_floor_millis() {
    for case in TIMESTAMPS {
        let json = timestamp_response_json(case.value);
        let result = decode_response_protojson(json.as_bytes());
        match case.millis {
            Some(millis) => {
                let response =
                    result.unwrap_or_else(|_| panic!("rejected timestamp {}", case.value));
                assert_eq!(response.stamp.expires.millis(), millis, "{}", case.value);
            }
            None => assert!(
                result.is_err(),
                "accepted malformed timestamp {}",
                case.value
            ),
        }
    }
}

#[test]
fn response_protobuf_per_context_wire_errors_only_discard_that_context() {
    let valid = raw_response(&[
        message_field(
            7,
            &concat(&[int_field(1, 1), bytes_field(2, b"widgets.get")]),
        ),
        message_field(8, &valid_context_bytes(CHILD)),
        // Unknown claim kind is a per-context error.
        message_field(
            8,
            &concat(&[
                message_field(1, &bytes_field(2, CHILD.as_bytes())),
                message_field(
                    2,
                    &concat(&[
                        message_field(1, &bytes_field(2, CHILD.as_bytes())),
                        int_field(2, 1),
                        int_field(3, 99),
                    ]),
                ),
            ]),
        ),
    ]);
    let response = decode_response_protobuf(&valid)
        .ok()
        .expect("one bad context must not fail the envelope");
    assert_eq!(response.contexts.len(), 1);
    assert_eq!(response.contexts[0].anchor.to_bytes(), CHILD.as_bytes());
}

#[test]
fn response_protobuf_rejects_empty_resource_anchor_and_truncated_key_id() {
    let empty_anchor = raw_response(&[
        message_field(
            7,
            &concat(&[int_field(1, 1), bytes_field(2, b"widgets.get")]),
        ),
        message_field(
            8,
            &concat(&[
                message_field(1, &bytes_field(2, b"")),
                message_field(4, &bytes_field(2, CHILD.as_bytes())),
            ]),
        ),
    ]);
    assert!(
        decode_response_protobuf(&empty_anchor).is_err(),
        "protobuf resource arm with empty string was accepted as root"
    );

    let huge_id = raw_response(&[
        message_field(
            7,
            &concat(&[int_field(1, 4_294_967_297), bytes_field(2, b"widgets.get")]),
        ),
        message_field(8, &valid_context_bytes(CHILD)),
    ]);
    assert!(
        decode_response_protobuf(&huge_id).is_err(),
        "key-set id outside signed 32-bit was truncated"
    );
}

#[test]
fn response_frames_reject_oversize_and_truncation() {
    assert!(matches!(
        decode_response_protobuf(&vec![0u8; 4_194_305]),
        Err(ContextError::TooLarge)
    ));
    assert!(matches!(
        decode_response_protojson(&vec![b' '; 4_194_305]),
        Err(ContextError::TooLarge)
    ));
    let pb = encode_response_protobuf(&base_response());
    for cut in 0..pb.len().min(20) {
        assert!(decode_response_protobuf(&pb[..cut]).is_err(), "cut {cut}");
    }
    for bad in [&b"{"[..], b"[]", b"null", b"{\"service\":", b"{\"a\":1}"] {
        assert!(decode_response_protojson(bad).is_err(), "{bad:?}");
    }
}

fn raw_response(extra: &[Vec<u8>]) -> Vec<u8> {
    let mut parts = vec![
        bytes_field(1, b"widgets.example"),
        bytes_field(2, b"\"d\""),
        bytes_field(3, b"alice"),
        bytes_field(4, b"v1:auth:1:1"),
        message_field(5, &concat(&[int_field(1, 1_000), int_field(2, 0)])),
        int_field(6, 2),
    ];
    parts.extend(extra.iter().cloned());
    concat(&parts)
}

fn valid_context_bytes(anchor: &str) -> Vec<u8> {
    concat(&[
        message_field(1, &bytes_field(2, anchor.as_bytes())),
        message_field(4, &bytes_field(2, anchor.as_bytes())),
    ])
}

#[test]
fn public_response_error_variants_cover_malformed_and_oversized() {
    let catalog = Catalog::interpret(SUITE_PB, SUITE_SERVICE).unwrap();
    assert_eq!(catalog.service().unwrap().as_bytes(), b"widgets.example");
    assert!(matches!(
        decode_response_protobuf(&[0x0a, 0x05, 0x61]),
        Err(ContextError::MalformedWire)
    ));
    assert!(matches!(
        decode_response_protojson(&[0xff]),
        Err(ContextError::MalformedWire)
    ));
}
