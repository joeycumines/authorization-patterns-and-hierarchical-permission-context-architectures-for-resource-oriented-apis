use authz::context::ContextError;
use authz::context::Response;
use authz::descriptor::Catalog;
use authz::policy::Policy;
use authz::policy::{Grant, Selection, Selector};
use authz::request::{EncodedCall, Encoding};
use authz::server::Server;
use authz::server::{Code, Step};

use crate::corpus::{
    REQUEST_JSON_CASES, TIMESTAMPS, request_binary_cases, response_json_cases,
    timestamp_response_json,
};
use crate::support::*;

fn suite_server() -> authz::server::Server {
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        Grant::permit(
            authz::Name::root(),
            Selection::Selectors(vec![Selector::class(
                TYPE,
                authz::descriptor::AccessClass::Read,
            )]),
        ),
    );
    server_with(suite_catalog(), policy)
}

fn edition_server() -> authz::server::Server {
    let mut policy = Policy::new();
    policy.assign_subject(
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
fn query_wire_roundtrips_and_only_the_request_defaults_its_profile() {
    use authz::context::{Profile, Query};
    let query = Query {
        service: "x".into(),
        anchors: vec![authz::Name::root(), nm("teams/β")],
        maximum: Profile::ScopedClaims,
        floor: Some("t\"1".into()),
    };
    let binary = b"\x0a\x01x\x12\x02\x0a\x00\x12\x0a\x12\x08teams/\xce\xb2\x18\x02\x22\x03t\"1";
    let json = r#"{"service":"x","anchors":[{"serviceRoot":{}},{"resource":"teams/β"}],"maxProfile":"PROFILE_SCOPED_CLAIMS","minSnapshotToken":"t\"1"}"#;
    assert_eq!(query.encode_protobuf(), binary);
    assert_eq!(query.encode_protojson(), json.as_bytes());
    assert_eq!(
        Query::decode_protojson(json.as_bytes())
            .unwrap()
            .encode_protobuf(),
        binary
    );
    assert_eq!(
        Query::decode_protobuf(binary).unwrap().encode_protojson(),
        json.as_bytes()
    );
    for extra in [
        "",
        ",\"max_profile\":null",
        ",\"maxProfile\":0",
        ",\"maxProfile\":\"PROFILE_UNSPECIFIED\"",
    ] {
        let body = format!(r#"{{"service":"x","anchors":[{{"service_root":{{}}}}]{extra}}}"#);
        assert_eq!(
            Query::decode_protojson(body.as_bytes()).unwrap().maximum,
            Profile::GrantShaped
        );
    }
    for bad in [
        r#"{"service":"x","anchors":[{"resource":""}]}"#,
        r#"{"service":"x","anchors":[{"serviceRoot":{}},{"serviceRoot":{}}]}"#,
        r#"{"service":"x","anchors":[{"serviceRoot":{}}],"max_profile":0,"maxProfile":2}"#,
        r#"{"service":"x","anchors":[{"collection":"teams"}]}"#,
    ] {
        assert!(Query::decode_protojson(bad.as_bytes()).is_err(), "{bad}");
    }
    assert_eq!(
        Query::decode_protobuf(b"\x0a\x01x\x12\x02\x0a\x00")
            .unwrap()
            .maximum,
        Profile::GrantShaped
    );
    assert!(matches!(
        Query::decode_protobuf(b"\x0a\x01x\x12\x02\x0a\x00\x18\x03"),
        Err(ContextError::UnknownProfile)
    ));
}

#[test]
fn request_json_corpus_is_enforced_end_to_end() {
    let server = suite_server();
    let mut failures = Vec::new();
    for &(label, request, accepted) in REQUEST_JSON_CASES {
        let result = server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(json_call(SUITE_GET, request).as_call()));
        let ok = match (accepted, result) {
            (true, Ok(gate)) => {
                matches!(gate, Step::Pending(read) if row_demand(&read).target().as_str().as_bytes() == CHILD.as_bytes())
            }
            (false, Err(status)) => status.code() == Code::PermissionDenied,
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
    let call = EncodedCall {
        rpc: (SUITE_GET).into(),
        encoding: Encoding::ProtoJson,
        body,
    };
    assert_eq!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call.as_call()))
            .err()
            .map(|s| s.code()),
        Some(Code::PermissionDenied)
    );
}

#[test]
fn request_binary_corpus_is_enforced_end_to_end() {
    let server = edition_server();
    for (label, body, accepted) in request_binary_cases() {
        let result = server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call("wire.v1.WidgetService/GetWidget", body).as_call()));
        if accepted {
            let gate = result.unwrap_or_else(|status| {
                panic!("{label}: expected accepted, got {:?}", status.code())
            });
            match gate {
                Step::Pending(read) => {
                    assert_eq!(
                        row_demand(&read).target().as_str().as_bytes(),
                        b"widgets/w1",
                        "{label}"
                    )
                }
                Step::Ready(_) => panic!("{label}: expected read"),
            }
        } else {
            assert_eq!(
                result.err().map(|status| status.code()),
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
        let result = server.pin(&caller(), "r1").and_then(|pin| {
            pin.authorize(json_call("wire.v1.WidgetService/GetWidget", unsafe_str(&body)).as_call())
        });
        if extra == 0 {
            assert!(result.is_ok(), "request at maxBytes was refused");
        } else {
            assert_eq!(result.err().map(|s| s.code()), Some(Code::PermissionDenied));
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
        let result = server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body).as_call()));
        if count <= 10_000 {
            assert!(result.is_ok(), "repeated count {count} refused");
        } else {
            assert_eq!(result.err().map(|s| s.code()), Some(Code::PermissionDenied));
        }
    }
}

#[test]
fn response_codecs_round_trip_the_public_structure() {
    let response = base_response();
    let pb = response.encode_protobuf();
    let decoded_pb = Response::decode_protobuf(&pb).expect("protobuf round trip");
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
    assert_eq!(
        decoded_pb.contexts[0].anchor.as_str().as_bytes(),
        TEAM.as_bytes()
    );

    let json = response.encode_protojson();
    let decoded_json = Response::decode_protojson(&json).expect("protojson round trip");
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
        let result = Response::decode_protojson(json.as_bytes());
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
        let result = Response::decode_protojson(json.as_bytes());
        match case.millis {
            Some(millis) => {
                let response =
                    result.unwrap_or_else(|_| panic!("rejected timestamp {}", case.value));
                assert_eq!(response.stamp.expires.as_millis(), millis, "{}", case.value);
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
                message_field(1, &bytes_field(2, OTHER.as_bytes())),
                message_field(
                    2,
                    &concat(&[
                        message_field(1, &bytes_field(2, OTHER.as_bytes())),
                        int_field(2, 1),
                        int_field(3, 99),
                    ]),
                ),
            ]),
        ),
    ]);
    let response =
        Response::decode_protobuf(&valid).expect("one bad context must not fail the envelope");
    assert_eq!(response.contexts.len(), 1);
    assert_eq!(
        response.contexts[0].anchor.as_str().as_bytes(),
        CHILD.as_bytes()
    );
}

#[test]
fn anchors_are_distinct_even_when_one_of_their_contexts_is_dropped() {
    // The second context names an unknown claim kind, which costs only itself
    // (§4.4), but its anchors still count.
    let sets = [key_set_bytes(1, &["widgets.get"])];
    let good = raw_context(CHILD, &[CHILD], &[]);
    let broken = |anchor, requested| {
        raw_context(
            anchor,
            &[requested],
            &[raw_group(anchor, Some(1), Some(99))],
        )
    };
    let protobuf =
        |second| Response::decode_protobuf(&response_with(&sets, &[good.clone(), second]));
    assert!(protobuf(broken(CHILD, OTHER)).is_err(), "one anchor twice");
    assert!(
        protobuf(broken(OTHER, CHILD)).is_err(),
        "one requested anchor twice"
    );
    let kept = protobuf(broken(OTHER, OTHER)).expect("distinct anchors");
    assert_eq!((kept.contexts.len(), kept.discarded), (1, 1));

    // ProtoJSON agrees, whatever order the fields come in.
    let scoped = r#","profile":"PROFILE_SCOPED_CLAIMS""#;
    let anchor = |name| format!(r#""anchor":{{"resource":"{name}"}}"#);
    let claims = r#""claims":[{"keySet":1,"kind":"FUTURE"}]"#;
    for (name, accepted) in [(CHILD, false), (OTHER, true)] {
        for second in [
            format!(r#",{{{},{claims}}}"#, anchor(name)),
            format!(r#",{{{claims},{}}}"#, anchor(name)),
        ] {
            let result = Response::decode_protojson(json_response(&second, scoped).as_bytes());
            assert_eq!(result.is_ok(), accepted, "{second}");
        }
    }
}

#[test]
fn response_protobuf_drops_an_empty_resource_anchor_and_rejects_a_wide_key_id() {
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
    let response =
        Response::decode_protobuf(&empty_anchor).expect("a bad anchor costs only its own context");
    assert_eq!(
        (response.contexts.len(), response.discarded),
        (0, 1),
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
        Response::decode_protobuf(&huge_id).is_err(),
        "key-set id outside signed 32-bit was truncated"
    );
}

#[test]
fn response_frames_reject_oversize_and_truncation() {
    assert!(matches!(
        Response::decode_protobuf(&vec![0u8; 4_194_305]),
        Err(ContextError::TooLarge)
    ));
    assert!(matches!(
        Response::decode_protojson(&vec![b' '; 4_194_305]),
        Err(ContextError::TooLarge)
    ));
    let pb = base_response().encode_protobuf();
    for cut in 0..pb.len().min(20) {
        assert!(Response::decode_protobuf(&pb[..cut]).is_err(), "cut {cut}");
    }
    for bad in [&b"{"[..], b"[]", b"null", b"{\"service\":", b"{\"a\":1}"] {
        assert!(Response::decode_protojson(bad).is_err(), "{bad:?}");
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
    assert_eq!(
        catalog.api_service().unwrap().as_bytes(),
        b"widgets.example"
    );
    assert!(matches!(
        Response::decode_protobuf(&[0x0a, 0x05, 0x61]),
        Err(ContextError::MalformedWire)
    ));
    assert!(matches!(
        Response::decode_protojson(&[0xff]),
        Err(ContextError::MalformedWire)
    ));
}

fn key_set_bytes(id: u64, keys: &[&str]) -> Vec<u8> {
    let mut parts = vec![int_field(1, id)];
    for key in keys {
        parts.push(bytes_field(2, key.as_bytes()));
    }
    concat(&parts)
}

fn raw_context(anchor: &str, requested: &[&str], groups: &[Vec<u8>]) -> Vec<u8> {
    let mut parts = vec![message_field(1, &bytes_field(2, anchor.as_bytes()))];
    for group in groups {
        parts.push(message_field(2, group));
    }
    for name in requested {
        parts.push(message_field(4, &bytes_field(2, name.as_bytes())));
    }
    concat(&parts)
}

fn raw_group(scope: &str, key_set: Option<u64>, kind: Option<u64>) -> Vec<u8> {
    let mut parts = vec![message_field(1, &bytes_field(2, scope.as_bytes()))];
    if let Some(id) = key_set {
        parts.push(int_field(2, id));
    }
    if let Some(kind) = kind {
        parts.push(int_field(3, kind));
    }
    concat(&parts)
}

fn response_with(key_sets: &[Vec<u8>], contexts: &[Vec<u8>]) -> Vec<u8> {
    let mut extras = Vec::new();
    for set in key_sets {
        extras.push(message_field(7, set));
    }
    for context in contexts {
        extras.push(message_field(8, context));
    }
    raw_response(&extras)
}

#[test]
fn response_decoders_validate_key_sets_and_anchor_tables() {
    let valid_set = key_set_bytes(1, &["widgets.get"]);
    let valid_ctx = raw_context(CHILD, &[CHILD], &[]);
    assert!(
        Response::decode_protobuf(&response_with(
            std::slice::from_ref(&valid_set),
            std::slice::from_ref(&valid_ctx)
        ))
        .is_ok()
    );
    assert!(
        Response::decode_protobuf(&response_with(
            &[key_set_bytes(0, &[])],
            std::slice::from_ref(&valid_ctx)
        ))
        .is_err()
    );
    assert!(
        Response::decode_protobuf(&response_with(
            &[concat(&[bytes_field(2, b"widgets.get")])],
            std::slice::from_ref(&valid_ctx)
        ))
        .is_err()
    );
    assert!(
        Response::decode_protobuf(&response_with(
            &[key_set_bytes(1, &["widgets.list", "widgets.get"])],
            std::slice::from_ref(&valid_ctx)
        ))
        .is_err()
    );
    assert!(
        Response::decode_protobuf(&response_with(
            &[key_set_bytes(1, &["widgets.get", "widgets.get"])],
            std::slice::from_ref(&valid_ctx)
        ))
        .is_err()
    );
    assert!(
        Response::decode_protobuf(&response_with(
            &[valid_set.clone(), valid_set.clone()],
            std::slice::from_ref(&valid_ctx)
        ))
        .is_err()
    );
    assert!(
        Response::decode_protobuf(&response_with(
            std::slice::from_ref(&valid_set),
            &[valid_ctx.clone(), raw_context(CHILD, &[TEAM], &[])]
        ))
        .is_err()
    );
    assert!(
        Response::decode_protobuf(&response_with(
            std::slice::from_ref(&valid_set),
            &[
                raw_context(CHILD, &[TEAM], &[]),
                raw_context(OTHER, &[TEAM], &[])
            ]
        ))
        .is_err()
    );
    let repeated_requested = Response::decode_protobuf(&response_with(
        std::slice::from_ref(&valid_set),
        &[raw_context(CHILD, &[CHILD, CHILD], &[])],
    ))
    .expect("duplicate requested anchor in one context is not across contexts");
    assert_eq!(repeated_requested.contexts[0].requested_anchors.len(), 2);

    let missing_group_key_set = raw_context(CHILD, &[CHILD], &[raw_group(CHILD, None, Some(1))]);
    match Response::decode_protobuf(&response_with(
        std::slice::from_ref(&valid_set),
        &[missing_group_key_set],
    )) {
        Err(_) => {}
        Ok(response) => assert!(response.contexts.is_empty()),
    }
    let zero_group_key_set = raw_context(CHILD, &[CHILD], &[raw_group(CHILD, Some(0), Some(1))]);
    match Response::decode_protobuf(&response_with(
        std::slice::from_ref(&valid_set),
        &[zero_group_key_set],
    )) {
        Err(_) => {}
        Ok(response) => assert!(response.contexts.is_empty()),
    }

    let valid_json = br#"{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"alice","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS","keySets":[{"id":1,"keys":["widgets.get"]}],"contexts":[{"anchor":{"resource":"companies/A/teams/B/widgets/w1"},"requestedAnchors":[{"resource":"companies/A/teams/B/widgets/w1"}],"claims":[]}]}"#;
    assert!(Response::decode_protojson(valid_json).is_ok());
    let missing_claim_key_set = br#"{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"alice","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS","keySets":[{"id":1,"keys":["widgets.get"]}],"contexts":[{"anchor":{"resource":"companies/A/teams/B/widgets/w1"},"requestedAnchors":[{"resource":"companies/A/teams/B/widgets/w1"}],"claims":[{"scope":{"resource":"companies/A/teams/B/widgets/w1"},"kind":"ALLOW"}]}]}"#;
    match Response::decode_protojson(missing_claim_key_set) {
        Err(_) => {}
        Ok(response) => assert!(response.contexts.is_empty()),
    }
    let zero_claim_key_set = br#"{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"alice","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS","keySets":[{"id":1,"keys":["widgets.get"]}],"contexts":[{"anchor":{"resource":"companies/A/teams/B/widgets/w1"},"requestedAnchors":[{"resource":"companies/A/teams/B/widgets/w1"}],"claims":[{"scope":{"resource":"companies/A/teams/B/widgets/w1"},"keySet":0,"kind":"ALLOW"}]}]}"#;
    match Response::decode_protojson(zero_claim_key_set) {
        Err(_) => {}
        Ok(response) => assert!(response.contexts.is_empty()),
    }
}

#[test]
fn a_json_update_mask_reaches_what_a_binary_one_can() {
    use authz::policy::Selector;
    use authz::server::Code;
    let run = |operations: &[&str], mask: &str| {
        let selectors = operations
            .iter()
            .map(|name| Selector::operation(TYPE, name))
            .collect();
        let mut policy = authz::policy::Policy::new();
        policy.assign_subject("alice", permit(nm(TEAM), selectors));
        let body = format!(r#"{{"widget":{{"name":"{CHILD}"}},"updateMask":"{mask}"}}"#);
        server_with(suite_catalog(), policy)
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(json_call(SUITE_UPDATE, &body).as_call()))
            .err()
            .map(|status| status.code())
    };
    let every = [
        "update",
        "setDisplayName",
        "setSummary",
        "setOwner",
        "setItemOwner",
        "setItemLabel",
        "setReviewer",
        "setReaderOwner",
    ];
    for (mask, needed) in [
        ("displayName", &["update", "setDisplayName"][..]),
        ("*", &every[..]),
        ("items.*.owner", &["update", "setItemOwner"][..]),
        ("items.`a.b,c`.owner", &["update", "setItemOwner"][..]),
    ] {
        assert_eq!(run(needed, mask), None, "{mask}");
        assert_eq!(
            run(&["update"], mask),
            Some(Code::PermissionDenied),
            "{mask} writes a guarded field"
        );
    }
    for mask in [
        "items.`a.owner",
        "items.`a`b.owner",
        "items.**.owner",
        "items..owner",
    ] {
        assert_eq!(run(&every, mask), Some(Code::PermissionDenied), "{mask}");
    }
}

#[test]
fn a_malformed_context_is_dropped_and_counted_without_losing_the_rest() {
    let sets = [key_set_bytes(1, &["widgets.get"])];
    let good = raw_context(CHILD, &[CHILD], &[raw_group(CHILD, Some(1), Some(1))]);
    let group = |parts: &[Vec<u8>]| raw_context(OTHER, &[OTHER], &[concat(parts)]);
    let scope = message_field(1, &bytes_field(2, OTHER.as_bytes()));
    let bad = [
        ("no scope", group(&[int_field(2, 1), int_field(3, 1)])),
        (
            "unset scope arm",
            group(&[message_field(1, &[]), int_field(2, 1), int_field(3, 1)]),
        ),
        (
            "malformed scope",
            raw_context(OTHER, &[OTHER], &[raw_group("a//b", Some(1), Some(1))]),
        ),
        ("no key set", group(&[scope.clone(), int_field(3, 1)])),
        ("no kind", group(&[scope, int_field(2, 1)])),
        ("unset anchor arm", message_field(1, &[])),
        ("no anchor", Vec::new()),
        ("malformed anchor", raw_context("a//b", &[], &[])),
        (
            "malformed requested anchor",
            raw_context(OTHER, &["a//b"], &[]),
        ),
    ];
    for (label, context) in bad {
        let Ok(response) =
            Response::decode_protobuf(&response_with(&sets, &[good.clone(), context]))
        else {
            panic!("{label} must cost only its own context");
        };
        assert_eq!(response.contexts.len(), 1, "{label}");
        assert_eq!(response.discarded, 1, "{label}");
    }
}

/// A response whose second context and envelope additions the caller chooses.
fn json_response(second: &str, envelope: &str) -> String {
    format!(
        r#"{{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"alice","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z"{envelope},"keySets":[{{"id":1,"keys":["widgets.get"]}}],"contexts":[{{"anchor":{{"resource":"{CHILD}"}}}}{second}]}}"#
    )
}

#[test]
fn protojson_confines_context_errors_and_reads_null_as_unset() {
    let scoped = r#","profile":"PROFILE_SCOPED_CLAIMS""#;
    let anchor = format!(r#""anchor":{{"resource":"{OTHER}"}}"#);
    let claim = |fields: &str| format!(r#",{{{anchor},"claims":[{{{fields}}}]}}"#);
    let scope = format!(r#""scope":{{"resource":"{OTHER}"}}"#);
    for second in [
        claim(r#""keySet":1,"kind":"ALLOW""#),
        claim(r#""scope":{},"keySet":1,"kind":"ALLOW""#),
        claim(r#""scope":{"resource":"a//b"},"keySet":1,"kind":"ALLOW""#),
        claim(&format!(r#"{scope},"keySet":0,"kind":"ALLOW""#)),
        claim(&format!(r#"{scope},"keySet":1,"kind":null"#)),
        r#",{"anchor":null}"#.to_string(),
        r#",{"anchor":{"resource":"a//b"}}"#.to_string(),
    ] {
        let Ok(response) = Response::decode_protojson(json_response(&second, scoped).as_bytes())
        else {
            panic!("{second} must cost only its own context");
        };
        assert_eq!(
            (response.contexts.len(), response.discarded),
            (1, 1),
            "{second}"
        );
    }
    let nulls =
        format!(r#",{{{anchor},"claims":null,"descendantsOmitted":null,"requestedAnchors":null}}"#);
    let response = Response::decode_protojson(json_response(&nulls, scoped).as_bytes())
        .expect("null leaves a field unset");
    assert_eq!((response.contexts.len(), response.discarded), (2, 0));

    // One field spelled twice invalidates the document wherever it sits.
    for second in [
        format!(r#",{{{anchor},{anchor}}}"#),
        format!(r#",{{{anchor},"descendantsOmitted":false,"descendants_omitted":true}}"#),
        claim(&format!(r#"{scope},"keySet":1,"key_set":1,"kind":"ALLOW""#)),
    ] {
        assert!(
            Response::decode_protojson(json_response(&second, scoped).as_bytes()).is_err(),
            "{second}"
        );
    }
    for envelope in ["", r#","profile":null"#, r#","profile":0"#] {
        assert!(
            matches!(
                Response::decode_protojson(json_response("", envelope).as_bytes()),
                Err(ContextError::UnknownProfile)
            ),
            "{envelope:?}"
        );
    }
}

/// Protobuf keeps the last occurrence of a singular scalar, merges the
/// occurrences of a singular message, keeps the last arm of a oneof, and
/// ignores fields it does not know, including everything inside a group.
#[test]
fn context_messages_follow_protobuf_merge_and_unknown_field_rules() {
    use authz::context::{Profile, Query};
    let anchor = |name: &str| message_field(2, &bytes_field(2, name.as_bytes()));
    let query = |parts: &[Vec<u8>]| Query::decode_protobuf(&concat(parts));
    let asked = query(&[
        bytes_field(1, b"old.example"),
        int_field(3, 1),
        bytes_field(4, b"old"),
        // The root arm, then the resource arm that replaces it.
        message_field(
            2,
            &concat(&[message_field(1, &[]), bytes_field(2, CHILD.as_bytes())]),
        ),
        // Another wire type makes these unknown, not malformed.
        int_field(2, 7),
        fixed32_field(1, 7),
        // A group of an unknown field, holding a field numbered like `service`.
        bytes_field(1, b"widgets.example"),
        wire_group(99, &bytes_field(1, b"inside.example")),
        int_field(3, 2),
        bytes_field(4, b"new"),
    ])
    .expect("every part is valid protobuf");
    assert_eq!(asked.service, "widgets.example");
    assert_eq!(asked.maximum, Profile::ScopedClaims);
    assert_eq!(asked.floor.as_deref(), Some("new"));
    assert_eq!(asked.anchors, [nm(CHILD)]);

    // A value that loses must still be well formed.
    assert!(matches!(
        query(&[
            bytes_field(1, &[0xff]),
            bytes_field(1, b"widgets.example"),
            anchor(CHILD),
        ]),
        Err(ContextError::InvalidUtf8)
    ));
    // `collection` belongs to a scope; an anchor does not know the field.
    assert!(matches!(
        query(&[
            bytes_field(1, b"widgets.example"),
            message_field(2, &bytes_field(3, CHILD.as_bytes())),
        ]),
        Err(ContextError::InvalidQuery)
    ));

    let sets = [key_set_bytes(1, &["widgets.get"])];
    let split = concat(&[
        // Two occurrences of the anchor and of the claim's scope merge.
        message_field(1, &message_field(1, &[])),
        message_field(1, &bytes_field(2, CHILD.as_bytes())),
        message_field(
            2,
            &concat(&[
                message_field(1, &bytes_field(3, TEAM.as_bytes())),
                message_field(1, &bytes_field(2, CHILD.as_bytes())),
                int_field(2, 9),
                int_field(2, 1),
                int_field(3, 2),
                int_field(3, 1),
            ]),
        ),
        int_field(3, 1),
        int_field(3, 0),
    ]);
    let mut wire = response_with(&sets, &[split]);
    // The timestamp's seconds stay; its later nanos join them.
    wire.extend(message_field(5, &int_field(2, 5)));
    let expected = {
        let plain = raw_context(CHILD, &[], &[raw_group(CHILD, Some(1), Some(1))]);
        Response::decode_protobuf(&response_with(&sets, &[plain])).unwrap()
    };
    let response = Response::decode_protobuf(&wire).expect("merged response");
    assert_eq!(response.discarded, 0);
    assert_eq!(response.contexts.len(), 1);
    assert_eq!(
        response.stamp.expires.seconds(),
        expected.stamp.expires.seconds()
    );
    assert_eq!(response.stamp.expires.nanos(), 5);
    let mut same = response;
    same.stamp.expires = expected.stamp.expires;
    assert_eq!(same.encode_protobuf(), expected.encode_protobuf());
}

#[test]
fn protojson_ignores_unknown_names_and_member_order() {
    let scoped = r#","profile":"PROFILE_SCOPED_CLAIMS""#;
    let reads = |second: &str, envelope: &str| {
        Response::decode_protojson(json_response(second, envelope).as_bytes())
            .map(|reply| (reply.contexts.len(), reply.discarded))
            .ok()
    };
    // No field has either name, so they are not two spellings of one.
    let unknown = format!(r#"{scoped},"foo_bar":1,"fooBar":2,"fooBar":3"#);
    assert_eq!(reads("", &unknown), Some((1, 0)));
    let anchor = format!(r#"{{"resource":"{OTHER}","x_y":1,"xY":2}}"#);
    assert_eq!(
        reads(&format!(r#",{{"anchor":{anchor}}}"#), scoped),
        Some((2, 0))
    );

    let scope = format!(r#""scope":{{"resource":"{OTHER}"}}"#);
    for members in [
        [r#""kind":"FUTURE""#, r#""holes":5"#],
        [r#""holes":5"#, r#""kind":"FUTURE""#],
    ] {
        let second = format!(
            r#",{{"anchor":{{"resource":"{OTHER}"}},"claims":[{{{scope},"keySet":1,{}}}]}}"#,
            members.join(",")
        );
        assert_eq!(reads(&second, scoped), Some((1, 1)), "{second}");
    }
}

/// §4.1: an enum is its declared name or number. Short profile names and
/// `CLAIM_KIND_` aliases are accepted too; no other spelling is.
#[test]
fn response_json_enums_accept_only_the_spellings_the_contract_lists() {
    let profile = |name: &str| {
        let member = format!(r#","profile":{name}"#);
        Response::decode_protojson(json_response("", &member).as_bytes()).is_ok()
    };
    for name in [
        r#""PROFILE_SCOPED_CLAIMS""#,
        r#""SCOPED_CLAIMS""#,
        r#""PROFILE_GRANT_SHAPED""#,
        r#""GRANT_SHAPED""#,
        "2",
    ] {
        assert!(profile(name), "{name}");
    }
    for name in [
        r#""scopedClaims""#,
        r#""grantShaped""#,
        r#""scoped_claims""#,
        r#""PROFILE_UNSPECIFIED""#,
        "0",
    ] {
        assert!(!profile(name), "{name}");
    }
    // An unknown kind costs only its own context.
    let kept = |kind: &str| {
        let second = format!(
            r#",{{"anchor":{{"resource":"{OTHER}"}},"claims":[{{"scope":{{"resource":"{OTHER}"}},"keySet":1,"kind":{kind}}}]}}"#
        );
        let scoped = r#","profile":"PROFILE_SCOPED_CLAIMS""#;
        let response = Response::decode_protojson(json_response(&second, scoped).as_bytes());
        response.expect("the envelope stands").discarded == 0
    };
    for kind in [
        r#""ALLOW""#,
        r#""CLAIM_KIND_DENY""#,
        r#""CONDITIONAL""#,
        "3",
    ] {
        assert!(kept(kind), "{kind}");
    }
    for kind in [
        r#""allow""#,
        r#""deny""#,
        r#""conditional""#,
        r#""KIND_UNSPECIFIED""#,
        "0",
    ] {
        assert!(!kept(kind), "{kind}");
    }
}
