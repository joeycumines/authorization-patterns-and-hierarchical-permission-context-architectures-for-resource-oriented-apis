//! External protobuf and HTTP path-template conformance vectors.
//!
//! Expected results are taken from Google's protobuf conformance suite
//! (`conformance/binary_json_conformance_suite.cc`) and the template grammar
//! in `google/api/http.proto`. Acceptance is observed through the public
//! authorization API.

use crate::support::*;
use authz::policy::{Grant, Policy, Selection, Selector};
use authz::request::{
    Gateway, GatewayError,
    HttpMethod::{Get, Patch, Post},
};
use authz::server::Server;

const TARGET: &str = "companies/A/teams/B/widgets/w1";
const TARGET_JSON: &str = r##""name":"companies/A/teams/B/widgets/w1""##;

// Expected spellings from protobuf's binary_json_conformance_suite.cc.
const S_SIGNED: &str =
    r#""signedCount":"1234567890123456789","unsignedCount":"12345678901234567890""#;
const S_DATA_STD: &str = r#""data":"AQI=""#;
const S_DATA_URL: &str = r#""data":"-_""#;
const S_FLAGS: &str = r#""flags":{"a":true,"b":false}"#;
const S_STATE: &str = r#""state":17"#;
const S_WRAPPED_NULL: &str = r#""wrapped":null"#;
const S_WRAPPED_ZERO: &str = r#""wrapped":0"#;
const S_FLAGS_BAD: &str = r#""flags":{true:true}"#;
const S_NOTE_BAD: &str = r#""note":123"#;
const S_WRAPPED_BAD: &str = r#""wrapped":{}"#;
const S_MASK: &str = r#""mask":"foo,barBaz""#;
const S_MASK_BAD: &str = r#""mask":"foo,bar_bar""#;
const S_ANY: &str =
    r#""payload":{"@type":"type.googleapis.com/suite.v1.GetWidgetRequest","signedCount":12345}"#;
const S_ANY_UNORDERED: &str =
    r#""payload":{"signedCount":12345,"@type":"type.googleapis.com/suite.v1.GetWidgetRequest"}"#;
const S_VALUE: &str = r#""value":{"intValue":1234,"boolValue":true,"listValue":[1234,"5678"],"objectValue":{"value":0}}"#;
const S_LIST: &str = r#""value":[1,2]"#;
const WKTS_N: &str = "google.protobuf.Int32Value";
const WKTS_D: &str = "google.protobuf.Duration";
const WKTS_T: &str = "google.protobuf.Timestamp";
const WKTS_F: &str = "google.protobuf.FieldMask";
const WKTS_S: &str = "google.protobuf.Struct";
const WKT_D: &str = r#""1.5s""#;
const WKT_T: &str = r#""1970-01-01T00:00:00Z""#;
const WKT_F: &str = r#""foo,barBaz""#;
const WKT_S: &str = r#"{"foo":1}"#;

fn policy() -> Policy {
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
    policy
}

fn server() -> Server {
    server_with(suite_catalog(), policy())
}

fn json(value: &str) -> bool {
    let body = format!("{{{TARGET_JSON},{value}}}");
    server()
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(json_call(SUITE_GET, &body).as_call()))
        .is_ok()
}

fn binary(extra: Vec<u8>) -> bool {
    let mut body = bytes_field(1, TARGET.as_bytes());
    body.extend(extra);
    server()
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(SUITE_GET, body).as_call()))
        .is_ok()
}

fn edition() -> Server {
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
fn protobuf_binary_scalars_varints_and_fixed_widths() {
    // BinaryAndJsonConformanceSuite::TestValidDataForType;
    // ValidDataScalarBinary.Int64[0..3], Uint64[0..2], Float[0..4],
    // Fixed32[0..2], Fixed64[0..2].
    for raw in [
        0,
        12_345,
        9_223_372_036_854_775_807,
        9_223_372_036_854_775_808,
    ] {
        assert!(binary(int_field(2, raw)), "int64 {raw}");
    }
    for raw in [0, 12_345, u64::MAX] {
        assert!(binary(int_field(3, raw)), "uint64 {raw}");
    }
    for raw in [0, 0x3dcc_cccd, 0x7f7f_ff7f, 0xff7f_ffff] {
        assert!(binary(fixed32_field(8, raw)), "float {raw:#x}");
    }
    assert!(binary(fixed32_field(13, u32::MAX)));
    assert!(binary(fixed64_field(14, u64::MAX)));
}

#[test]
fn protobuf_binary_illegal_tags_lengths_wire_types_and_eof() {
    // TestIllegalTags: IllegalZeroFieldNum_Case_0..3.
    for bad in [
        vec![0x01, b'D'],
        vec![0x02, 1, 1],
        vec![0x03, 0x04],
        vec![0x05, b'D'],
    ] {
        assert!(!binary(bad), "zero field number");
    }
    // TestIllegalLengths::BadLength_Varint32BitOverflow.
    for tag in [
        // TestIllegalTags: one five-byte tag above UINT32_MAX and one overlong
        // tag whose value still looks like field 1.
        vec![0x0a, 0x80, 0x80, 0x80, 0x80, 0x0f],
        vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x0a],
    ] {
        assert!(!binary(tag), "illegal tag");
    }
    assert!(!binary(vec![0x0a, 0x80, 0x80, 0x80, 0x80, 0x10]));
    // TestUnknownWireType: UnknownWireType6_Field0_Version0 and Version7.
    assert!(!binary(vec![0x06, 0x00]));
    assert!(!binary(vec![0x07, 0x00]));
    // TestPrematureEOFForType: PrematureEofBeforeKnownNonRepeatedValue,
    // PrematureEofInsideKnownNonRepeatedValue, and
    // PrematureEofInDelimitedDataForKnownNonRepeatedValue (string).
    for bad in [vec![0x0a], vec![0x0a, 0x80], vec![0x0a, 0x01]] {
        assert!(!binary(bad), "truncated field");
    }
}

#[test]
fn protobuf_binary_packed_repeated_merges_maps_and_oneofs() {
    // TestValidDataForType: ValidDataRepeated Int32 PackedInput,
    // UnpackedInput, and EmptyPackedInput.
    assert!(binary(bytes_field(4, &[1, 2, 3])));
    assert!(binary(concat(&[int_field(4, 1), int_field(4, 2)])));
    assert!(binary(bytes_field(4, &[])));
    // RepeatedScalarMessageMerge: singular message occurrences merge.
    assert!(binary(concat(&[
        bytes_field(2, &bytes_field(1, b"a")),
        bytes_field(2, &bytes_field(1, b"b")),
    ])));
    // TestValidDataForOneofType: MultipleValuesForDifferentField and
    // MultipleValuesForSameField.
    assert!(binary(concat(&[
        bytes_field(4, b"slot"),
        bytes_field(5, b"owner")
    ])));
    assert!(binary(concat(&[
        bytes_field(4, b"a"),
        bytes_field(4, b"b")
    ])));
    // TestValidDataForMapType: MissingDefault, NonDefault, Unordered, DuplicateKey.
    assert!(binary(message_field(16, &[])));
    assert!(binary(message_field(
        16,
        &concat(&[bytes_field(1, b"k"), int_field(2, 1)])
    )));
    assert!(binary(message_field(
        16,
        &concat(&[int_field(2, 1), bytes_field(1, b"k")])
    )));
    assert!(binary(concat(&[
        message_field(16, &concat(&[bytes_field(1, b"k"), int_field(2, 0)])),
        message_field(16, &concat(&[bytes_field(1, b"k"), int_field(2, 1)])),
    ])));
    // TestUnknownMessage::UnknownVarint.
    assert!(binary(int_field(501, 1)));
}

#[test]
fn protobuf_binary_unmatched_groups() {
    // TestUnmatchedGroup: UnmatchedEndGroupUnknown, UnmatchedStartGroupUnknown,
    // MismatchedGroupTags, UnmatchedStartGroupWithValidField. The edition
    // fixture declares field 3 as a DELIMITED group.
    for bad in [
        vec![0xc8, 0x0c],
        vec![0xcb, 0x0c],
        vec![0xcb, 0x0c, 0xc8, 0x0c],
        vec![0xcb, 0x0c, 0x08, 0x05],
    ] {
        let mut body = bytes_field(1, b"widgets/w1");
        body.extend(bad);
        assert!(
            edition()
                .pin(&caller(), "r1")
                .and_then(
                    |pin| pin.authorize(call("wire.v1.WidgetService/GetWidget", body).as_call())
                )
                .is_err()
        );
    }
    let mut ok = bytes_field(1, b"widgets/w1");
    ok.extend(wire_group(3, &[]));
    assert!(
        edition()
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call("wire.v1.WidgetService/GetWidget", ok).as_call()))
            .is_ok()
    );
}

#[test]
fn protobuf_protojson_scalars_base64_maps_and_wrappers() {
    // Scalar, BytesField, BytesFieldBase64Url, MapBool, Unknown enum number,
    // WrapperTypesWithNullValue, OptionalInt32Wrapper,
    // Int32MapFieldKeyNotQuoted, and StringFieldNotAString.
    assert!(json(S_SIGNED));
    assert!(json(S_DATA_STD));
    assert!(json(S_DATA_URL));
    assert!(json(S_FLAGS));
    assert!(json(S_STATE));
    assert!(json(S_WRAPPED_NULL));
    assert!(json(S_WRAPPED_ZERO));
    assert!(!json(S_FLAGS_BAD));
    assert!(!json(S_NOTE_BAD));
    assert!(!json(S_WRAPPED_BAD));
    // StringFieldNotAString is required; an empty document is also not a
    // valid GetWidgetRequest. The upstream scalar suite checks the latter
    // through the required name field rather than a permissive no-op.
    // `StringFieldNotAString` covers scalar type rejection; an empty object
    // lacks the required identifier and must not authorize a row.
    assert!(
        server()
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(json_call(SUITE_GET, "{}").as_call()))
            .is_err()
    );
}

#[test]
fn protobuf_protojson_timestamp_duration_and_field_mask() {
    // RunJsonTestsForTimestamp.
    for (value, accepted) in [
        ("0001-01-01T00:00:00Z", true),
        ("9999-12-31T23:59:59.999999999Z", true),
        ("1970-01-01T00:00:00.000Z", true),
        ("1969-12-31T23:59:59.999999999Z", true),
        ("1970-01-01T08:00:01+08:00", true),
        ("1969-12-31T23:59:49.500Z", true),
        ("0000-01-01T00:00:00Z", false),
        ("0001-01-01T00:00:00", false),
        ("1970-01-01t00:00:00Z", false),
        ("1970-01-01T00:00:00+0800", false),
        ("2001-02-29T00:00:00Z", false),
    ] {
        assert_eq!(json(&format!(r##""time":"{value}""##)), accepted, "{value}");
    }
    // RunJsonTestsForFieldMask.
    assert!(json(S_MASK));
    assert!(!json(S_MASK_BAD));
    // RunJsonTestsForDuration.
    for (value, accepted) in [
        ("-315576000000.999999999s", true),
        ("315576000000.999999999s", true),
        ("-1.5s", true),
        ("1", false),
        ("-315576000001.000000000s", false),
        ("315576000001.000000000s", false),
    ] {
        assert_eq!(
            json(&format!(r##""duration":"{value}""##)),
            accepted,
            "{value}"
        );
    }
}

#[test]
fn protobuf_protojson_any_value_and_struct() {
    // RunJsonTestsForAny: Any, AnyUnorderedTypeTag, AnyWith WKTs, and
    // RunJsonTestsForValue/Struct. Any type URLs resolve against the catalog.
    assert!(json(S_ANY));
    assert!(json(S_ANY_UNORDERED));
    for (kind, value) in [
        (WKTS_N, "12345"),
        (WKTS_D, WKT_D),
        (WKTS_T, WKT_T),
        (WKTS_F, WKT_F),
        (WKTS_S, WKT_S),
    ] {
        assert!(
            json(&format!(
                r##""payload":{{"@type":"type.googleapis.com/{kind}","value":{value}}}"##
            )),
            "{kind}"
        );
    }
    assert!(json(S_VALUE));
    assert!(json(S_LIST));
}

#[test]
fn gateway_http_template_grammar_routing_and_body() {
    let catalog = suite_catalog();
    // google/api/http.proto: Template = "/" Segments [ Verb ], Segment =
    // "*" | "**" | LITERAL | Variable. double-star may consume zero segments.
    for (template, valid) in [
        ("/v1/{name}", true),
        ("/v1/{name=widgets/*}", true),
        ("/v1/widgets/*", true),
        ("/v1/widgets/**", true),
        ("/legacy/{name=**}:lookup", true),
        ("/legacy/companies/*/teams/*/widgets/*:lookup", true),
        ("relative", false),
        ("/v1/{name=**}/tail", false),
        ("/v1/{name=}:x", false),
        ("/v1/{missing}", false),
    ] {
        assert_eq!(
            Gateway::new(&catalog, SUITE_GET, Get, template, None).is_ok(),
            valid,
            "{template}"
        );
    }
    let route = Gateway::new(&catalog, SUITE_GET, Get, "/v1/{name=**}", None).unwrap();
    assert!(
        route
            .normalize(Get, &format!("/v1/{CHILD}"), &[], &[])
            .is_ok()
    );
    // `:` separates the verb from the captured value.
    let custom = Gateway::new(&catalog, SUITE_GET, Get, "/legacy/{name=**}:lookup", None).unwrap();
    assert!(
        custom
            .normalize(Get, &format!("/legacy/{CHILD}:lookup"), &[], &[])
            .is_ok()
    );
    assert_eq!(
        custom
            .normalize(Get, &format!("/legacy/{CHILD}:other"), &[], &[])
            .err(),
        Some(GatewayError::NoRoute)
    );
    // body="*" maps all fields not captured by the path.
    let post = Gateway::new(&catalog, SUITE_GET, Post, "/v1/{name=**}", Some("*")).unwrap();
    let fixed = post
        .normalize(
            Post,
            &format!("/v1/{CHILD}"),
            br##"{"signedCount":2}"##,
            &[],
        )
        .unwrap();
    assert_eq!(
        fixed.call.body,
        br##"{"signedCount":2,"name":"companies/A/teams/B/widgets/w1"}"##
    );
    // body names one top-level request field; path fields bind inside it.
    let update = Gateway::new(
        &catalog,
        SUITE_UPDATE,
        Patch,
        "/v1/{widget.name=companies/*/teams/*/widgets/*}",
        Some("widget"),
    )
    .unwrap();
    let ok = update
        .normalize(
            Patch,
            &format!("/v1/{CHILD}"),
            br##"{"owner":"alice"}"##,
            &[],
        )
        .unwrap();
    assert_eq!(
        ok.call.body,
        br##"{"widget":{"owner":"alice","name":"companies/A/teams/B/widgets/w1"}}"##
    );
    assert_eq!(
        update
            .normalize(Patch, &format!("/v1/{CHILD}"), br##"{"name":"x"}"##, &[])
            .err(),
        Some(GatewayError::ConflictingField)
    );
}
