//! Consolidated inputs shared by the table tests and the property/mutation
//! tests. Expectations come from the written contracts and fixtures, never
//! from replaying old verdict labels.

pub const SEGMENTS: &[(&str, bool)] = &[
    ("", false),
    (".", false),
    ("..", false),
    ("-", false),
    ("%", false),
    ("/", false),
    ("\\", false),
    ("a", true),
    ("A", true),
    ("a@b", true),
    ("a b", true),
    ("é", true),
    ("x%y", false),
    ("0", true),
    ("a.b", true),
    ("%2E", false),
    ("a/b", false),
    ("a\\b", false),
    ("\u{0}", true),
    ("ümlaut", true),
    ("😀", true),
];

pub const INVALID_UTF8: &[&[u8]] = &[
    &[0x80],
    &[0xc0, 0xaf],
    &[0xe0, 0x9f, 0x80],
    &[0xed, 0xa0, 0x80],
    &[0xf0, 0x8f, 0x80, 0x80],
    &[0xf4, 0x90, 0x80, 0x80],
    &[0xf5, 0x80, 0x80, 0x80],
    &[0xc2],
    &[0xe1, 0x80],
    &[0xf1, 0x80, 0x80],
];

pub const VALID_UNICODE: &[&str] = &[
    "\u{80}",
    "\u{800}",
    "\u{d7ff}",
    "\u{e000}",
    "\u{10000}",
    "\u{10ffff}",
];

/// `(label, full JSON request bytes, accepted)` for the consolidated suite
/// `GetWidget` request. Every case carries a valid target name so refusal is
/// attributable to the tested scalar or syntax only.
pub const REQUEST_JSON_CASES: &[(&str, &str, bool)] = &[
    (
        "baseline",
        r#"{"name":"companies/A/teams/B/widgets/w1"}"#,
        true,
    ),
    (
        "unquoted integer beyond binary64 exactness",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":9007199254740993}"#,
        true,
    ),
    (
        "fraction beyond binary64 exactness",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":9007199254740993.1}"#,
        false,
    ),
    (
        "unquoted signed maximum",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":9223372036854775807}"#,
        true,
    ),
    (
        "unquoted signed overflow",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":9223372036854775808}"#,
        false,
    ),
    (
        "quoted signed minimum",
        r#"{"name":"companies/A/teams/B/widgets/w1","signed_count":"-9223372036854775808"}"#,
        true,
    ),
    (
        "quoted signed underflow",
        r#"{"name":"companies/A/teams/B/widgets/w1","signed_count":"-9223372036854775809"}"#,
        false,
    ),
    (
        "unquoted unsigned maximum",
        r#"{"name":"companies/A/teams/B/widgets/w1","unsignedCount":18446744073709551615}"#,
        true,
    ),
    (
        "unquoted unsigned overflow",
        r#"{"name":"companies/A/teams/B/widgets/w1","unsignedCount":18446744073709551616}"#,
        false,
    ),
    (
        "negative unsigned integer",
        r#"{"name":"companies/A/teams/B/widgets/w1","unsignedCount":"-1"}"#,
        false,
    ),
    (
        "quoted exponent with exact integral fraction",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":"9.223372036854775807e18"}"#,
        true,
    ),
    (
        "quoted exponent with nonzero fractional remainder",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":"9.2233720368547758071e18"}"#,
        false,
    ),
    (
        "quoted integer with leading plus",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":"+1"}"#,
        false,
    ),
    (
        "quoted integer with leading zero",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":"01"}"#,
        false,
    ),
    (
        "quoted integer with escaped trailing whitespace",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":"1\n"}"#,
        false,
    ),
    (
        "single snake_case field spelling",
        r#"{"name":"companies/A/teams/B/widgets/w1","signed_count":null}"#,
        true,
    ),
    (
        "two spellings with null first",
        r#"{"name":"companies/A/teams/B/widgets/w1","signed_count":null,"signedCount":1}"#,
        false,
    ),
    (
        "two spellings with null last",
        r#"{"name":"companies/A/teams/B/widgets/w1","signedCount":1,"signed_count":null}"#,
        false,
    ),
    (
        "null repeated field",
        r#"{"name":"companies/A/teams/B/widgets/w1","counts":null}"#,
        true,
    ),
    (
        "empty repeated array",
        r#"{"name":"companies/A/teams/B/widgets/w1","counts":[]}"#,
        true,
    ),
    (
        "array of int32 boundaries",
        r#"{"name":"companies/A/teams/B/widgets/w1","counts":[-2147483648,2147483647]}"#,
        true,
    ),
    (
        "array with int32 overflow",
        r#"{"name":"companies/A/teams/B/widgets/w1","counts":[-2147483648,2147483648]}"#,
        false,
    ),
    (
        "scalar in place of repeated array",
        r#"{"name":"companies/A/teams/B/widgets/w1","counts":1}"#,
        false,
    ),
    (
        "null repeated element",
        r#"{"name":"companies/A/teams/B/widgets/w1","counts":[1,null]}"#,
        false,
    ),
    (
        "declared enum spelling",
        r#"{"name":"companies/A/teams/B/widgets/w1","state":"READY"}"#,
        true,
    ),
    (
        "wrong-case enum spelling",
        r#"{"name":"companies/A/teams/B/widgets/w1","state":"ready"}"#,
        false,
    ),
    (
        "open enum with unknown number",
        r#"{"name":"companies/A/teams/B/widgets/w1","state":17}"#,
        true,
    ),
    (
        "open enum with unknown name",
        r#"{"name":"companies/A/teams/B/widgets/w1","state":"FUTURE"}"#,
        false,
    ),
    (
        "quoted enum number",
        r#"{"name":"companies/A/teams/B/widgets/w1","state":"1"}"#,
        false,
    ),
    (
        "Any containing Empty",
        r#"{"name":"companies/A/teams/B/widgets/w1","payload":{"@type":"type.googleapis.com/google.protobuf.Empty"}}"#,
        true,
    ),
    (
        "Any containing Empty with an unexpected value",
        r#"{"name":"companies/A/teams/B/widgets/w1","payload":{"@type":"type.googleapis.com/google.protobuf.Empty","value":{}}}"#,
        false,
    ),
    (
        "Any with unresolved message type",
        r#"{"name":"companies/A/teams/B/widgets/w1","payload":{"@type":"type.googleapis.com/google.protobuf.Missing"}}"#,
        false,
    ),
    (
        "quoted infinity in a double",
        r#"{"name":"companies/A/teams/B/widgets/w1","ratio":"Infinity"}"#,
        true,
    ),
    (
        "bare infinity in a double",
        r#"{"name":"companies/A/teams/B/widgets/w1","ratio":Infinity}"#,
        false,
    ),
    (
        "finite number in Value",
        r#"{"name":"companies/A/teams/B/widgets/w1","value":1e308}"#,
        true,
    ),
    (
        "double just below overflow threshold",
        r#"{"name":"companies/A/teams/B/widgets/w1","ratio":1.7976931348623158e308}"#,
        true,
    ),
    (
        "double detailed below overflow threshold",
        r#"{"name":"companies/A/teams/B/widgets/w1","ratio":1.7976931348623158079e308}"#,
        true,
    ),
    (
        "double at overflow threshold",
        r#"{"name":"companies/A/teams/B/widgets/w1","ratio":1.7976931348623159e308}"#,
        false,
    ),
    (
        "Value double below overflow threshold",
        r#"{"name":"companies/A/teams/B/widgets/w1","value":1.7976931348623158e308}"#,
        true,
    ),
    (
        "Value double at overflow threshold",
        r#"{"name":"companies/A/teams/B/widgets/w1","value":1.7976931348623159e308}"#,
        false,
    ),
    (
        "structured events in Value",
        r#"{"name":"companies/A/teams/B/widgets/w1","value":{"events":[{"ok":true,"sequence":1,"previous":null}]},"signedCount":"7"}"#,
        true,
    ),
    (
        "overflowing number in Value",
        r#"{"name":"companies/A/teams/B/widgets/w1","value":1e309}"#,
        false,
    ),
    (
        "quoted infinity in Value is a string",
        r#"{"name":"companies/A/teams/B/widgets/w1","value":"Infinity"}"#,
        true,
    ),
    (
        "bare NaN in Value",
        r#"{"name":"companies/A/teams/B/widgets/w1","value":NaN}"#,
        false,
    ),
    (
        "timestamp with numeric offset",
        r#"{"name":"companies/A/teams/B/widgets/w1","time":"2000-01-01T01:00:00+01:00"}"#,
        true,
    ),
    (
        "timestamp with lowercase separator",
        r#"{"name":"companies/A/teams/B/widgets/w1","time":"2000-01-01t00:00:00Z"}"#,
        false,
    ),
    (
        "timestamp with lowercase zone",
        r#"{"name":"companies/A/teams/B/widgets/w1","time":"2000-01-01T00:00:00z"}"#,
        false,
    ),
    (
        "paired surrogate escapes",
        r#"{"name":"companies/A/teams/B/widgets/w1","note":"\ud83d\ude00"}"#,
        true,
    ),
    (
        "reversed surrogate escapes",
        r#"{"name":"companies/A/teams/B/widgets/w1","note":"\ude00\ud83d"}"#,
        false,
    ),
    (
        "duplicate member",
        r#"{"name":"companies/A/teams/B/widgets/w1","note":"a","note":"b"}"#,
        false,
    ),
    (
        "wrong case field name",
        r#"{"Name":"companies/A/teams/B/widgets/w1"}"#,
        false,
    ),
    (
        "trailing data",
        r#"{"name":"companies/A/teams/B/widgets/w1"} true"#,
        false,
    ),
    (
        "duration",
        r#"{"name":"companies/A/teams/B/widgets/w1","duration":"-0.1s"}"#,
        true,
    ),
    (
        "field mask",
        r#"{"name":"companies/A/teams/B/widgets/w1","mask":"items.displayName"}"#,
        true,
    ),
    (
        "wrapper",
        r#"{"name":"companies/A/teams/B/widgets/w1","wrapped":150}"#,
        true,
    ),
    (
        "bytes url-safe unpadded",
        r#"{"name":"companies/A/teams/B/widgets/w1","data":"-_8"}"#,
        true,
    ),
    (
        "invalid base64 length",
        r#"{"name":"companies/A/teams/B/widgets/w1","data":"A"}"#,
        false,
    ),
];

/// Binary request bodies for the edition fixture's `GetWidget`.
/// `(label, body, accepted)`.
pub fn request_binary_cases() -> Vec<(&'static str, Vec<u8>, bool)> {
    use crate::support::*;
    let target = "widgets/w1";
    let name = bytes_field(1, target.as_bytes());
    let mut cases: Vec<(&'static str, Vec<u8>, bool)> = vec![
        ("baseline", name.clone(), true),
        (
            "unknown field",
            concat(&[name.clone(), bytes_field(230, b"extra")]),
            true,
        ),
        (
            "last name wins",
            concat(&[bytes_field(1, b"bad"), name.clone()]),
            true,
        ),
        ("missing name", Vec::new(), false),
        ("invalid utf8 name", bytes_field(1, &[0xff]), false),
        ("zero field number", vec![0, 0], false),
        ("truncated varint", vec![0x80], false),
        ("wrong group end", vec![11, 20], false),
        (
            "varint overflow",
            concat(&[vec![8], vec![128; 9], vec![2]]),
            false,
        ),
        (
            "truncated name payload",
            concat(&[vec![10, 5], b"ab".to_vec()]),
            false,
        ),
        (
            "packed closed enums",
            concat(&[name.clone(), bytes_field(4, &[0, 1])]),
            true,
        ),
        (
            "closed enum unknown omitted",
            concat(&[name.clone(), int_field(4, 3)]),
            true,
        ),
        (
            "submessage merge",
            concat(&[
                name.clone(),
                message_field(2, &bytes_field(1, b"a")),
                message_field(2, &bytes_field(1, b"b")),
            ]),
            true,
        ),
        (
            "switching oneof arms",
            concat(&[
                name.clone(),
                message_field(5, &bytes_field(1, b"x")),
                message_field(6, &bytes_field(1, b"y")),
            ]),
            true,
        ),
        (
            "delimited submessage",
            concat(&[name.clone(), wire_group(3, &bytes_field(1, b"x"))]),
            true,
        ),
        (
            "unclosed group",
            concat(&[name.clone(), tag(3, 3), bytes_field(1, b"x")]),
            false,
        ),
        (
            "raw invalid utf8 under NONE",
            concat(&[name.clone(), bytes_field(8, &[0xff])]),
            true,
        ),
        (
            "explicit default fixed32",
            concat(&[name.clone(), fixed32_field(10, 0)]),
            true,
        ),
        (
            "implicit default fixed32",
            concat(&[name.clone(), fixed32_field(9, 0)]),
            true,
        ),
        (
            "mixed packed and unpacked fixed64",
            concat(&[
                name.clone(),
                bytes_field(11, &[1, 0, 0, 0, 0, 0, 0, 0]),
                fixed64_field(11, 2),
            ]),
            true,
        ),
    ];
    // Every proper prefix of a single-field message is invalid.
    for cut in 1..name.len() {
        let body = name[..cut].to_vec();
        cases.push(("prefix cut", body, false));
    }
    cases
}

pub struct TimestampCase {
    pub value: &'static str,
    pub millis: Option<i64>,
}

pub const TIMESTAMPS: &[TimestampCase] = &[
    TimestampCase {
        value: "2026-11-23T12:00:00Z",
        millis: Some(1_795_435_200_000),
    },
    TimestampCase {
        value: "2026-11-23T12:00:00.1Z",
        millis: Some(1_795_435_200_100),
    },
    TimestampCase {
        value: "2026-11-23T12:00:00.123Z",
        millis: Some(1_795_435_200_123),
    },
    TimestampCase {
        value: "2026-11-23T12:00:00.123456Z",
        millis: Some(1_795_435_200_123),
    },
    TimestampCase {
        value: "2026-11-23T12:00:00.123456789Z",
        millis: Some(1_795_435_200_123),
    },
    TimestampCase {
        value: "2026-11-23T12:00:00.9999Z",
        millis: Some(1_795_435_200_999),
    },
    TimestampCase {
        value: "2026-11-23T12:00:00+01:00",
        millis: Some(1_795_431_600_000),
    },
    TimestampCase {
        value: "2026-11-23T12:00:00.123456+01:00",
        millis: Some(1_795_431_600_123),
    },
    TimestampCase {
        value: "1969-12-31T23:59:59Z",
        millis: Some(-1_000),
    },
    TimestampCase {
        value: "1969-12-31T23:59:59.999999999Z",
        millis: Some(-1),
    },
    TimestampCase {
        value: "2026-02-30T12:00:00Z",
        millis: None,
    },
    TimestampCase {
        value: "2026-11-23T12:00:00",
        millis: None,
    },
    TimestampCase {
        value: "0000-01-01T00:00:00Z",
        millis: None,
    },
    TimestampCase {
        value: "9999-12-31T23:59:59-00:01",
        millis: None,
    },
    TimestampCase {
        value: "2026-11-23t12:00:00Z",
        millis: None,
    },
    TimestampCase {
        value: "2026-11-23T12:00:00z",
        millis: None,
    },
    TimestampCase {
        value: "2026-11-23T12:00:00.1234567890Z",
        millis: None,
    },
    TimestampCase {
        value: "2024-02-29T00:00:00Z",
        millis: Some(1_709_164_800_000),
    },
    TimestampCase {
        value: "2025-02-29T00:00:00Z",
        millis: None,
    },
];

// Keep these as wire text: a JSON object builder would lose duplicate
// members and could normalize the number spellings we want to exercise.
const ANCHOR: &str = r#"{"anchor":{"resource":"companies/A/teams/B/widgets/w1"},"requestedAnchors":[{"resource":"companies/A/teams/B/widgets/w1"}],"claims":[{"keySet":1,"kind":"ALLOW","scope":{"resource":"companies/A/teams/B/widgets/w1"},"holes":[]}]}"#;
const KEY_SETS: &str = r#"[{"id":1,"keys":["widgets.get"]}]"#;
const EXPIRY: &str = r#""expireTime":"2099-01-01T00:00:00Z","#;

fn envelope() -> String {
    format!(
        r#"{{"service":"widgets.example","descriptorEtag":"\"d\"","subjectContextId":"alice","snapshotToken":"v1:auth:1:1",{EXPIRY}"profile":"PROFILE_SCOPED_CLAIMS","keySets":{KEY_SETS},"contexts":[{ANCHOR}]}}"#
    )
}

/// `(label, reply JSON, whole-reply accepted)` for the grouped context codec.
/// The valid baseline comes from one envelope and individual traps modify or
/// replace a single member.
pub fn response_json_cases() -> Vec<(&'static str, String, bool)> {
    let base = envelope();
    let with = |field: &str, replacement: &str| {
        assert_eq!(
            base.matches(field).count(),
            1,
            "ambiguous fixture edit: {field}"
        );
        base.replace(field, replacement)
    };
    let id = |value: &str| with(r#""id":1"#, &format!(r#""id":{value}"#));
    let profile = |value: &str| with(r#""PROFILE_SCOPED_CLAIMS""#, value);
    let mut out: Vec<(&'static str, String, bool)> = Vec::new();
    out.push(("baseline", base.clone(), true));
    out.push((
        "duplicate field spelling",
        r#"{"service":"widgets.example","descriptorEtag":"a","descriptor_etag":"b","subjectContextId":"u","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS"}"#.to_owned(),
        false,
    ));
    out.push((
        "quoted exponent id",
        id(r#""1e2""#).replace(r#""keySet":1"#, r#""keySet":"100""#),
        true,
    ));
    out.push(("fractional id", id(r#""1.00000000000000001""#), false));
    out.push(("over-int32 id", id(r#""214748364800e-2""#), false));
    out.push(("null context element", with(ANCHOR, "null"), false));
    out.push((
        "null expire time",
        with(EXPIRY, r#""expireTime":null,"#),
        false,
    ));
    out.push((
        "unsorted key set",
        with(r#""widgets.get""#, r#""widgets.list","widgets.get""#),
        false,
    ));
    out.push((
        "duplicate key set key",
        with(r#""widgets.get""#, r#""widgets.get","widgets.get""#),
        false,
    ));
    out.push(("zero key set id", id("0"), false));
    out.push((
        "duplicate key set id",
        with(
            KEY_SETS,
            r#"[{"id":1,"keys":["widgets.get"]},{"id":1,"keys":[]}]"#,
        ),
        false,
    ));
    out.push(("missing key set id", with(r#""id":1,"#, ""), false));
    out.push((
        "duplicate key-set id member",
        r#"{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"alice","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS","keySets":[{"id":1,"id":2,"keys":["widgets.get"]}],"contexts":[]}"#.to_owned(),
        false,
    ));
    out.push((
        "duplicate key-set keys member",
        r#"{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"alice","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS","keySets":[{"id":1,"keys":["widgets.get"],"keys":[]}],"contexts":[]}"#.to_owned(),
        false,
    ));
    out.push((
        "duplicate anchor",
        with(ANCHOR, &format!("{ANCHOR},{ANCHOR}")),
        false,
    ));
    out.push((
        "requested anchor in two contexts",
        with(ANCHOR, r#"
                {"anchor":{"resource":"widgets/w1"},"requestedAnchors":[{"resource":"widgets/A"}],"claims":[]},
                {"anchor":{"resource":"widgets/w2"},"requestedAnchors":[{"resource":"widgets/A"}],"claims":[]}
            "#),
        false,
    ));
    out.push(("unknown claim kind", with("ALLOW", "FUTURE"), true));
    out.push((
        "unknown envelope field",
        with(
            r#""service":"#,
            r#""futureField":{"nested":true},"service":"#,
        ),
        true,
    ));
    out.push(("quoted id leading space", id(r#"" 1""#), false));
    out.push(("quoted id trailing space", id(r#""1 ""#), false));
    out.push(("quoted integral float id", id(r#""1.0""#), true));
    out.push(("quoted leading zero id", id(r#""01""#), false));
    out.push((
        "unquoted exponent id",
        r#"{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"alice","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS","keySets":[{"id":1e2,"keys":["widgets.get"]}],"contexts":[]}"#.to_owned(),
        true,
    ));
    out.push(("quoted plus id", id(r#""+1""#), false));
    out.push(("quoted max int32 id", id(r#""2147483647""#), true));
    out.push(("quoted over int32 id", id(r#""2147483648""#), false));
    out.push(("unquoted fractional id", id("1.5"), false));
    out.push((
        "single value for repeated key sets",
        with(KEY_SETS, r#"{"id":1,"keys":["widgets.get"]}"#),
        false,
    ));
    out.push(("null repeated key sets", with(KEY_SETS, "null"), true));
    out.push((
        "lowercase profile name",
        profile(r#""profile_scoped_claims""#),
        false,
    ));
    out.push(("profile zero", profile("0"), false));
    out.push(("profile null", profile("null"), false));
    out.push((
        "unknown context field",
        with(r#""anchor":"#, r#""futureField":1,"anchor":"#),
        true,
    ));
    out.push((
        "unknown claim field",
        with(r#""kind":"#, r#""futureField":[1,2],"kind":"#),
        true,
    ));
    out.push((
        "unknown key set field",
        with(r#""keys":"#, r#""futureField":{"x":1},"keys":"#),
        true,
    ));
    out.push((
        "unknown permission key",
        with("widgets.get", "future.get"),
        true,
    ));
    out.push(("missing expire time", with(EXPIRY, ""), false));
    out.push((
        "lowercase timestamp separator",
        timestamp_response_json("2099-01-01t00:00:00Z"),
        false,
    ));
    out.push((
        "numeric timestamp offset",
        timestamp_response_json("2099-01-01T01:00:00+01:00"),
        true,
    ));
    out.push((
        "empty protobuf resource is not root",
        r#"{"service":"widgets.example","descriptorEtag":"d","subjectContextId":"u","snapshotToken":"t","expireTime":"2099-01-01T00:00:00Z","profile":"PROFILE_SCOPED_CLAIMS"}"#.to_owned(),
        true,
    ));
    out
}

pub fn response_json_seeds() -> Vec<Vec<u8>> {
    response_json_cases()
        .into_iter()
        .map(|(_, json, _)| json.into_bytes())
        .collect()
}

pub fn timestamp_response_json(value: &str) -> String {
    assert!(
        value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-.:+".contains(&b))
    );
    envelope().replace("2099-01-01T00:00:00Z", value)
}

pub const GATEWAY_INVALID_SEGMENTS: &[&str] = &[
    "a%2Fb",
    "a%5Cb",
    "a\\b",
    "%2E",
    "%2e%2E",
    "..",
    "%252F",
    "%252e%252e",
    "%25",
    "a%2",
    "%C0%AF",
    "%ED%A0%80",
    "",
    "w1/",
    "w1//x",
];
