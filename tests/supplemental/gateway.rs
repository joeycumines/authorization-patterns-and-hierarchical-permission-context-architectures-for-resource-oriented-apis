use authz::Text;
use authz::request::{Gateway, GatewayRequest};

use crate::corpus::GATEWAY_INVALID_SEGMENTS;
use crate::support::{gateway_pairs, get_gateway, text};

fn get(target: &str) -> (Gateway, GatewayRequest) {
    let gateway = get_gateway();
    let result = gateway.normalize(&text("GET"), &text(target), &[], &[]);
    (gateway, result)
}

fn field<'a>(request: &'a GatewayRequest, name: &str) -> Option<&'a Text> {
    request
        .request
        .iter()
        .find(|(key, _)| key.as_bytes() == name.as_bytes())
        .map(|(_, value)| value)
}

#[test]
fn route_captures_exact_segments_and_rejects_bad_templates() {
    for (template, valid) in [
        ("/v1/{name=companies/*/teams/*/widgets/*}", true),
        ("/v1/{name}", true),
        ("/legacy/{name=**}:lookup", true),
        ("relative", false),
        ("/v1/{bad", false),
        ("/v1/{}", false),
        ("/v1/{name=companies//teams/*}", false),
        ("/v1/{name=}:bad-suffix", false),
    ] {
        let parsed = Gateway::parse(&text("GET"), &text("rpc"), &text(template));
        assert_eq!(parsed.is_some(), valid, "{template}");
    }

    let gateway = Gateway::parse(
        &text("GET"),
        &text("rpc"),
        &text("/v1/{name=companies/*/teams/*/widgets/*}"),
    )
    .unwrap();
    assert!(
        gateway
            .route(&text("GET"), &text("/v1/companies/A/teams/B/widgets/w1"))
            .is_some()
    );
    assert!(
        gateway
            .route(&text("POST"), &text("/v1/companies/A/teams/B/widgets/w1"))
            .is_none()
    );
    assert!(
        gateway
            .route(&text("GET"), &text("/v1/companies/A/teams/B"))
            .is_none()
    );
}

#[test]
fn normalize_merges_path_query_body_and_rejects_conflicts() {
    let gateway = get_gateway();
    let ok = gateway.normalize(
        &text("GET"),
        &text("/v1/companies/A/teams/B/widgets/w1?name=companies/A/teams/B/widgets/w1"),
        &[],
        &[
            (text("Descriptor-ETag"), text("\"abc\"")),
            (text("X-Other"), text("ignored")),
        ],
    );
    assert!(
        ok.ok,
        "unexpected error: {:?}",
        ok.error
            .as_ref()
            .map(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
    );
    assert_eq!(
        field(&ok, "name").unwrap().as_bytes(),
        b"companies/A/teams/B/widgets/w1"
    );
    assert_eq!(ok.metadata.len(), 1);
    assert_eq!(ok.metadata[0].0.as_bytes(), b"descriptor_etag");
    assert_eq!(ok.metadata[0].1.as_bytes(), b"\"abc\"");

    let body = gateway.normalize(
        &text("GET"),
        &text("/v1/companies/A/teams/B/widgets/w1"),
        &gateway_pairs(&[("name", "companies/A/teams/B/widgets/w1")]),
        &[],
    );
    assert!(
        body.ok,
        "unexpected error: {:?}",
        body.error
            .as_ref()
            .map(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
    );

    for (label, body, query, error) in [
        (
            "conflicting field",
            "",
            "name=companies/A/teams/B/widgets/w2",
            "CONFLICTING_FIELD",
        ),
        (
            "duplicate query",
            "",
            "name=companies/A/teams/B/widgets/w1&name=companies/A/teams/B/widgets/w1",
            "INVALID_QUERY",
        ),
        ("unknown query", "", "other=1", "UNKNOWN_FIELD"),
        ("bad query escape", "", "name=%2", "INVALID_QUERY"),
        ("bad query field", "", "Name=x", "INVALID_QUERY"),
    ] {
        let target = if query.is_empty() {
            "/v1/companies/A/teams/B/widgets/w1".to_owned()
        } else {
            format!("/v1/companies/A/teams/B/widgets/w1?{query}")
        };
        let body_pairs = gateway_pairs(&[("name", "companies/A/teams/B/widgets/w1")]);
        let result = gateway.normalize(
            &text("GET"),
            &text(&target),
            if body.is_empty() { &[] } else { &body_pairs },
            &[],
        );
        assert!(!result.ok, "{label}");
        assert_eq!(
            result.error.as_ref().unwrap().as_bytes(),
            error.as_bytes(),
            "{label}"
        );
    }

    assert!(
        get("/v1/companies/A/teams/B")
            .1
            .error
            .as_ref()
            .unwrap()
            .as_bytes()
            == b"NO_ROUTE"
    );
}

#[test]
fn opaque_metadata_is_read_entry_by_entry() {
    let gateway = get_gateway();
    for (raw, canonical) in [
        ("Min-Snapshot-Token", "min_snapshot_token"),
        ("Descriptor_Etag", "descriptor_etag"),
        ("descriptor-etag", "descriptor_etag"),
    ] {
        let ok = gateway.normalize(
            &text("GET"),
            &text("/v1/companies/A/teams/B/widgets/w1"),
            &[],
            &gateway_pairs(&[(raw, "v1:auth:1:8")]),
        );
        assert!(
            ok.ok,
            "{raw}: unexpected error: {:?}",
            ok.error
                .as_ref()
                .map(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
        );
        assert_eq!(ok.metadata.len(), 1);
        assert_eq!(ok.metadata[0].0.as_bytes(), canonical.as_bytes());
    }
    for headers in [
        gateway_pairs(&[("Descriptor-ETag", "a"), ("Descriptor-ETag", "a")]),
        gateway_pairs(&[("Descriptor-ETag", "a"), ("descriptor_etag", "a")]),
        gateway_pairs(&[("Descriptor-ETag", "a,b")]),
        gateway_pairs(&[("Bad Header", "x")]),
        gateway_pairs(&[("Descriptor-ETag", "a\nb")]),
    ] {
        let result = gateway.normalize(
            &text("GET"),
            &text("/v1/companies/A/teams/B/widgets/w1"),
            &[],
            &headers,
        );
        assert!(!result.ok, "accepted invalid metadata");
        assert_eq!(
            result.error.as_ref().unwrap().as_bytes(),
            b"INVALID_METADATA"
        );
    }
}

#[test]
fn path_segments_are_decoded_once_then_validated() {
    // AIP-127: decode the captured segment once, then apply the §3.4 segment
    // rule. `é` is valid once decoded; encoded or double-encoded separators
    // and dot segments remain invalid.
    let accepted = [
        ("%C3%A9", "é"),
        ("é", "é"),
        ("a%2Eb", "a.b"),
        ("x%40y%20z", "x@y z"),
        ("a%3Fb", "a?b"),
        ("%F0%9F%98%80", "😀"),
    ];
    for (encoded, expected) in accepted {
        let gateway = Gateway::parse(&text("GET"), &text("GET"), &text("/v1/{name}")).unwrap();
        let target = format!("/v1/{encoded}");
        let result = gateway.normalize(&text("GET"), &text(&target), &[], &[]);
        assert!(
            result.ok,
            "{encoded}: unexpected error: {:?}",
            result
                .error
                .as_ref()
                .map(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
        );
        assert_eq!(
            field(&result, "name").unwrap().as_bytes(),
            expected.as_bytes(),
            "{encoded}"
        );
    }
    let gateway = Gateway::parse(&text("GET"), &text("GET"), &text("/v1/{name}")).unwrap();
    for encoded in GATEWAY_INVALID_SEGMENTS {
        let target = format!("/v1/{encoded}");
        let result = gateway.normalize(&text("GET"), &text(&target), &[], &[]);
        assert!(!result.ok, "accepted invalid segment {encoded:?}");
    }

    // A name of several segments is decoded the same way, so an encoded slash
    // never moves a request to another resource.
    let (_, ok) = get("/v1/companies/A/teams/%C3%A9/widgets/a+b");
    assert_eq!(
        field(&ok, "name").unwrap().as_bytes(),
        "companies/A/teams/é/widgets/a+b".as_bytes()
    );
    for target in [
        "/v1/companies/A%2Fteams/B/widgets/w1",
        "/v1/companies/A/teams/B%2Fwidgets%2Fw1",
        "/v1/companies/A/teams/B%252Fwidgets/w1",
    ] {
        assert!(!get(target).1.ok, "{target}");
    }
}

#[test]
fn multi_segment_and_rest_routes_capture_exact_text() {
    let rest = Gateway::parse(
        &text("GET"),
        &text("rpc"),
        &text("/legacy/{name=**}:lookup"),
    )
    .unwrap();
    let result = rest.normalize(
        &text("GET"),
        &text("/legacy/companies/A/teams/B/widgets/w1:lookup"),
        &[],
        &[],
    );
    assert!(
        result.ok,
        "unexpected error: {:?}",
        result
            .error
            .as_ref()
            .map(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
    );
    assert_eq!(
        field(&result, "name").unwrap().as_bytes(),
        b"companies/A/teams/B/widgets/w1"
    );
    assert!(
        !rest
            .normalize(
                &text("GET"),
                &text("/legacy/companies/A/teams/B/widgets/w1%3Alookup"),
                &[],
                &[],
            )
            .ok
    );

    let update = Gateway::parse(
        &text("PATCH"),
        &text("rpc"),
        &text("/v1/{widget.name=companies/*/teams/*/widgets/*}"),
    )
    .unwrap();
    let ok = update.normalize(
        &text("PATCH"),
        &text("/v1/companies/A/teams/B/widgets/w1?widget.name=companies/A/teams/B/widgets/w1"),
        &[],
        &[],
    );
    assert!(
        ok.ok,
        "unexpected error: {:?}",
        ok.error
            .as_ref()
            .map(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
    );
}
