use crate::corpus::GATEWAY_INVALID_SEGMENTS;
use crate::support::*;
use authz::request::{
    Gateway, GatewayError,
    HttpMethod::{Get, Patch, Post},
};

const GET_TEMPLATE: &str = "/v1/{name=companies/*/teams/*/widgets/*}";
const TARGET: &str = "/v1/companies/A/teams/B/widgets/w1";

#[test]
fn routes_are_checked_at_registration() {
    let catalog = widgets_catalog();
    for (template, valid) in [
        ("/v1/{name=companies/*/teams/*/widgets/*}", true),
        ("/v1/{name}", true),
        ("/legacy/{name=**}:lookup", true),
        ("relative", false),
        ("/v1/{bad", false),
        ("/v1/{}", false),
        ("/v1/{name=companies//teams/*}", false),
        ("/v1/{name=}:bad-suffix", false),
        ("/v1/{unknown}", false),
        ("/v1/{name}/{name}", false),
        ("/v1/{name=**}/tail", false),
        ("/v1/{name}:", false),
    ] {
        assert_eq!(
            Gateway::new(&catalog, GET, Get, template, None).is_ok(),
            valid,
            "{template}"
        );
    }
    assert!(matches!(
        Gateway::new(&catalog, "missing", Get, GET_TEMPLATE, None),
        Err(GatewayError::UnknownMethod)
    ));
    assert!(matches!(
        Gateway::new(&catalog, GET, Post, GET_TEMPLATE, Some("missing")),
        Err(GatewayError::InvalidBodyMapping)
    ));
    let gateway = Gateway::new(&catalog, GET, Get, GET_TEMPLATE, None).unwrap();
    assert!(gateway.normalize(Get, TARGET, &[], &[]).is_ok());
    assert!(matches!(
        gateway.normalize(Post, TARGET, &[], &[]),
        Err(GatewayError::NoRoute)
    ));
    assert!(matches!(
        gateway.normalize(Get, "/v1/companies/A/teams/B", &[], &[]),
        Err(GatewayError::NoRoute)
    ));
}

#[test]
fn query_metadata_and_path_preserve_identity() {
    use GatewayError::*;
    let catalog = widgets_catalog();
    let gateway = Gateway::new(&catalog, GET, Get, GET_TEMPLATE, None).unwrap();
    for (raw, canonical) in [
        ("Min-Snapshot-Token", "min_snapshot_token"),
        ("Descriptor_Etag", "descriptor_etag"),
        ("descriptor-etag", "descriptor_etag"),
    ] {
        let ok = gateway
            .normalize(
                Get,
                &format!("{TARGET}?name={CHILD}"),
                &[],
                &gateway_pairs(&[(raw, "v1:auth:1:8"), ("X-Other", "ignored")]),
            )
            .unwrap();
        assert_eq!(ok.metadata, [(text(canonical), text("v1:auth:1:8"))]);
        assert_eq!(ok.call.rpc, GET);
        assert_eq!(
            ok.call.body,
            br#"{"name":"companies/A/teams/B/widgets/w1"}"#
        );
    }
    for (query, error) in [
        ("name=companies/A/teams/B/widgets/w2", ConflictingField),
        (
            "name=companies/A/teams/B/widgets/w1&name=companies/A/teams/B/widgets/w1",
            InvalidQuery,
        ),
        ("other=1", UnknownField),
        ("name=%2", InvalidQuery),
        ("Name=x", InvalidQuery),
    ] {
        assert_eq!(
            gateway
                .normalize(Get, &format!("{TARGET}?{query}"), &[], &[])
                .err(),
            Some(error),
            "{query}"
        );
    }
    assert_eq!(
        gateway.normalize(Get, TARGET, b"{}", &[]).err(),
        Some(InvalidBodyMapping)
    );
    for headers in [
        gateway_pairs(&[("Descriptor-ETag", "a"), ("Descriptor-ETag", "a")]),
        gateway_pairs(&[("Descriptor-ETag", "a"), ("descriptor_etag", "a")]),
        gateway_pairs(&[("Descriptor-ETag", "a,b")]),
        gateway_pairs(&[("Bad Header", "x")]),
        gateway_pairs(&[("Descriptor-ETag", "a\nb")]),
    ] {
        assert_eq!(
            gateway.normalize(Get, TARGET, &[], &headers).err(),
            Some(InvalidMetadata)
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

    let catalog = widgets_catalog();
    let single = Gateway::new(&catalog, GET, Get, "/v1/{name}", None).unwrap();
    for (encoded, expected) in accepted {
        let result = single
            .normalize(Get, &format!("/v1/{encoded}"), &[], &[])
            .unwrap();
        assert_eq!(
            result.call.body,
            format!(r#"{{"name":"{expected}"}}"#).as_bytes()
        );
    }
    for encoded in GATEWAY_INVALID_SEGMENTS {
        assert!(
            single
                .normalize(Get, &format!("/v1/{encoded}"), &[], &[])
                .is_err(),
            "{encoded}"
        );
    }
    let route = Gateway::new(&catalog, GET, Get, GET_TEMPLATE, None).unwrap();
    let result = route
        .normalize(Get, "/v1/companies/A/teams/%C3%A9/widgets/a+b", &[], &[])
        .unwrap();
    assert_eq!(
        result.call.body,
        r#"{"name":"companies/A/teams/é/widgets/a+b"}"#.as_bytes()
    );
    for path in [
        "/v1/companies/A%2Fteams/B/widgets/w1",
        "/v1/companies/A/teams/B%2Fwidgets%2Fw1",
        "/v1/companies/A/teams/B%252Fwidgets/w1",
    ] {
        assert!(route.normalize(Get, path, &[], &[]).is_err(), "{path}");
    }
}

#[test]
fn typed_fields_and_custom_verbs_feed_the_rpc_decoder() {
    let catalog = suite_catalog();
    let route = Gateway::new(&catalog, SUITE_GET, Get, "/legacy/{name=**}:lookup", None).unwrap();
    let ok = route
        .normalize(
            Get,
            "/legacy/companies/A/teams/B/widgets/w1:lookup?counts=1&counts=2&state=READY&note=a+b",
            &[],
            &[],
        )
        .unwrap();
    assert_eq!(
        ok.call.body,
        br#"{"name":"companies/A/teams/B/widgets/w1","counts":[1,2],"state":"READY","note":"a b"}"#
    );
    assert!(
        route
            .normalize(
                Get,
                "/legacy/companies/A/teams/B/widgets/w1%3Alookup",
                &[],
                &[]
            )
            .is_err()
    );
    assert!(
        route
            .normalize(
                Get,
                "/legacy/companies/A/teams/B/widgets/w1:lookup?counts=no",
                &[],
                &[]
            )
            .is_err()
    );
    let server = server_with(catalog, viewer_policy(nm(TEAM)));
    let step = server
        .pin(&caller(), "r1")
        .unwrap()
        .authorize(ok.call.as_call())
        .unwrap();
    let authz::server::Step::Pending(p) = step else {
        panic!("Get needs a row")
    };
    assert_eq!(row_demand(&p).target(), &nm(CHILD));
}

#[test]
fn nested_path_capture_merges_into_patch_body_and_triggers_the_same_guard() {
    let catalog = suite_catalog();
    let template = "/v1/{widget.name=companies/*/teams/*/widgets/*}";
    let route = Gateway::new(&catalog, SUITE_UPDATE, Patch, template, Some("widget")).unwrap();
    let body = br#"{"owner":"alice"}"#;
    let ok = route
        .normalize(
            Patch,
            &format!("{TARGET}?allowMissing=false&updateMask=owner"),
            body,
            &[],
        )
        .unwrap();
    assert_eq!(ok.call.body,br#"{"widget":{"owner":"alice","name":"companies/A/teams/B/widgets/w1"},"allowMissing":false,"updateMask":"owner"}"#);
    assert_eq!(
        route
            .normalize(Patch, TARGET, br#"{"name":"x"}"#, &[])
            .err(),
        Some(GatewayError::ConflictingField)
    );
    let whole = Gateway::new(&catalog, SUITE_UPDATE, Patch, template, Some("*")).unwrap();
    assert!(
        whole
            .normalize(
                Patch,
                TARGET,
                br#"{"widget":{"name":"companies/A/teams/B/widgets/w1"}}"#,
                &[]
            )
            .is_ok()
    );
    let mut policy = authz::policy::Policy::new();
    policy.assign_subject(
        "alice",
        permit(nm(TEAM), vec![operation_selector("update")]),
    );
    let server = server_with(catalog, policy);
    let denial = server
        .authorize(&caller(), ok.call.as_call())
        .err()
        .unwrap();
    assert_eq!(denial.permission(), "widgets.setOwner");
}
