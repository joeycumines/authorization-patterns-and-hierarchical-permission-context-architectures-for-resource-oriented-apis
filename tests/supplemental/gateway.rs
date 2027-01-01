use crate::batch::api;
use crate::corpus::GATEWAY_INVALID_SEGMENTS;
use crate::support::desc::*;
use crate::support::*;
use authz::Name;
use authz::context::Projection;
use authz::descriptor::Catalog;
use authz::policy::{ErrorPolicy, Policy};
use authz::request::{
    Gateway, GatewayError,
    HttpMethod::{Get, Patch, Post},
};
use authz::server::{Code, Handlers, Obligation, Server, Step};
use authz::store::Store;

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

/// A client sends the ETag it was given (AIP-154), and a gateway refuses a
/// header that could be two values joined by a comma.
#[test]
fn an_issued_etag_is_one_header_value() {
    let bytes = include_bytes!("../fixtures/partials.pb");
    let catalog = Catalog::interpret(bytes, "partials.v1.WidgetService").unwrap();
    let rpc = "partials.v1.WidgetService/BatchDeleteWidgets";
    let etag = authz::server::descriptor_etag(&catalog);
    let gateway = Gateway::new(&catalog, rpc, Post, "/v1/widgets:batchDelete", Some("*")).unwrap();
    let headers = gateway_pairs(&[("descriptor-etag", &etag)]);
    let request = gateway
        .normalize(Post, "/v1/widgets:batchDelete", b"{}", &headers)
        .unwrap();
    assert_eq!(request.metadata, [(text("descriptor_etag"), etag)]);
}

#[test]
fn path_segments_are_decoded_once_then_validated() {
    // AIP-127: the captured segment is decoded once. `é` is valid once decoded;
    // encoded separators and dot segments are not.
    let accepted = [
        ("%C3%A9", "é"),
        ("é", "é"),
        ("a%2Eb", "a.b"),
        ("x%40y%20z", "x@y z"),
        ("a%3Fb", "a?b"),
        ("%2Ea", ".a"),
        ("a%2E", "a."),
        ("%F0%9F%98%80", "😀"),
        ("100%25", "100%"),
        ("%252F", "%2F"),
        ("%252e%252e", "%2e%2e"),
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
    ] {
        assert!(route.normalize(Get, path, &[], &[]).is_err(), "{path}");
    }
}

/// §3.4: no name that a requirement is on holds a percent sign. So the call is
/// refused like any other on a malformed name, which says what was denied. A
/// policy of the service's own gets the name as it was sent.
#[test]
fn whether_a_name_may_hold_a_percent_sign_is_for_the_method_to_say() {
    let catalog = |authz| {
        let messages = [message_def(
            "InspectWidgetRequest",
            &[name_request_field()],
            &[],
        )];
        api("InspectWidget", authz, ".etag.v1.Widget", false, &messages)
    };
    let declared = requirements(&[requirement(1, "inspect", Some("name"), None, &[])]);
    let policies = || Handlers {
        policies: vec!["inspect".into()],
        ..Handlers::none()
    };
    let rpc = "etag.v1.WidgetService/InspectWidget";
    for (authz, handlers, is_declared) in [
        (declared, Handlers::none(), true),
        (handler_policy("inspect"), policies(), false),
    ] {
        let mut policy = Policy::new();
        policy.assign_subject("alice", permit(Name::root(), vec![read_selector()]));
        let store = Store::new(catalog(authz), policy, Projection::Direct).unwrap();
        let server = Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap();
        let gateway = Gateway::new(server.store().catalog(), rpc, Get, GET_TEMPLATE, None).unwrap();
        for (encoded, name) in [
            ("w1", CHILD.to_owned()),
            ("w%251", CHILD.replace("w1", "w%1")),
            ("%252F", CHILD.replace("w1", "%2F")),
        ] {
            let request = gateway
                .normalize(Get, &TARGET.replace("w1", encoded), &[], &[])
                .unwrap();
            let pin = server.pin(&caller(), "r1").unwrap();
            let step = pin.authorize(request.call.as_call());
            if !is_declared {
                let Ok(Step::Pending(pending)) = step else {
                    panic!("the policy has not been asked");
                };
                assert!(matches!(pending.obligation(), Obligation::HandlerPolicy(_)));
            } else if encoded == "w1" {
                assert!(step.is_ok());
            } else {
                let denial = step.err().expect("the name is malformed");
                assert_eq!(denial.code(), Code::PermissionDenied);
                assert_eq!(denial.permission(), "widgets.inspect");
                assert_eq!(denial.resource(), name);
            }
        }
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

/// google/api/http.proto: `Segment = "*" | "**" | LITERAL | Variable`, where
/// `*` is one segment, `**` is zero or more and comes last, and a literal is
/// percent-encoded before it is matched.
#[test]
fn bare_wildcards_and_encoded_literals_match_segments() {
    let catalog = suite_catalog();
    for (template, target, name) in [
        ("/*/{name=**}", "/v7/widgets/w1", Some("widgets/w1")),
        ("/*/{name=**}", "/v7", Some("")),
        ("/v1/{name=**}", "/v1", Some("")),
        ("/{name}/**", "/w1/any/thing", Some("w1")),
        ("/{name}/**", "/w1", Some("w1")),
        ("/{name=**}", "/", Some("")),
        ("/{name=**}:lookup", "/:lookup", Some("")),
        ("/caf%C3%A9/{name}", "/café/w1", Some("w1")),
        (
            "/v1/{name=caf%C3%A9/*}",
            "/v1/caf%c3%a9/w1",
            Some("café/w1"),
        ),
        ("/*/{name}", "/w1", None),
        ("/*/{name}", "//w1", None),
        ("/v1/{name}", "/", None),
    ] {
        let route = Gateway::new(&catalog, SUITE_GET, Get, template, None).expect(template);
        let result = route.normalize(Get, target, &[], &[]);
        match name {
            Some(name) => assert_eq!(
                result.expect(target).call.body,
                format!(r#"{{"name":"{name}"}}"#).as_bytes(),
                "{template} {target}"
            ),
            None => assert_eq!(result.err(), Some(GatewayError::NoRoute), "{target}"),
        }
    }
    // `**` closes the path, a stray `*` is not a literal, and a literal that
    // no request path can spell is refused when the route is declared.
    for template in [
        "/**/{name}",
        "/v1/{name=**}/**",
        "/w*/{name}",
        "/v1%2F/{name}",
        "/%2/{name}",
        "/../{name}",
    ] {
        assert_eq!(
            Gateway::new(&catalog, SUITE_GET, Get, template, None).err(),
            Some(GatewayError::InvalidTemplate),
            "{template}"
        );
    }
}

/// AIP-127: the body names one top-level field, which is neither repeated nor
/// a URI parameter. A path variable is spelled as in the protobuf file.
#[test]
fn a_body_field_is_singular_and_not_a_path_variable() {
    let catalog = suite_catalog();
    for (field, valid) in [
        ("note", true),
        ("value", true),
        ("counts", false),
        ("flags", false),
        ("name", false),
        ("value.x", false),
    ] {
        let route = Gateway::new(&catalog, SUITE_GET, Post, "/v1/{name=**}", Some(field));
        assert_eq!(route.is_ok(), valid, "{field}");
        if !valid {
            assert_eq!(route.err(), Some(GatewayError::InvalidBodyMapping));
        }
    }
    for (variable, valid) in [
        ("signed_count", true),
        ("signedCount", false),
        ("counts", false),
        ("mask", false),
        ("flags", false),
    ] {
        let template = format!("/v1/{{{variable}}}");
        let route = Gateway::new(&catalog, SUITE_GET, Get, &template, None);
        assert_eq!(route.is_ok(), valid, "{variable}");
        if !valid {
            assert_eq!(route.err(), Some(GatewayError::InvalidTemplate));
        }
    }
}

/// google/api/http.proto: a field is carried by the path, the body or the
/// query. `*` leaves nothing for the query, and a repeated message has no
/// query spelling.
#[test]
fn a_query_parameter_names_only_a_field_the_body_does_not_carry() {
    use GatewayError::*;
    let catalog = suite_catalog();
    let path = "/v1/{widget.name=companies/*/teams/*/widgets/*}";
    let one = Gateway::new(&catalog, SUITE_UPDATE, Patch, path, Some("widget")).unwrap();
    let whole = Gateway::new(&catalog, SUITE_UPDATE, Patch, path, Some("*")).unwrap();
    let body = br#"{"summary":"s"}"#;
    let send = |route: &Gateway, query: &str, body: &[u8]| {
        route
            .normalize(Patch, &format!("{TARGET}?{query}"), body, &[])
            .err()
    };
    assert_eq!(
        send(&one, "updateMask=summary&allow_missing=true", body),
        None
    );
    // Otherwise a caller could write a field that the body omitted.
    for query in ["widget.owner=alice", "widget.metadata.reviewOwner=x"] {
        assert_eq!(send(&one, query, body), Some(ConflictingField), "{query}");
    }
    let sent = br#"{"widget":{"summary":"s"},"allowMissing":true}"#;
    assert_eq!(send(&whole, "", sent), None);
    for query in ["updateMask=summary", "allowMissing=true"] {
        assert_eq!(send(&whole, query, sent), Some(ConflictingField), "{query}");
    }
    let get = Gateway::new(&catalog, SUITE_GET, Get, "/v1/{name=**}", None).unwrap();
    let ask = |query: &str| {
        get.normalize(Get, &format!("/v1/w?{query}"), &[], &[])
            .err()
    };
    assert_eq!(ask("flags=true"), Some(UnknownField));
    assert_eq!(ask("flags.a=true"), Some(UnknownField));
    assert_eq!(ask("mask=note&duration=1s&wrapped=5"), None);
}

/// AIP-127: well-known types in a query follow the ProtoJSON encoding, so a
/// wrapped boolean is a boolean.
#[test]
fn a_wrapped_boolean_is_a_boolean_in_a_query() {
    use crate::support::desc::*;
    let wrappers = proto3_file(
        "google/protobuf/wrappers.proto",
        "google.protobuf",
        &[],
        &[rec(
            4,
            &message_def("BoolValue", &[field_def("value", 1, 8, &[])], &[]),
        )],
    );
    let wrapped = field_def(
        "strict",
        2,
        11,
        &[str_field(6, ".google.protobuf.BoolValue")],
    );
    let bytes = build_service(
        "GetWidget",
        msg(&[standard(&[])]),
        &[name_request_field(), wrapped],
        "Widget",
        &[],
        &[],
        vec![wrappers],
        &["google/protobuf/wrappers.proto"],
    );
    let catalog = catalog(&bytes, "etag.v1.WidgetService");
    let route = Gateway::new(
        &catalog,
        "etag.v1.WidgetService/GetWidget",
        Get,
        "/v1/{name}",
        None,
    )
    .unwrap();
    let ask = |value: &str| route.normalize(Get, &format!("/v1/w?strict={value}"), &[], &[]);
    assert_eq!(
        ask("true").unwrap().call.body,
        br#"{"name":"w","strict":true}"#
    );
    assert_eq!(ask("yes").err(), Some(GatewayError::InvalidQuery));
}
