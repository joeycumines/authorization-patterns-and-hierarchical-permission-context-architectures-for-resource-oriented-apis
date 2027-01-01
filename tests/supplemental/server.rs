use authz::Name;
use authz::descriptor::Catalog;
use authz::policy::{ErrorPolicy, Facts, Grant, Selection, Selector};
use authz::policy::{Policy, Role};
use authz::request::Gateway;
use authz::server::{
    Code, Effect, Handlers, Obligation, PolicyOutcome, Presence, Server, Status, Step,
};

use crate::support::desc::*;
use crate::support::*;

fn handful(grant: Grant) -> Policy {
    let mut policy = Policy::new();
    policy.assign_subject("alice", grant);
    policy
}

#[test]
fn standard_get_enforces_scope_and_read_lifecycle() {
    let widgets = widgets_catalog();
    let server = server_with(widgets, viewer_policy(nm(TEAM)));
    let gate = server
        .pin(&caller(), "r7")
        .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
        .unwrap();
    let Step::Pending(read) = gate else {
        panic!("Get requires an observation");
    };
    assert_eq!(
        row_demand(&read).target().as_str().as_bytes(),
        CHILD.as_bytes()
    );
    assert_eq!(read.revision().as_bytes(), b"r7");
    assert_eq!(read.subject_context().as_bytes(), b"alice/session-1");
    assert!(row_demand(&read).predicates().is_empty());
    assert!(row_demand(&read).evaluations().is_empty());
    let done = read
        .resume(authz::server::Evidence::Row(observation(
            &nm(CHILD),
            "r7",
            Presence::Member(Facts::unknown()),
        )))
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(done.effects(), [Effect::Read(name)] if *name == nm(CHILD)));
    assert!(done.failed_requests().is_empty());

    for row in [Presence::Absent, Presence::NonMember] {
        let gate = server
            .pin(&caller(), "r7")
            .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
            .unwrap();
        let Step::Pending(read) = gate else { panic!() };
        let status = read
            .resume(authz::server::Evidence::Row(observation(
                &nm(CHILD),
                "r7",
                row,
            )))
            .err()
            .unwrap();
        assert_eq!(status.code(), Code::NotFound);
    }

    let gate = server
        .pin(&caller(), "r7")
        .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
        .unwrap();
    let Step::Pending(read) = gate else { panic!() };
    assert_eq!(
        read.resume(authz::server::Evidence::Row(observation(
            &nm(CHILD),
            "r8",
            member()
        )))
        .err()
        .unwrap()
        .code(),
        Code::ServerFault
    );

    let status = server
        .pin(&caller(), "r7")
        .and_then(|pin| pin.authorize(get_call(OTHER).as_call()))
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(status.domain().as_bytes(), b"widgets.example");
    assert_eq!(status.reason().as_bytes(), b"PERMISSION_DENIED");
    assert_eq!(status.permission().as_bytes(), b"widgets.get");
    assert_eq!(status.resource().as_bytes(), OTHER.as_bytes());
    assert_eq!(
        status.message().as_bytes(),
        format!("Permission 'widgets.get' denied on resource '{OTHER}' (or it might not exist).")
            .as_bytes()
    );

    let list = server
        .pin(&caller(), "r7")
        .and_then(|pin| pin.authorize(call(LIST, bytes_field(1, TEAM.as_bytes())).as_call()))
        .unwrap();
    match list {
        Step::Ready(outcome) => {
            assert!(matches!(outcome.effects(), [Effect::List(name)] if *name == nm(TEAM)));
        }
        Step::Pending(_) => panic!("uniform List completes without a row read"),
    }
}

#[test]
fn wildcard_list_uses_universal_coverage_and_restricted_credentials() {
    let widgets = widgets_catalog();
    let wildcard = "companies/A/teams/-";
    let list = bytes_field(1, wildcard.as_bytes());
    let call = call(LIST, list);
    let root = server_with(widgets, viewer_policy(Name::root()));
    assert!(
        root.pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call.as_call()))
            .is_ok()
    );
    let team = server_with(widgets_catalog(), viewer_policy(nm(TEAM)));
    assert_eq!(
        team.pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call.as_call()))
            .err()
            .unwrap()
            .code(),
        Code::PermissionDenied
    );
    let mut read_only = caller();
    read_only = read_only.with_ceiling(read_only_ceiling());
    assert!(
        root.pin(&read_only, "r1")
            .and_then(|pin| pin.authorize(call.as_call()))
            .is_ok()
    );
}

#[test]
fn custom_methods_are_authorized_by_their_declared_requirements() {
    let catalog = suite_catalog();
    let mut policy = Policy::new();
    policy.roles.push(Role::new(
        "inspector",
        vec![
            Selector::operation(TYPE, "inspect"),
            Selector::operation(TYPE, "compare"),
        ],
    ));
    policy.assign_subject(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("inspector")])),
    );
    let server = server_with(catalog, policy);
    let request = call(
        SUITE_INSPECT,
        concat(&[
            message_field(2, &bytes_field(1, CHILD.as_bytes())),
            bytes_field(3, OTHER.as_bytes()),
        ]),
    );
    let gate = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(request.as_call()))
        .expect("a custom method with both requirements granted must proceed");
    assert!(matches!(gate, Step::Pending(_)));

    // Removing one requirement's grant must deny without a row read.
    let mut partial = Policy::new();
    partial.roles.push(Role::new(
        "inspector",
        vec![Selector::operation(TYPE, "inspect")],
    ));
    partial.assign_subject(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("inspector")])),
    );
    let server = server_with(suite_catalog(), partial);
    assert_eq!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(request.as_call()))
            .err()
            .unwrap()
            .code(),
        Code::PermissionDenied
    );
}

#[test]
fn field_guards_are_enforced_on_standard_writes() {
    // Omitted update mask writes the populated guarded display_name field.
    let update = concat(&[message_field(
        1,
        &concat(&[
            bytes_field(1, CHILD.as_bytes()),
            bytes_field(2, b"new display name"),
        ]),
    )]);
    let mut unguarded = Policy::new();
    unguarded.roles.push(Role::new(
        "writer",
        vec![Selector::operation(TYPE, "update")],
    ));
    unguarded.assign_subject(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("writer")])),
    );
    let server = server_with(suite_catalog(), unguarded);
    let result = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(SUITE_UPDATE, update.clone()).as_call()));
    assert_eq!(
        result.err().map(|status| status.code()),
        Some(Code::PermissionDenied),
        "guarded field was written without setDisplayName"
    );

    // Granting the guard operation must make the same write proceed.
    let mut guarded = Policy::new();
    guarded.roles.push(Role::new(
        "writer",
        vec![
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "setDisplayName"),
        ],
    ));
    guarded.assign_subject(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("writer")])),
    );
    let server = server_with(suite_catalog(), guarded);
    assert!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, update).as_call()))
            .is_ok()
    );
}

#[test]
fn create_with_a_guarded_field_requires_the_guard() {
    let request = concat(&[
        bytes_field(1, TEAM.as_bytes()),
        message_field(
            2,
            &concat(&[bytes_field(1, CHILD.as_bytes()), bytes_field(5, b"owner")]),
        ),
    ]);
    let policy = handful(permit(
        Name::root(),
        vec![Selector::operation(TYPE, "create")],
    ));
    let server = server_with(suite_catalog(), policy);
    assert_eq!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_CREATE, request).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied)
    );
}

/// `Struct`, `ListValue` and `Any` write what they hold without naming a
/// field. The guard must still see it, exactly as in the binary encoding.
#[test]
fn json_containers_reach_their_guards() {
    let rpc = "wellknown.v1.WidgetService/CreateWidget";
    let decide = |request: authz::request::EncodedCall| {
        let catalog = Catalog::interpret(
            include_bytes!("../fixtures/wellknown.pb"),
            "wellknown.v1.WidgetService",
        )
        .unwrap();
        let policy = handful(permit(
            Name::root(),
            vec![Selector::operation("widgets.example/Widget", "create")],
        ));
        let store =
            authz::store::Store::new(catalog, policy, authz::context::Projection::Direct).unwrap();
        let server = Server::register(store, Handlers::none(), ErrorPolicy::FailClosed).unwrap();
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(request.as_call()))
            .err()
            .map(|status| status.code())
    };
    let json = |widget: &str| {
        decide(json_call(
            rpc,
            &format!(r#"{{"parent":"teams/a","widget":{{{widget}}}}}"#),
        ))
    };
    let binary = |field, value: &[u8]| {
        let widget = message_field(2, &message_field(field, value));
        decide(call(rpc, concat(&[bytes_field(1, b"teams/a"), widget])))
    };
    let entry = message_field(1, &bytes_field(1, b"k"));
    let url = "type.googleapis.com/google.protobuf.Empty";
    let any = format!(r#""extra":{{"@type":"{url}"}}"#);
    for (text, field, value) in [
        (r#""labels":{"k":null}"#, 11, &entry[..]),
        (r#""rows":[null]"#, 13, &message_field(1, b"")[..]),
        (&any, 15, &bytes_field(1, url.as_bytes())[..]),
    ] {
        assert_eq!(json(text), Some(Code::PermissionDenied), "{text}");
        assert_eq!(binary(field, value), Some(Code::PermissionDenied), "{text}");
    }
    // An empty message writes nothing (§4.5).
    for (text, field) in [
        (r#""labels":{}"#, 11),
        (r#""rows":[]"#, 13),
        (r#""extra":{}"#, 15),
    ] {
        assert_eq!(json(text), None, "{text}");
        assert_eq!(binary(field, b""), None, "{text}");
    }
    // An Any that holds something must say what.
    for text in [r#""extra":{"value":"1s"}"#, r#""extra":{"@type":""}"#] {
        assert_eq!(json(text), Some(Code::PermissionDenied), "{text}");
    }
}

/// Some runtimes keep a number that a closed enum does not declare, so a
/// handler could write it. The guard on the field runs for it (§4.5).
#[test]
fn an_undeclared_number_of_a_closed_enum_is_written() {
    let label = |name, number| rec(2, &msg(&[str_field(1, name), num(2, number)]));
    let closed = rec(3, &rec(7, &num(2, 2)));
    let color = msg(&[
        str_field(1, "Color"),
        label("COLOR_UNSPECIFIED", 0),
        label("RED", 1),
        closed,
    ]);
    let guard = rec(8, &msg(&[field_authz(1, "setColor")]));
    let pattern = "companies/{company}/teams/{team}/widgets/{widget}";
    let widget = message_def(
        "Widget",
        &[
            field_def("name", 1, 9, &[]),
            field_def("color", 2, 14, &[str_field(6, ".etag.v1.Color"), guard]),
        ],
        &[rec(7, &resource_options(TYPE, pattern, "widgets"))],
    );
    let of = |message| str_field(6, message);
    let request = [
        field_def("widget", 1, 11, &[of(".etag.v1.Widget")]),
        field_def("update_mask", 2, 11, &[of(".google.protobuf.FieldMask")]),
    ];
    let update = rpc_def(
        "UpdateWidget",
        ".etag.v1.UpdateWidgetRequest",
        ".etag.v1.Widget",
        &[rec(4, &method_options(standard(&[])))],
        &[],
    );
    let options = rec(3, &service_options(DOMAIN, true));
    let mut files = base_files();
    files.push(msg(&[
        str_field(1, "api.proto"),
        str_field(2, "etag.v1"),
        str_field(3, "authz/v1/annotations.proto"),
        str_field(3, "google/api/resource.proto"),
        rec(4, &widget),
        rec(4, &message_def("UpdateWidgetRequest", &request, &[])),
        rec(5, &color),
        rec(6, &service_def("WidgetService", &[options], &[update])),
        str_field(12, "editions"),
        num(14, 1000),
    ]));
    let server = |keys| {
        let catalog = catalog(&file_set(&files), "etag.v1.WidgetService");
        server_with(catalog, writer_policy(keys))
    };
    let ask = |keys, color: &[u8]| {
        let widget = concat(&[str_field(1, CHILD), color.to_vec()]);
        let call = call("etag.v1.WidgetService/UpdateWidget", rec(1, &widget));
        let server = server(keys);
        let pin = server.pin(&caller(), "r1").unwrap();
        let status = pin.authorize(call.as_call()).err();
        status.map(|status| status.permission().to_string())
    };
    let guarded = Some("widgets.setColor".to_string());
    for number in [0, 1, 7] {
        assert_eq!(ask(&["update"], &num(2, number)), guarded, "{number}");
        assert_eq!(ask(&["update", "setColor"], &num(2, number)), None);
    }
    assert_eq!(ask(&["update"], &[]), None);
}

/// An omitted mask writes the populated leaves (§4.5), and JSON text names none
/// of those inside a dynamic value. They are the same as in the binary form.
#[test]
fn json_dynamic_values_write_the_leaves_of_their_binary_form() {
    let rpc = "wellknown.v1.WidgetService/CreateWidget";
    let catalog = Catalog::interpret(
        include_bytes!("../fixtures/wellknown.pb"),
        "wellknown.v1.WidgetService",
    )
    .unwrap();
    let everything = Selector::class(
        "widgets.example/Widget",
        authz::descriptor::AccessClass::Update,
    );
    let creating = Selector::operation("widgets.example/Widget", "create");
    let server = server_with(
        catalog,
        handful(permit(Name::root(), vec![everything, creating])),
    );
    let pin = server.pin(&caller(), "r1").unwrap();
    let written = |request: authz::request::EncodedCall| {
        let Step::Pending(pending) = pin.authorize(request.as_call()).unwrap() else {
            panic!("a create reads its parent");
        };
        let writes = pending.plan().unwrap().writes();
        writes[0].populated().unwrap().to_vec()
    };
    let url = "type.googleapis.com/google.protobuf.Duration";
    let typed = format!(r#""extra":{{"@type":"{url}"}}"#);
    let filled = format!(r#""extra":{{"@type":"{url}","value":"1s"}}"#);
    let (named, second) = (bytes_field(1, url.as_bytes()), bytes_field(2, b"\x08\x01"));
    let entry = message_field(1, &bytes_field(1, b"k"));
    for (text, field, value, leaves) in [
        (&typed[..], 15, named.clone(), &["extra.type_url"][..]),
        (
            &filled,
            15,
            concat(&[named, second]),
            &["extra.type_url", "extra.value"],
        ),
        (
            r#""anything":[null]"#,
            12,
            message_field(6, &message_field(1, b"")),
            &["anything.list_value.values"],
        ),
        (
            r#""anything":{"k":null}"#,
            12,
            message_field(5, &entry),
            &["anything.struct_value.fields"],
        ),
        // An empty member of a oneof is still the one selected.
        (
            r#""anything":[]"#,
            12,
            message_field(6, b""),
            &["anything.list_value"],
        ),
        (
            r#""anything":{}"#,
            12,
            message_field(5, b""),
            &["anything.struct_value"],
        ),
    ] {
        let json = format!(r#"{{"parent":"teams/a","widget":{{{text}}}}}"#);
        assert_eq!(written(json_call(rpc, &json)), leaves, "{text}");
        let widget = message_field(2, &message_field(field, &value));
        let body = concat(&[bytes_field(1, b"teams/a"), widget]);
        assert_eq!(written(call(rpc, body)), leaves, "{text} in binary");
    }
}

#[test]
fn batch_get_checks_every_item_atomically() {
    let requests = batch_get_body(&[CHILD, OTHER]);
    let deny_other = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    assert_eq!(
        deny_other
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_BATCH_GET, requests.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied)
    );
    let allow_all = server_with(suite_catalog(), viewer_policy(Name::root()));
    assert!(
        allow_all
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_BATCH_GET, requests).as_call()))
            .is_ok()
    );
}

#[test]
fn upsert_requires_create_on_the_parent_only_when_allow_missing() {
    let body = suite_update_binary(CHILD, true, &[]);
    let update_only = handful(permit(
        Name::root(),
        vec![Selector::operation(TYPE, "update")],
    ));
    let server = server_with(suite_catalog(), update_only);
    assert_eq!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, body.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied)
    );
    let both = handful(permit(
        Name::root(),
        vec![
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "create"),
        ],
    ));
    let server = server_with(suite_catalog(), both);
    assert!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, body).as_call()))
            .is_ok()
    );
    let no_upsert = suite_update_binary(CHILD, false, &[]);
    let server = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![Selector::operation(TYPE, "update")],
        )),
    );
    assert!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, no_upsert).as_call()))
            .is_ok()
    );
}

#[test]
fn read_only_credentials_exclude_mutating_methods() {
    let catalog = suite_catalog();
    let role = Role::new(
        "all",
        vec![
            Selector::class(TYPE, authz::descriptor::AccessClass::Read),
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "create"),
        ],
    );
    let mut policy = Policy::new();
    policy.roles.push(role);
    policy.assign_subject(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("all")])),
    );
    let server = server_with(catalog, policy);
    let mut read_only = caller();
    read_only = read_only.with_ceiling(read_only_ceiling());
    assert!(
        server
            .pin(&read_only, "r1")
            .and_then(|pin| pin.authorize(suite_get_call(CHILD).as_call()))
            .is_ok()
    );
    let body = suite_update_binary(CHILD, false, &[]);
    assert_eq!(
        server
            .pin(&read_only, "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, body).as_call()))
            .err()
            .unwrap()
            .code(),
        Code::PermissionDenied
    );
    assert_eq!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
            .err()
            .unwrap()
            .code(),
        Code::PermissionDenied
    );
}

#[test]
fn handler_policy_methods_require_registration_and_expose_an_obligation() {
    let catalog = Catalog::interpret(
        &desc::build_service(
            "GetWidget",
            desc::handler_policy("inspect_policy"),
            &[desc::name_request_field()],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ),
        "etag.v1.WidgetService",
    )
    .unwrap();
    let policy = Policy::new();
    assert_eq!(
        authz::store::Store::new(
            Catalog::interpret(
                &desc::build_service(
                    "GetWidget",
                    desc::handler_policy("inspect_policy"),
                    &[desc::name_request_field()],
                    "Widget",
                    &[],
                    &[],
                    vec![],
                    &[],
                ),
                "etag.v1.WidgetService",
            )
            .unwrap(),
            Policy::new(),
            authz::context::Projection::Direct
        )
        .and_then(|store| Server::register(store, Handlers::none(), ErrorPolicy::FailClosed))
        .err(),
        Some(authz::policy::PolicyError::MissingHandler)
    );
    let mut handlers = Handlers::none();
    handlers.policies.push(text("inspect_policy"));
    let server = authz::store::Store::new(catalog, policy, authz::context::Projection::Direct)
        .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
        .unwrap();
    let gate = server
        .pin(&caller(), "r1")
        .and_then(|pin| {
            pin.authorize(
                call(
                    "etag.v1.WidgetService/GetWidget",
                    suite_get_call_bytes(CHILD),
                )
                .as_call(),
            )
        })
        .unwrap();
    let Step::Pending(pending) = gate else {
        panic!("policy has not run")
    };
    assert!(
        matches!(pending.obligation(), Obligation::HandlerPolicy(name) if name == "inspect_policy")
    );
    let outcome = pending
        .resume(authz::server::Evidence::Policy {
            name: "inspect_policy".into(),
            revision: "r1".into(),
            outcome: PolicyOutcome::Allowed,
        })
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(outcome.effects(), [Effect::NoChange]));
}

#[test]
fn status_constructors_have_stable_reason_and_empty_resource() {
    let domain = text(DOMAIN);
    for (code, reason, status) in [
        (
            Code::InvalidArgument,
            "INVALID_ARGUMENT",
            Status::invalid_argument(&domain),
        ),
        (Code::NotFound, "NOT_FOUND", Status::not_found(&domain)),
        (
            Code::AlreadyExists,
            "ALREADY_EXISTS",
            Status::already_exists(&domain),
        ),
        (
            Code::FailedPrecondition,
            "FAILED_PRECONDITION",
            Status::failed_precondition(&domain),
        ),
        (Code::Aborted, "ABORTED", Status::aborted(&domain)),
        (
            Code::Unimplemented,
            "UNIMPLEMENTED",
            Status::unimplemented(&domain),
        ),
        (
            Code::Unavailable,
            "UNAVAILABLE",
            Status::unavailable(&domain),
        ),
    ] {
        assert_eq!(status.code(), code);
        assert_eq!(status.reason().as_bytes(), reason.as_bytes());
        assert_eq!(status.domain().as_bytes(), DOMAIN.as_bytes());
        assert!(status.permission().is_empty());
        assert!(status.resource().is_empty());
        assert!(!status.message().is_empty());
    }
}

#[test]
fn gateway_normalization_is_usable_without_a_server() {
    use authz::request::HttpMethod::Get;
    let catalog = widgets_catalog();
    let gateway = Gateway::new(&catalog, GET, Get, "/v1/{name}", None).unwrap();
    let result = gateway.normalize(Get, "/v1/widgets", &[], &[]).unwrap();
    assert_eq!(result.call.body, br#"{"name":"widgets"}"#);
}

fn writer_policy(operations: &[&str]) -> Policy {
    let role = Role::new(
        "writer",
        operations.iter().map(|op| operation_selector(op)).collect(),
    );
    let mut policy = Policy::new();
    policy.roles.push(role);
    policy.assign_subject(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("writer")])),
    );
    policy
}

#[test]
fn update_binds_the_identifier_without_selecting_it_for_mutation() {
    let server = server_with(
        suite_catalog(),
        writer_policy(&[
            "update",
            "create",
            "setDisplayName",
            "setSummary",
            "setOwner",
            "setItemOwner",
            "setItemLabel",
            "setReviewer",
            "setReaderOwner",
        ]),
    );
    let pin = server.pin(&caller(), "r1").unwrap();
    for (mask, upsert) in [
        (Some(&["*"][..]), false),
        (Some(&["name"][..]), false),
        (None, false),
        (Some(&[][..]), true),
    ] {
        let body = update_body(CHILD, &[bytes_field(2, b"title")], mask, upsert);
        let Step::Pending(pending) = pin.authorize(call(SUITE_UPDATE, body).as_call()).unwrap()
        else {
            panic!("Update must check membership");
        };
        assert_eq!(row_demand(&pending).target().as_str(), CHILD);
        let write = &pending.plan().unwrap().writes()[0];
        assert!(
            !write.fields().contains(&(0, 0)),
            "name selected for mask {mask:?}"
        );
        assert_eq!(
            write.fields().contains(&(0, 1)),
            mask != Some(&["name"][..])
        );
        assert!(!write.populated().unwrap().iter().any(|path| path == "name"));
    }
}

#[test]
fn create_ignores_the_resource_name_even_when_populated() {
    let server = server_with(
        suite_catalog(),
        writer_policy(&["create", "setDisplayName"]),
    );
    let pin = server.pin(&caller(), "r1").unwrap();
    let widget = concat(&[bytes_field(1, OTHER.as_bytes()), bytes_field(2, b"title")]);
    let body = concat(&[bytes_field(1, TEAM.as_bytes()), message_field(2, &widget)]);
    let Step::Pending(pending) = pin.authorize(call(SUITE_CREATE, body).as_call()).unwrap() else {
        panic!("Create must check the destination");
    };
    assert!(
        matches!(pending.obligation(), Obligation::Destination {parent, ..} if parent.as_str() == TEAM)
    );
    assert_eq!(pending.plan().unwrap().writes()[0].fields(), &[(0, 1)]);
}

#[test]
fn batch_update_authorizes_each_item_atomically() {
    let second = "companies/A/teams/B/widgets/w2";
    let body = batch_update_body(
        &[
            update_body(CHILD, &[], None, false),
            update_body(second, &[], None, false),
        ],
        None,
        false,
    );
    let allow = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![Selector::operation(TYPE, "update")],
        )),
    );
    let gate = allow
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(SUITE_BATCH_UPDATE, body.clone()).as_call()))
        .expect("batch update with covering grant must proceed");
    match gate {
        Step::Ready(outcome) => {
            assert!(matches!(
                outcome.effects(),
                [Effect::Write(a), Effect::Write(b)]
                    if a == &nm(CHILD) && b == &nm(second)
            ));
        }
        Step::Pending(_) => panic!("batch update completes without row reads"),
    }

    let scoped = server_with(
        suite_catalog(),
        handful(permit(nm(TEAM), vec![Selector::operation(TYPE, "update")])),
    );
    let denied = batch_update_body(
        &[
            update_body(CHILD, &[], None, false),
            update_body(OTHER, &[], None, false),
        ],
        None,
        false,
    );
    assert_eq!(
        scoped
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_BATCH_UPDATE, denied).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied)
    );
}

#[test]
fn batch_update_upsert_requires_create_on_each_parent() {
    // Per-item and hoisted allow_missing both trigger widgets.create on the
    // parent only when the caller sets allow_missing.
    let per_item_upsert = batch_update_body(&[update_body(CHILD, &[], None, true)], None, false);
    let hoisted_upsert = batch_update_body(&[update_body(CHILD, &[], None, false)], None, true);
    let update_only = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![Selector::operation(TYPE, "update")],
        )),
    );
    for body in [per_item_upsert.clone(), hoisted_upsert.clone()] {
        assert_eq!(
            update_only
                .pin(&caller(), "r1")
                .and_then(|pin| pin.authorize(call(SUITE_BATCH_UPDATE, body).as_call()))
                .err()
                .map(|status| status.code()),
            Some(Code::PermissionDenied)
        );
    }
    let both = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![
                Selector::operation(TYPE, "update"),
                Selector::operation(TYPE, "create"),
            ],
        )),
    );
    for body in [per_item_upsert, hoisted_upsert] {
        assert!(
            both.pin(&caller(), "r1")
                .and_then(|pin| pin.authorize(call(SUITE_BATCH_UPDATE, body).as_call()))
                .is_ok()
        );
    }
}

#[test]
fn field_guards_respect_update_masks_and_ones_of() {
    let populated = vec![
        bytes_field(2, b"new display name"),
        bytes_field(3, b"new summary"),
    ];
    let update_only = server_with(suite_catalog(), writer_policy(&["update"]));

    let summary_mask = update_body(CHILD, &populated, Some(&["summary"]), false);
    assert_eq!(
        update_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, summary_mask.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "mask writing summary requires setSummary"
    );
    let summary_guard = server_with(suite_catalog(), writer_policy(&["update", "setSummary"]));
    assert!(
        summary_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, summary_mask).as_call()))
            .is_ok()
    );

    let display_mask = update_body(CHILD, &populated, Some(&["display_name"]), false);
    assert_eq!(
        summary_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, display_mask.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "mask writing display_name requires setDisplayName"
    );
    let display_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "setDisplayName"]),
    );
    assert!(
        display_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, display_mask).as_call()))
            .is_ok()
    );

    // A present empty mask writes nothing, so no guard is needed.
    let empty_mask = update_body(CHILD, &populated, Some(&[]), false);
    assert!(
        update_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, empty_mask).as_call()))
            .is_ok()
    );

    // A wildcard mask rewrites every writable field, including guards.
    let wildcard_mask = update_body(CHILD, &[], Some(&["*"]), false);
    assert_eq!(
        update_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, wildcard_mask).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "a wildcard mask requires every triggered guard"
    );

    // Selecting a oneof arm on Update may clear its guarded sibling.
    let clear_sibling = update_body(CHILD, &[], Some(&["slot"]), false);
    assert_eq!(
        update_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, clear_sibling.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "selecting slot may clear the guarded owner arm"
    );
    let owner_guard = server_with(suite_catalog(), writer_policy(&["update", "setOwner"]));
    assert!(
        owner_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, clear_sibling).as_call()))
            .is_ok()
    );
}

#[test]
fn field_guards_cover_nested_messages_maps_and_upserts() {
    let update_only = server_with(suite_catalog(), writer_policy(&["update"]));

    let metadata = bytes_field(1, b"reviewer");
    let nested = update_body(CHILD, &[message_field(8, &metadata)], None, false);
    assert_eq!(
        update_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, nested.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "nested metadata.review_owner requires setReviewer"
    );
    let reviewer_guard = server_with(suite_catalog(), writer_policy(&["update", "setReviewer"]));
    assert!(
        reviewer_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, nested).as_call()))
            .is_ok()
    );

    let item = bytes_field(1, b"item owner");
    let entry = map_entry("k", &item);
    for mask in [None, Some(&["items"][..])] {
        let body = update_body(CHILD, &[message_field(6, &entry)], mask, false);
        assert_eq!(
            update_only
                .pin(&caller(), "r1")
                .and_then(|pin| pin.authorize(call(SUITE_UPDATE, body.clone()).as_call()))
                .err()
                .map(|status| status.code()),
            Some(Code::PermissionDenied),
            "map item owner requires setItemOwner"
        );
        let owner_guard = server_with(
            suite_catalog(),
            writer_policy(&["update", "setItemOwner", "setItemLabel"]),
        );
        assert!(
            owner_guard
                .pin(&caller(), "r1")
                .and_then(|pin| pin.authorize(call(SUITE_UPDATE, body).as_call()))
                .is_ok()
        );
    }

    let labeled_item = bytes_field(2, b"item label");
    let labeled_entry = map_entry("k", &labeled_item);
    let labeled = update_body(CHILD, &[message_field(6, &labeled_entry)], None, false);
    let owner_only = server_with(suite_catalog(), writer_policy(&["update", "setItemOwner"]));
    assert_eq!(
        owner_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, labeled.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "map item label requires setItemLabel"
    );
    let label_guard = server_with(suite_catalog(), writer_policy(&["update", "setItemLabel"]));
    assert_eq!(
        label_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, labeled.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "replacing the map also requires setItemOwner"
    );
    let both_item_guards = server_with(
        suite_catalog(),
        writer_policy(&["update", "setItemLabel", "setItemOwner"]),
    );
    assert!(
        both_item_guards
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, labeled).as_call()))
            .is_ok()
    );

    let masked_item = update_body(
        CHILD,
        &[message_field(6, &labeled_entry)],
        Some(&["items"]),
        false,
    );
    assert_eq!(
        label_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, masked_item).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "masked populated collection replacement still triggers element guards"
    );

    let access_policy = message_field(1, &bytes_field(1, b"reader owner"));
    let reader_owner = update_body(CHILD, &[message_field(9, &access_policy)], None, false);
    assert_eq!(
        update_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, reader_owner.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "oneof reader.owner requires setReaderOwner"
    );
    let reader_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "setReaderOwner"]),
    );
    assert!(
        reader_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, reader_owner).as_call()))
            .is_ok()
    );

    // An upsert writes populated fields even under an explicit mask.
    let upsert = update_body(
        CHILD,
        &[bytes_field(2, b"display")],
        Some(&["summary"]),
        true,
    );
    let no_display_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "create", "setSummary"]),
    );
    assert_eq!(
        no_display_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, upsert.clone()).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "upsert union writes display_name and requires setDisplayName"
    );
    let full_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "create", "setSummary", "setDisplayName"]),
    );
    assert!(
        full_guard
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_UPDATE, upsert).as_call()))
            .is_ok()
    );
}

#[test]
fn create_with_a_guarded_field_allows_when_the_guard_is_granted() {
    let request = concat(&[
        bytes_field(1, TEAM.as_bytes()),
        message_field(
            2,
            &concat(&[bytes_field(1, CHILD.as_bytes()), bytes_field(5, b"owner")]),
        ),
    ]);
    let policy = handful(permit(
        Name::root(),
        vec![
            Selector::operation(TYPE, "create"),
            Selector::operation(TYPE, "setOwner"),
        ],
    ));
    let server = server_with(suite_catalog(), policy);
    assert!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(SUITE_CREATE, request).as_call()))
            .is_ok()
    );
}

#[test]
fn aliases_resolve_before_enforcement_and_echo_the_supplied_spelling() {
    let alias = "aliases/w1";
    let alias_resolution = authz::server::Alias::Resolved {
        supplied: nm(alias),
        target: nm(CHILD),
        visibility: authz::server::Visibility::Readable,
    };
    let allowed = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    let gate = allowed
        .pin(&caller(), "r1")
        .and_then(|pin| {
            pin.authorize_with_aliases(
                call(SUITE_GET, bytes_field(1, alias.as_bytes())).as_call(),
                std::slice::from_ref(&alias_resolution),
            )
        })
        .expect("resolved alias should authorize at its canonical target");
    match gate {
        Step::Pending(read) => assert_eq!(
            row_demand(&read).target().as_str().as_bytes(),
            CHILD.as_bytes()
        ),
        Step::Ready(_) => panic!("Get requires a read demand"),
    }
    assert!(
        allowed
            .pin(&caller(), "r1")
            .and_then(
                |pin| pin.authorize(call(SUITE_GET, bytes_field(1, alias.as_bytes())).as_call())
            )
            .is_err()
    );

    let denied = server_with(suite_catalog(), viewer_policy(nm("companies/Z")));
    let status = denied
        .pin(&caller(), "r1")
        .and_then(|pin| {
            pin.authorize_with_aliases(
                call(SUITE_GET, bytes_field(1, alias.as_bytes())).as_call(),
                std::slice::from_ref(&alias_resolution),
            )
        })
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(status.resource().as_bytes(), alias.as_bytes());

    // Upsert parent derivation and field-guard parent checks use the resolved
    // canonical name, while a malformed canonical alias fails closed.
    let both = handful(permit(
        Name::root(),
        vec![
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "create"),
            Selector::operation(TYPE, "setDisplayName"),
        ],
    ));
    let upsert_server = server_with(suite_catalog(), both);
    let body = update_body(alias, &[bytes_field(2, b"display")], None, true);
    assert!(
        upsert_server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize_with_aliases(
                call(SUITE_UPDATE, body).as_call(),
                std::slice::from_ref(&alias_resolution)
            ))
            .is_ok()
    );
    let malformed = authz::server::Alias::Resolved {
        supplied: nm("aliases/bad"),
        target: nm("companies/A/teams"),
        visibility: authz::server::Visibility::OwnResource,
    };
    assert_eq!(
        upsert_server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize_with_aliases(
                call(SUITE_GET, bytes_field(1, b"aliases/bad")).as_call(),
                &[malformed]
            ))
            .err()
            .map(|status| status.code()),
        Some(Code::ServerFault)
    );
}

/// A parent requirement drops a pattern's trailing collection and ID, or only
/// the trailing literal of an AIP-156 singleton (§4.2).
#[test]
fn the_parent_of_a_singleton_is_the_resource_above_its_literal() {
    let widget = message_def(
        "Widget",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options(TYPE, "companies/{company}/teams/{team}/settings", "widgets"),
        )],
    );
    let descriptor = build_service_with_widget(
        widget,
        "InspectWidget",
        requirements(&[requirement(1, "inspect", Some("parent"), Some(TYPE), &[])]),
        &[parent_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
        rec(3, &service_options(DOMAIN, true)),
    );
    let catalog =
        Catalog::interpret(&descriptor, "etag.v1.WidgetService").expect("singleton descriptor");
    let patterns = catalog
        .key("widgets.inspect")
        .expect("declared key")
        .patterns();
    assert_eq!(patterns.len(), 1);
    assert!(patterns[0].matches(&nm(TEAM)));
    assert!(!patterns[0].matches(&nm("companies/A/teams/B/settings")));

    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        Grant::permit(
            nm(TEAM),
            Selection::Selectors(vec![Selector::operation(TYPE, "inspect")]),
        ),
    );
    let server = server_with(catalog, policy);
    let allowed = |parent: &str| {
        let request = call(
            "etag.v1.WidgetService/InspectWidget",
            bytes_field(1, parent.as_bytes()),
        );
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(request.as_call()))
            .is_ok()
    };
    assert!(allowed(TEAM), "the granted team");
    assert!(!allowed("companies/A/teams/C"), "another team");
}

#[test]
fn custom_per_item_requirements_bind_and_condition_each_item() {
    let item = message_def(
        "Item",
        &[
            field_def("name", 1, 9, &[rec(8, &resource_reference(TYPE))]),
            field_def("flag", 2, 8, &[]),
        ],
        &[],
    );
    let input_fields = vec![
        parent_request_field(),
        repeated_field_def("requests", 2, 11, &[str_field(6, ".etag.v1.Item")]),
    ];
    let authz = requirements(&[
        requirement(1, "inspect", Some("parent"), Some(TYPE), &[]),
        requirement(
            1,
            "get",
            Some("requests[].name"),
            Some(TYPE),
            &[str_field(6, "requests[].flag")],
        ),
    ]);
    let descriptor = build_service(
        "GetWidget",
        authz,
        &input_fields,
        "Widget",
        std::slice::from_ref(&item),
        &[],
        vec![],
        &[],
    );
    {
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService")
            .expect("custom per-item descriptor");
        let method = catalog
            .method("etag.v1.WidgetService/GetWidget")
            .expect("custom method");
        assert!(method.requirements()[1].binding().is_per_item());
    }

    let item_bytes = |name: &str, flag: bool| {
        let mut parts = vec![bytes_field(1, name.as_bytes())];
        if flag {
            parts.push(int_field(2, 1));
        }
        concat(&parts)
    };
    let body = |first_flag: bool, second_flag: bool| {
        concat(&[
            bytes_field(1, TEAM.as_bytes()),
            message_field(2, &item_bytes(CHILD, first_flag)),
            message_field(2, &item_bytes(OTHER, second_flag)),
        ])
    };
    let inspect_only = {
        let mut policy = Policy::new();
        policy.assign_subject(
            "alice",
            Grant::permit(
                Name::root(),
                Selection::Selectors(vec![Selector::operation(TYPE, "inspect")]),
            ),
        );
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService")
            .expect("custom per-item descriptor");
        server_with(catalog, policy)
    };
    let with_child_get = {
        let mut policy = Policy::new();
        policy.assign_subject(
            "alice",
            Grant::permit(
                Name::root(),
                Selection::Selectors(vec![Selector::operation(TYPE, "inspect")]),
            ),
        );
        policy.assign_subject(
            "alice",
            Grant::permit(
                nm(CHILD),
                Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
            ),
        );
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService")
            .expect("custom per-item descriptor");
        server_with(catalog, policy)
    };
    let rpc = "etag.v1.WidgetService/GetWidget";

    assert_eq!(
        inspect_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body(true, false)).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied)
    );
    assert!(
        inspect_only
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body(false, false)).as_call()))
            .is_ok(),
        "inactive per-item condition suppresses the conditional target"
    );
    assert_eq!(
        with_child_get
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body(true, true)).as_call()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied),
        "each active item binds its own target"
    );
    assert!(
        with_child_get
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body(true, false)).as_call()))
            .is_ok(),
        "active CHILD item is covered while OTHER remains inactive"
    );
}

#[test]
fn a_wildcard_search_does_not_drop_another_unresolved_requirement() {
    // §4.3: inspect is a separate check on an explicitly named resource.
    // Passing the parent filter cannot settle that row's owner predicate.
    let rpc = "etag.v1.WidgetService/SearchWidgets";
    let wildcard = str_field(8, "team");
    let response = message_def(
        "SearchWidgetsResponse",
        &[repeated_field_def(
            "widgets",
            1,
            11,
            &[str_field(6, ".etag.v1.Widget")],
        )],
        &[],
    );
    let descriptor = build_service(
        "SearchWidgets",
        concat(&[
            requirements(&[
                requirement(1, "search", Some("parent"), None, &[wildcard]),
                requirement(1, "inspect", Some("other"), None, &[]),
            ]),
            item_filter("inspect"),
        ]),
        &[
            field_def("parent", 1, 9, &[rec(8, &child_reference(TYPE))]),
            field_def("other", 2, 9, &[rec(8, &resource_reference(TYPE))]),
        ],
        "SearchWidgetsResponse",
        &[response],
        &[],
        vec![],
        &[],
    );
    let start = |owner_only: bool, parent: &str| {
        let mut policy = Policy::new();
        policy.assign_subject(
            "alice",
            permit(nm("companies/A"), vec![operation_selector("search")]),
        );
        let mut inspect = permit(nm(TEAM), vec![operation_selector("inspect")]);
        if owner_only {
            inspect = inspect.when("owner").unwrap();
        }
        policy.assign_subject("alice", inspect);
        let mut handlers = Handlers::none();
        handlers.item_filters.push(text(rpc));
        handlers.predicates.push(text("owner"));
        let projection = authz::context::Projection::Indexed {
            maximum: authz::context::Profile::ScopedClaims,
            descendant_budget: None,
        };
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService").unwrap();
        let server = authz::store::Store::new(catalog, policy, projection)
            .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
            .unwrap();
        let body = concat(&[
            bytes_field(1, parent.as_bytes()),
            bytes_field(2, CHILD.as_bytes()),
        ]);
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body).as_call()))
            .unwrap()
    };
    use authz::server::Evidence;
    for parent in ["companies/A/teams/-", TEAM] {
        for owner in [None, Some(false), Some(true)] {
            let mut step = start(true, parent);
            if parent != TEAM {
                let Step::Pending(p) = step else {
                    panic!("parent filter skipped")
                };
                assert!(matches!(p.obligation(), Obligation::FilterParents { .. }));
                step = p
                    .resume(Evidence::Parents {
                        revision: "r1".into(),
                        rows: vec![observation(&nm(TEAM), "r1", member())],
                    })
                    .unwrap();
            }
            let Step::Pending(p) = step else {
                panic!("inspect skipped")
            };
            assert_eq!(row_demand(&p).target(), &nm(CHILD));
            let mut facts = authz::policy::Facts::unknown();
            if let Some(value) = owner {
                facts.predicate_result("owner", value);
            }
            let result = p.resume(Evidence::Row(observation(
                &nm(CHILD),
                "r1",
                Presence::Member(facts),
            )));
            if owner == Some(true) {
                let Step::Pending(filter) = result.unwrap() else {
                    panic!("item filter skipped")
                };
                assert!(matches!(
                    filter.obligation(),
                    Obligation::FilterItems { .. }
                ));
            } else {
                let status = result.err().unwrap();
                assert_eq!(status.code(), Code::PermissionDenied);
                assert_eq!(status.permission(), "widgets.inspect");
            }
        }
    }
    let filter = || match start(false, TEAM) {
        Step::Pending(filter) => filter,
        Step::Ready(_) => panic!("concrete Search still filters items"),
    };
    // The items are widgets, though every method checks this key on a team.
    let items = |names: &[&str]| Evidence::Items {
        revision: "r1".into(),
        rows: names
            .iter()
            .map(|name| observation(&nm(name), "r1", member()))
            .collect(),
    };
    assert!(filter().demand_for(&nm(CHILD)).is_some());
    let elsewhere = "companies/A/teams/B2/widgets/w9";
    let ready = filter().resume(items(&[CHILD, elsewhere])).unwrap();
    assert_eq!(ready.require_ready().unwrap().selected(), [nm(CHILD)]);
    assert!(filter().demand_for(&nm(TEAM)).is_none());
    let status = filter().resume(items(&[TEAM])).err().unwrap();
    assert_eq!(status.code(), Code::ServerFault);
}

#[test]
fn an_allowed_custom_method_reports_an_absent_row_as_not_found() {
    // §4.3: when the grants already allow the name, its absence is NOT_FOUND.
    let body = concat(&[
        message_field(2, &bytes_field(1, CHILD.as_bytes())),
        bytes_field(3, CHILD.as_bytes()),
    ]);
    let server = server_with(suite_catalog(), viewer_policy(Name::root()));
    let gate = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(SUITE_INSPECT, body).as_call()))
        .unwrap();
    let Step::Pending(read) = gate else {
        panic!("the row decides existence");
    };
    let absent = observation(&nm(CHILD), "r1", Presence::Absent);
    assert_eq!(
        read.resume(authz::server::Evidence::Row(absent))
            .err()
            .unwrap()
            .code(),
        Code::NotFound
    );
}

#[test]
fn policy_evidence_enforces_revision_for_handler_and_deployment_policies() {
    use authz::server::Evidence;
    let service = desc::service_def(
        "WidgetService",
        &[desc::rec(3, &desc::service_options(DOMAIN, false))],
        &[
            desc::rpc_def(
                "GetWidget",
                ".etag.v1.GetWidgetRequest",
                ".etag.v1.Widget",
                &[desc::rec(
                    4,
                    &desc::method_options(desc::msg(&[desc::handler_policy("inspect_policy")])),
                )],
                &[],
            ),
            desc::rpc_def(
                "TouchWidget",
                ".etag.v1.GetWidgetRequest",
                ".etag.v1.Widget",
                &[],
                &[],
            ),
        ],
    );
    let mut files = desc::base_files();
    files.push(desc::proto3_file(
        "api.proto",
        "etag.v1",
        &["authz/v1/annotations.proto", "google/api/resource.proto"],
        &[
            desc::rec(4, &desc::widget_message()),
            desc::rec(
                4,
                &desc::message_def("GetWidgetRequest", &[desc::name_request_field()], &[]),
            ),
            desc::rec(6, &service),
        ],
    ));
    let catalog = Catalog::interpret(&desc::file_set(&files), "etag.v1.WidgetService").unwrap();
    let mut handlers = Handlers::none();
    handlers.policies.push(text("inspect_policy"));
    handlers
        .deployment
        .push(text("etag.v1.WidgetService/TouchWidget"));
    let server =
        authz::store::Store::new(catalog, Policy::new(), authz::context::Projection::Direct)
            .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
            .unwrap();

    for (rpc, expected_name) in [
        ("etag.v1.WidgetService/GetWidget", "inspect_policy"),
        (
            "etag.v1.WidgetService/TouchWidget",
            "etag.v1.WidgetService/TouchWidget",
        ),
    ] {
        let req = call(rpc, suite_get_call_bytes(CHILD));
        let start_pinned = || match server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(req.as_call()))
            .unwrap()
        {
            Step::Pending(p) => p,
            Step::Ready(_) => panic!("policy must remain pending"),
        };
        assert_eq!(
            start_pinned()
                .resume(Evidence::Policy {
                    name: expected_name.into(),
                    revision: "r0".into(),
                    outcome: PolicyOutcome::Allowed,
                })
                .err()
                .unwrap()
                .code(),
            Code::ServerFault
        );
        assert_eq!(
            start_pinned()
                .resume(Evidence::Policy {
                    name: expected_name.into(),
                    revision: String::new(),
                    outcome: PolicyOutcome::Allowed,
                })
                .err()
                .unwrap()
                .code(),
            Code::ServerFault
        );
        assert_eq!(
            start_pinned()
                .resume(Evidence::Policy {
                    name: expected_name.into(),
                    revision: "r1".into(),
                    outcome: PolicyOutcome::Denied {
                        permission: None,
                        resource: None,
                    },
                })
                .err()
                .unwrap()
                .code(),
            Code::PermissionDenied
        );
        let ready = start_pinned()
            .resume(Evidence::Policy {
                name: expected_name.into(),
                revision: "r1".into(),
                outcome: PolicyOutcome::Allowed,
            })
            .unwrap()
            .require_ready()
            .unwrap();
        assert!(matches!(ready.effects(), [Effect::NoChange]));

        // Read-free authorization uses an empty revision and rejects non-empty evidence.
        let start_unpinned = || match server.authorize(&caller(), req.as_call()).unwrap() {
            Step::Pending(p) => p,
            Step::Ready(_) => panic!("policy must remain pending"),
        };
        assert_eq!(
            start_unpinned()
                .resume(Evidence::Policy {
                    name: expected_name.into(),
                    revision: "r0".into(),
                    outcome: PolicyOutcome::Allowed,
                })
                .err()
                .unwrap()
                .code(),
            Code::ServerFault
        );
        let ready = start_unpinned()
            .resume(Evidence::Policy {
                name: expected_name.into(),
                revision: String::new(),
                outcome: PolicyOutcome::Allowed,
            })
            .unwrap()
            .require_ready()
            .unwrap();
        assert!(matches!(ready.effects(), [Effect::NoChange]));
    }
}
