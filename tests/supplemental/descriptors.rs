use authz::descriptor::{
    AccessClass, Catalog, Disposition, MethodEffect, PartialSuccess, RegistrationError, Standard,
    Target,
};

use crate::support::desc::*;
use crate::support::*;

fn interpret(bytes: &[u8]) -> Result<Catalog, RegistrationError> {
    Catalog::interpret(bytes, "etag.v1.WidgetService")
}

#[test]
fn an_unknown_authorization_field_is_not_an_inert_descriptor_option() {
    use authz::client::{Client, Features, Offer, Retention, Verdict};
    use authz::descriptor::AuthzExtensions;
    use authz::policy::Ceiling;
    let declaration = msg(&[standard(&[]), num(6, 1)]);
    let bytes = api_with_method_custom(declaration, vec![], &[]);
    assert_eq!(
        interpret(&bytes).err(),
        Some(RegistrationError::InvalidExtension)
    );
    let client = Client::from_descriptors(
        &bytes,
        "etag.v1.WidgetService",
        AuthzExtensions::REFERENCE,
        Features::Core,
        "one",
        Retention::Single,
    )
    .unwrap();
    let rpc = "etag.v1.WidgetService/GetWidget";
    assert_eq!(
        client.catalog().method(rpc).unwrap().effect(),
        MethodEffect::Unknown
    );
    let request = call(rpc, bytes_field(1, CHILD.as_bytes()));
    assert!(matches!(
        client
            .at(ts(1, 0))
            .offer(request.as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Defer))
    ));
}

#[test]
fn explicit_opening_request_may_be_shared_but_an_operation_still_needs_its_service() {
    let build = |output: &str, streaming: bool| {
        let mut files = base_files();
        files.push(proto3_file(
            "operations.proto",
            "google.longrunning",
            &[],
            &[rec(4, &message_def("Operation", &[], &[]))],
        ));
        let authz = requirements(&[requirement(1, "get", Some("name"), None, &[])]);
        let rpc = rpc_def(
            "WatchWidget",
            ".etag.v1.GetWidgetRequest",
            output,
            &[rec(4, &method_options(authz))],
            &[num(6, u64::from(streaming))],
        );
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &[
                "authz/v1/annotations.proto",
                "google/api/resource.proto",
                "operations.proto",
            ],
            &[
                rec(4, &widget_message()),
                rec(
                    4,
                    &message_def("GetWidgetRequest", &[name_request_field()], &[]),
                ),
                rec(
                    6,
                    &service_def(
                        "WidgetService",
                        &[rec(3, &service_options(DOMAIN, true))],
                        &[rpc],
                    ),
                ),
            ],
        ));
        file_set(&files)
    };
    let catalog = interpret(&build(".etag.v1.Widget", true)).unwrap();
    let service = server_with(catalog, viewer_policy(authz::Name::root()));
    let request = call(
        "etag.v1.WidgetService/WatchWidget",
        bytes_field(1, CHILD.as_bytes()),
    );
    let ready = service
        .authorize(&caller(), request.as_call())
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(
        ready.effects(),
        [authz::server::Effect::OpenStream]
    ));
    assert!(interpret(&build(".etag.v1.Widget", false)).is_ok());
    assert_eq!(
        interpret(&build(".google.longrunning.Operation", false)).err(),
        Some(RegistrationError::InvalidReference)
    );
}

#[test]
fn private_extensions_check_the_whole_schema_not_just_the_numbers() {
    use authz::descriptor::AuthzExtensions;
    const PKG: &str = "example.annotations.v1";
    const EXTENSIONS: AuthzExtensions = AuthzExtensions {
        method: 50000,
        service: 99999,
        field: None,
    };
    let application = |imports: &[&str]| {
        proto3_file(
            "api.proto",
            "etag.v1",
            imports,
            &[
                rec(4, &widget_message()),
                rec(
                    4,
                    &message_def("GetWidgetRequest", &[name_request_field()], &[]),
                ),
                rec(
                    6,
                    &service_def(
                        "WidgetService",
                        &[rec(
                            3,
                            &rec(99999, &msg(&[str_field(1, DOMAIN), num(2, 1)])),
                        )],
                        &[rpc_def(
                            "GetWidget",
                            ".etag.v1.GetWidgetRequest",
                            ".etag.v1.Widget",
                            &[rec(4, &rec(50000, &standard(&[])))],
                            &[],
                        )],
                    ),
                ),
                rec(
                    6,
                    &service_def(
                        "LegacyService",
                        &[],
                        &[rpc_def(
                            "Other",
                            ".etag.v1.GetWidgetRequest",
                            ".etag.v1.Widget",
                            &[],
                            &[],
                        )],
                    ),
                ),
            ],
        )
    };
    let bundle = |options, imports: &[&str]| {
        file_set(&[
            application(imports),
            options,
            resource_proto(),
            metadata_file(),
        ])
    };
    let declarations = annotation_declarations(PKG, 50000, 99999, None);
    let imports = ["authz/v1/annotations.proto", "google/api/resource.proto"];
    let bytes = bundle(declarations.clone(), &imports);
    let service = "etag.v1.WidgetService";
    let read = |bytes: &[u8]| Catalog::interpret_with(bytes, service, EXTENSIONS);
    let catalog = read(&bytes).unwrap();
    assert_eq!(catalog.service_symbol(), service);
    assert_eq!(catalog.api_service(), Some(DOMAIN));
    assert_eq!(catalog.methods().len(), 1);
    assert_eq!(catalog.keys()[0].permission().key(), "widgets.get");
    assert!(interpret(&bytes).is_err());
    assert!(read(&bundle(declarations.clone(), &imports[1..])).is_err());
    for (from, to) in [
        ("READ", "LEAD"),
        ("target_field", "target_fielx"),
        ("MethodOptions", "MethodOptionx"),
        ("form", "xxxx"),
    ] {
        let mut invalid = declarations.clone();
        let offset = invalid
            .windows(from.len())
            .position(|w| w == from.as_bytes())
            .unwrap();
        invalid[offset..offset + from.len()].copy_from_slice(to.as_bytes());
        assert!(read(&bundle(invalid, &imports)).is_err(), "{from}");
    }
    assert!(
        read(&bundle(
            annotation_declarations(PKG, 50001, 99999, None),
            &imports
        ))
        .is_err()
    );
}

#[test]
fn core_advice_cannot_disable_server_guards() {
    use authz::client::{Client, Features, Retention};
    use authz::descriptor::AuthzExtensions;
    let bytes = include_bytes!("../fixtures/suite.pb");
    let symbol = "suite.v1.WidgetService";
    let core = Client::from_descriptors(
        bytes,
        symbol,
        AuthzExtensions::REFERENCE,
        Features::Core,
        "one",
        Retention::Single,
    )
    .unwrap();
    assert!(core.catalog().key("widgets.setOwner").is_none());
    let no_guards = AuthzExtensions {
        field: None,
        ..AuthzExtensions::REFERENCE
    };
    assert!(Catalog::interpret_with(bytes, symbol, no_guards).is_err());
    let guarded = suite_catalog();
    let writable = guarded.method(SUITE_UPDATE).unwrap().writable_fields();
    let owner = writable[0].iter().find(|f| f.name() == "owner").unwrap();
    assert_eq!(owner.guard().unwrap().key(), "widgets.setOwner");
}

fn method_authz_custom(reqs: Vec<Vec<u8>>, extra: Vec<Vec<u8>>) -> Vec<u8> {
    let mut parts = vec![requirements(&reqs)];
    parts.extend(extra);
    msg(&parts)
}

fn service_root_requirement(class: u64, operation: &str, resource_type: &str) -> Vec<u8> {
    requirement(
        class,
        operation,
        None,
        Some(resource_type),
        &[rec(4, &msg(&[]))],
    )
}

#[test]
fn real_fixtures_have_the_expected_interpretations() {
    let get = get_catalog();
    assert_eq!(get.api_service().unwrap().as_bytes(), b"widgets.example");
    assert_eq!(get.methods().len(), 1);
    assert_eq!(get.keys().len(), 1);
    let method = get.method(GET).unwrap();
    assert_eq!(method.effect(), MethodEffect::ReadOnly);
    assert!(matches!(method.disposition(), Disposition::Requirements));
    assert_eq!(method.address().unwrap().operation(), Standard::Get);
    assert_eq!(
        method.requirements()[0].permission().key().as_bytes(),
        b"widgets.get"
    );
    assert_eq!(
        method.requirements()[0].permission().class(),
        AccessClass::Read
    );
    assert_eq!(
        method.requirements()[0]
            .permission()
            .resource_type()
            .as_bytes(),
        b"widgets.example/Widget"
    );
    assert!(
        matches!(method.requirements()[0].binding().target(), Target::Resource(p) if p.as_bytes() == b"name")
    );
    assert!(get.is_resource(&nm(TEAM)));
    assert!(get.is_resource(&nm(CHILD)));
    assert!(!get.is_resource(&nm("companies/A/teams")));

    let widgets = widgets_catalog();
    assert_eq!(widgets.methods().len(), 2);
    assert_eq!(widgets.keys().len(), 2);
    let list = widgets.method(LIST).unwrap();
    assert_eq!(list.effect(), MethodEffect::ReadOnly);
    assert_eq!(
        list.requirements()[0].permission().key().as_bytes(),
        b"widgets.list"
    );
    assert!(
        matches!(list.requirements()[0].binding().target(), Target::Parent(p) if p.as_bytes() == b"parent")
    );
    assert_eq!(
        list.requirements()[0].binding().wildcard_variables()[0].as_bytes(),
        b"team"
    );
    let list_key = widgets.key("widgets.list").unwrap();
    assert!(list_key.patterns()[0].matches(&nm(TEAM)));
    assert!(!list_key.patterns()[0].matches(&nm(CHILD)));

    let edition = edition_catalog();
    assert_eq!(edition.methods().len(), 1);
    assert_eq!(edition.keys().len(), 1);
    assert_eq!(
        edition.keys()[0].permission().key().as_bytes(),
        b"widgets.get"
    );
    assert!(edition.is_resource(&nm("widgets/w1")));
    assert!(!edition.is_resource(&nm("companies/A/teams/B")));

    let suite = suite_catalog();
    assert_eq!(suite.api_service().unwrap().as_bytes(), b"widgets.example");
    let expected = [
        (SUITE_GET, MethodEffect::ReadOnly, Some(Standard::Get)),
        (SUITE_LIST, MethodEffect::ReadOnly, Some(Standard::List)),
        (SUITE_CREATE, MethodEffect::Mutating, Some(Standard::Create)),
        (SUITE_UPDATE, MethodEffect::Mutating, Some(Standard::Update)),
        (SUITE_SEARCH, MethodEffect::ReadOnly, None),
    ];
    for (rpc, effect, address) in expected {
        let method = suite.method(rpc).unwrap();
        assert_eq!(method.effect(), effect, "{rpc}");
        assert_eq!(method.address().map(|a| a.operation()), address, "{rpc}");
    }
    let inspect = suite.method(SUITE_INSPECT).unwrap();
    assert_eq!(inspect.requirements().len(), 2);
    assert_eq!(
        inspect.requirements()[0].permission().key().as_bytes(),
        b"widgets.inspect"
    );
    assert_eq!(
        inspect.requirements()[1].permission().key().as_bytes(),
        b"widgets.compare"
    );
    assert!(suite.method(SUITE_BATCH_GET).unwrap().batch().is_some());
    assert!(suite.method(SUITE_BATCH_UPDATE).unwrap().batch().is_some());
    for key in [
        "widgets.get",
        "widgets.list",
        "widgets.create",
        "widgets.update",
        "widgets.inspect",
        "widgets.compare",
        "widgets.search",
    ] {
        assert!(suite.key(key).is_some(), "{key}");
    }
}

#[test]
fn field_guards_are_interpreted_into_keys() {
    // §4.5: a standard Create/Update writing a guarded field also requires the
    // guard operation on the target. Those guard keys must be part of the
    // interpreted catalog and its ETag.
    let suite = suite_catalog();
    for (key, class) in [
        ("widgets.setDisplayName", AccessClass::Update),
        ("widgets.setSummary", AccessClass::Update),
        ("widgets.setOwner", AccessClass::Admin),
        ("widgets.setItemOwner", AccessClass::Admin),
        ("widgets.setItemLabel", AccessClass::Update),
        ("widgets.setReviewer", AccessClass::Update),
        ("widgets.setReaderOwner", AccessClass::Admin),
    ] {
        let found = suite
            .key(key)
            .unwrap_or_else(|| panic!("missing guard key {key}"));
        assert_eq!(found.permission().class(), class, "{key}");
        assert_eq!(
            found.permission().operation().as_bytes(),
            key.split('.').nth(1).unwrap().as_bytes()
        );
        assert_eq!(
            found.permission().resource_type().as_bytes(),
            TYPE.as_bytes()
        );
    }
}

fn descriptor_with_widget_fields(widget_fields: Vec<Vec<u8>>) -> Vec<u8> {
    let widget = message_def(
        "Widget",
        &widget_fields,
        &[rec(
            7,
            &resource_options(
                TYPE,
                "companies/{company}/teams/{team}/widgets/{widget}",
                "widgets",
            ),
        )],
    );
    let request = message_def("GetWidgetRequest", &[name_request_field()], &[]);
    let service = service_def(
        "WidgetService",
        &[rec(3, &service_options(DOMAIN, true))],
        &[rpc_def(
            "GetWidget",
            ".etag.v1.GetWidgetRequest",
            ".etag.v1.Widget",
            &[rec(4, &method_options(standard(&[])))],
            &[],
        )],
    );
    let mut files = base_files();
    files.push(proto3_file(
        "api.proto",
        "etag.v1",
        &["authz/v1/annotations.proto", "google/api/resource.proto"],
        &[rec(4, &widget), rec(4, &request), rec(6, &service)],
    ));
    file_set(&files)
}

#[test]
fn field_guards_reject_output_only_and_identifier_fields() {
    let field_behavior = rec(1052, &num(0, 3)); // google.api.field_behavior OUTPUT_ONLY
    for (label, fields) in [
        (
            "output-only",
            vec![
                field_def("name", 1, 9, &[]),
                field_def(
                    "owner",
                    2,
                    9,
                    &[rec(
                        8,
                        &msg(&[field_behavior.clone(), field_authz(2, "setOwner")]),
                    )],
                ),
            ],
        ),
        (
            "identifier",
            vec![field_def(
                "name",
                1,
                9,
                &[rec(
                    8,
                    &msg(&[rec(1052, &num(0, 8)), field_authz(1, "setName")]),
                )],
            )],
        ),
    ] {
        let result = interpret(&descriptor_with_widget_fields(fields));
        assert!(result.is_err(), "{label} guard accepted");
    }
}

#[test]
fn descriptor_etag_is_quoted_and_changes_for_every_semantic_edit() {
    let base = interpret(&build_service(
        "GetWidget",
        standard(&[]),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    ))
    .unwrap();
    let quoted = authz::server::descriptor_etag(&base);
    assert_eq!(
        quoted.as_bytes().first(),
        Some(&b'"'),
        "etag not RFC 7232 quoted"
    );
    assert_eq!(quoted.as_bytes().last(), Some(&b'"'));

    // Two catalogs whose only difference is the handler policy name must have
    // different descriptor ETags (§4.2 rule 12).
    let first = interpret(&build_service(
        "GetWidget",
        handler_policy("policy_a"),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    ))
    .unwrap();
    let second = interpret(&build_service(
        "GetWidget",
        handler_policy("policy_b"),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    ))
    .unwrap();
    assert_ne!(
        authz::server::descriptor_etag(&first).as_bytes(),
        authz::server::descriptor_etag(&second).as_bytes()
    );

    // A condition edit changes the requirement semantics as well.
    let first_condition = interpret(&build_service(
        "GetWidget",
        method_authz_custom(
            vec![
                requirement(1, "get", Some("name"), Some(TYPE), &[str_field(6, "flag")]),
                requirement(1, "get", Some("name"), Some(TYPE), &[]),
            ],
            vec![],
        ),
        &[name_request_field(), field_def("flag", 2, 8, &[])],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    ))
    .unwrap();
    let second_condition = interpret(&build_service(
        "GetWidget",
        method_authz_custom(
            vec![
                requirement(1, "get", Some("name"), Some(TYPE), &[str_field(6, "other")]),
                requirement(1, "get", Some("name"), Some(TYPE), &[]),
            ],
            vec![],
        ),
        &[
            name_request_field(),
            field_def("flag", 2, 8, &[]),
            field_def("other", 3, 8, &[]),
        ],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    ))
    .unwrap();
    assert_ne!(
        authz::server::descriptor_etag(&first_condition).as_bytes(),
        authz::server::descriptor_etag(&second_condition).as_bytes()
    );
}

#[test]
fn item_filter_must_name_a_declared_read_operation() {
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![requirement(1, "search", Some("parent"), Some(TYPE), &[])],
            vec![item_filter("create")],
        ),
        &[parent_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    let result = interpret(&descriptor);
    assert!(
        result.is_err(),
        "an item_filter naming no declared READ operation was accepted"
    );
}

#[test]
fn no_side_effects_is_rejected_on_standard_mutating_methods() {
    let descriptor = build_service(
        "CreateWidget",
        standard(&[]),
        &[
            parent_request_field(),
            field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
        ],
        "Widget",
        &[],
        &[num(34, 1)],
        vec![],
        &[],
    );
    assert!(
        interpret(&descriptor).is_err(),
        "NO_SIDE_EFFECTS on a standard Create was accepted"
    );
}

#[test]
fn nested_bool_condition_paths_are_accepted() {
    let options = message_def("Options", &[field_def("flag", 1, 8, &[])], &[]);
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![
                requirement(
                    1,
                    "get",
                    Some("name"),
                    Some(TYPE),
                    &[str_field(6, "options.flag")],
                ),
                requirement(1, "get", Some("name"), Some(TYPE), &[]),
            ],
            vec![],
        ),
        &[
            name_request_field(),
            field_def("options", 2, 11, &[str_field(6, ".etag.v1.Options")]),
        ],
        "Widget",
        &[options],
        &[],
        vec![],
        &[],
    );
    let catalog = interpret(&descriptor).expect("nested bool condition should be accepted");
    let method = catalog.method("etag.v1.WidgetService/GetWidget").unwrap();
    assert_eq!(
        method.requirements()[0].condition().unwrap().as_bytes(),
        b"options.flag"
    );
}

#[test]
fn parent_target_on_child_type_is_rejected() {
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![requirement(
                1,
                "get",
                Some("parent"),
                Some(TYPE),
                &[num(9, 1)],
            )],
            vec![],
        ),
        &[parent_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    assert!(
        interpret(&descriptor).is_err(),
        "parent_target on a child_type field was accepted"
    );
}

#[test]
fn target_path_ending_at_a_message_is_rejected() {
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![requirement(1, "get", Some("widget"), Some(TYPE), &[])],
            vec![],
        ),
        &[field_def(
            "widget",
            1,
            11,
            &[
                str_field(6, ".etag.v1.Widget"),
                rec(8, &resource_reference(TYPE)),
            ],
        )],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    assert!(
        interpret(&descriptor).is_err(),
        "target path ending at a singular message was accepted"
    );
}

#[test]
fn imported_methods_are_read_from_the_service_payload_and_resolved() {
    let input = message_def("Input", &[], &[]);
    let output = message_def("Output", &[], &[]);
    let operations = service_def(
        "Operations",
        &[],
        &[rpc_def(
            "GetOperation",
            ".ops.v1.Input",
            ".ops.v1.Output",
            &[],
            &[],
        )],
    );
    let imported_file = proto3_file(
        "ops.proto",
        "ops.v1",
        &[],
        &[rec(4, &input), rec(4, &output), rec(6, &operations)],
    );
    let service_option = rec(
        3,
        &service_imported(
            DOMAIN,
            &[(
                "ops.v1.Operations/GetOperation",
                Some(handler_policy("operation_creator_recheck")),
                false,
                false,
            )],
        ),
    );
    let descriptor = build_service_with_options(
        "GetWidget",
        standard(&[]),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![imported_file],
        &["ops.proto"],
        service_option,
    );
    let catalog = interpret(&descriptor).expect("imported_methods should be supported");
    let method = catalog
        .method("ops.v1.Operations/GetOperation")
        .expect("imported method should be in the catalog");
    assert!(matches!(
        method.disposition(),
        Disposition::HandlerPolicy(name) if name.as_bytes() == b"operation_creator_recheck"
    ));
}

#[test]
fn custom_partial_success_unspecified_stays_atomic_without_operation_output() {
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![service_root_requirement(1, "get", TYPE)],
            vec![partial_success(0)],
        ),
        &[
            repeated_field_def("requests", 1, 11, &[str_field(6, ".etag.v1.Widget")]),
            field_def("return_partial_success", 2, 8, &[]),
        ],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    let catalog = interpret(&descriptor).expect("custom batch-shaped method");
    let method = catalog.method("etag.v1.WidgetService/GetWidget").unwrap();
    assert_eq!(
        method.batch().unwrap().partial_success(),
        PartialSuccess::Never
    );
}

#[test]
fn custom_explicit_partial_success_requires_operation_output() {
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![service_root_requirement(1, "get", TYPE)],
            vec![partial_success(3)],
        ),
        &[
            repeated_field_def("requests", 1, 11, &[str_field(6, ".etag.v1.Widget")]),
            field_def("return_partial_success", 2, 8, &[]),
        ],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    assert_eq!(
        interpret(&descriptor).err(),
        Some(RegistrationError::InvalidMethodShape)
    );
}

#[test]
fn imported_resource_plurals_must_be_unique_when_referenced() {
    let a = message_def(
        "A",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options("other.example/A", "things/{thing}", "things"),
        )],
    );
    let b = message_def(
        "B",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options("other.example/B", "others/{other}", "things"),
        )],
    );
    let ext_file = proto3_file(
        "ext.proto",
        "ext",
        &["google/api/resource.proto"],
        &[rec(4, &a), rec(4, &b)],
    );
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![
                service_root_requirement(1, "a", "other.example/A"),
                service_root_requirement(1, "b", "other.example/B"),
            ],
            vec![],
        ),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![ext_file],
        &["ext.proto"],
    );
    assert_eq!(
        interpret(&descriptor).err(),
        Some(RegistrationError::ConflictingPlural),
        "duplicate plural across referenced imported resources was accepted"
    );
}

/// Proto2 differs from an edition only in what editions do not have either, or
/// what this library reads in neither.
#[test]
fn proto2_files_are_read_unless_they_need_a_required_field_a_group_or_a_default() {
    let proto2 = |field: Vec<u8>| {
        let request = message_def("GetWidgetRequest", &[name_request_field(), field], &[]);
        let rpc = rpc_def(
            "GetWidget",
            ".etag.v1.GetWidgetRequest",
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
            rec(4, &widget_message()),
            rec(4, &request),
            rec(6, &service_def("WidgetService", &[options], &[rpc])),
            str_field(12, "proto2"),
        ]));
        interpret(&file_set(&files))
    };
    let catalog = proto2(field_def("note", 2, 9, &[])).unwrap();
    assert_eq!(catalog.methods().len(), 1);
    for (what, field) in [
        ("a required field", field_def("note", 2, 9, &[num(4, 2)])),
        (
            "a group",
            field_def("note", 2, 10, &[str_field(6, ".etag.v1.Widget")]),
        ),
        (
            "a default",
            field_def("note", 2, 9, &[str_field(7, "none")]),
        ),
    ] {
        let refused = proto2(field).err();
        assert_eq!(
            refused,
            Some(RegistrationError::UnsupportedProto2),
            "{what}"
        );
    }
}

#[test]
fn malformed_and_unsupported_descriptor_frames_are_refused() {
    assert_eq!(
        Catalog::interpret(&[], "etag.v1.WidgetService").err(),
        Some(RegistrationError::MissingService)
    );
    assert_eq!(
        Catalog::interpret(&[10, 5, 10, 1], "etag.v1.WidgetService").err(),
        Some(RegistrationError::MalformedDescriptor)
    );
    assert_eq!(
        Catalog::interpret(b"", "widgets.example").err(),
        Some(RegistrationError::MissingService)
    );
    let base = base_api();
    assert!(Catalog::interpret(&base[..base.len() - 1], "etag.v1.WidgetService").is_err());

    let bad_edition = {
        let mut files = base_files();
        let api = proto3_file(
            "api.proto",
            "etag.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[str_field(12, "editions"), num(14, 1003)],
        );
        files.push(api);
        file_set(&files)
    };
    assert_eq!(
        interpret(&bad_edition).err(),
        Some(RegistrationError::UnsupportedEdition)
    );

    let duplicate = {
        let files = base_files();
        let api_file = proto3_file(
            "api.proto",
            "etag.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[rec(4, &widget_message())],
        );
        let mut files = files;
        files.push(api_file.clone());
        files.push(api_file);
        file_set(&files)
    };
    assert_eq!(
        interpret(&duplicate).err(),
        Some(RegistrationError::InvalidImport)
    );
}

#[test]
fn timeout_prone_limits_are_checked_before_work() {
    let oversized = vec![0u8; 16_777_217];
    assert_eq!(
        Catalog::interpret(&oversized, "etag.v1.WidgetService").err(),
        Some(RegistrationError::TooLarge)
    );
    assert!(Catalog::interpret(&[], "etag.v1.WidgetService").is_err());
}

#[test]
fn custom_method_requirements_parse_into_the_method() {
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![requirement(1, "inspect", Some("name"), Some(TYPE), &[])],
            vec![],
        ),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    let catalog = interpret(&descriptor).unwrap();
    let method = catalog.method("etag.v1.WidgetService/GetWidget").unwrap();
    assert_eq!(method.requirements().len(), 1);
    assert_eq!(
        method.requirements()[0].permission().key().as_bytes(),
        b"widgets.inspect"
    );
    assert_eq!(method.effect(), MethodEffect::ReadOnly);
}

#[test]
fn unreferenced_file_level_resource_definition_does_not_fail_interpretation() {
    let resource = msg(&[
        str_field(1, "other.example/External"),
        str_field(2, "externals/{external}"),
        str_field(5, "externals"),
    ]);
    let mut parts = vec![
        str_field(1, "ext.proto"),
        str_field(2, "ext"),
        str_field(3, "google/api/resource.proto"),
        str_field(12, "proto3"),
    ];
    parts.push(rec(8, &rec(1053, &resource)));
    let ext_file = msg(&parts);
    let descriptor = build_service(
        "GetWidget",
        standard(&[]),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![ext_file],
        &["ext.proto"],
    );
    assert!(interpret(&descriptor).is_ok());
}

#[test]
fn custom_repeated_target_is_per_item_and_rejects_foreign_condition_container() {
    let item = message_def(
        "Item",
        &[
            field_def("name", 1, 9, &[rec(8, &resource_reference(TYPE))]),
            field_def("flag", 2, 8, &[]),
        ],
        &[],
    );
    let field = repeated_field_def("requests", 1, 11, &[str_field(6, ".etag.v1.Item")]);
    let other = repeated_field_def("other", 2, 11, &[str_field(6, ".etag.v1.Item")]);
    let descriptor = build_service(
        "GetWidget",
        method_authz_custom(
            vec![
                requirement(
                    1,
                    "get",
                    Some("requests[].name"),
                    None,
                    &[str_field(6, "requests[].flag")],
                ),
                requirement(1, "get", Some("requests[].name"), None, &[]),
            ],
            vec![],
        ),
        &[field.clone(), other.clone()],
        "Widget",
        std::slice::from_ref(&item),
        &[],
        vec![],
        &[],
    );
    let catalog = interpret(&descriptor).expect("per-item custom requirement");
    let method = catalog.method("etag.v1.WidgetService/GetWidget").unwrap();
    let parsed_requirement = &method.requirements()[0];
    assert!(parsed_requirement.binding().is_per_item());
    assert!(matches!(
        parsed_requirement.binding().target(),
        Target::Resource(path) if path.as_bytes() == b"requests[].name"
    ));
    assert_eq!(
        parsed_requirement
            .condition()
            .expect("condition")
            .as_bytes(),
        b"requests[].flag"
    );

    let mismatched = build_service(
        "GetWidget",
        method_authz_custom(
            vec![
                requirement(
                    1,
                    "get",
                    Some("requests[].name"),
                    None,
                    &[str_field(6, "other[].flag")],
                ),
                requirement(1, "get", Some("requests[].name"), None, &[]),
            ],
            vec![],
        ),
        &[field, other],
        "Widget",
        &[item],
        &[],
        vec![],
        &[],
    );
    assert_eq!(
        interpret(&mismatched).err(),
        Some(RegistrationError::InvalidMethodShape)
    );
}

fn guarded_widget() -> Vec<u8> {
    message_def(
        "Widget",
        &[
            field_def("name", 1, 9, &[]),
            field_def(
                "owner",
                2,
                9,
                &[rec(8, &msg(&[field_authz(1, "setOwner")]))],
            ),
        ],
        &[rec(
            7,
            &resource_options(
                TYPE,
                "companies/{company}/teams/{team}/widgets/{widget}",
                "widgets",
            ),
        )],
    )
}

#[test]
fn custom_explicit_writer_guard_marks_method_mutating() {
    let widget = guarded_widget();
    let fields = vec![
        parent_request_field(),
        field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
    ];
    let requirements = || vec![requirement(1, "inspect", Some("parent"), Some(TYPE), &[])];
    let descriptor = build_service_with_widget(
        widget.clone(),
        "CreateWidget",
        method_authz_custom(requirements(), vec![]),
        &fields,
        "Widget",
        &[],
        &[],
        vec![],
        &[],
        rec(3, &service_options(DOMAIN, true)),
    );
    let catalog = interpret(&descriptor).expect("custom explicit writer");
    let method = catalog
        .method("etag.v1.WidgetService/CreateWidget")
        .unwrap();
    assert_eq!(method.effect(), MethodEffect::Mutating);
    assert!(catalog.key("widgets.setOwner").is_some());

    let no_side_effects = build_service_with_widget(
        widget,
        "CreateWidget",
        method_authz_custom(requirements(), vec![]),
        &fields,
        "Widget",
        &[],
        &[num(34, 1)],
        vec![],
        &[],
        rec(3, &service_options(DOMAIN, true)),
    );
    assert_eq!(
        interpret(&no_side_effects).err(),
        Some(RegistrationError::InvalidMethodShape),
        "NO_SIDE_EFFECTS must be rejected when an explicit writer has a mutating guard"
    );
}

fn explicit_writer(widget: Vec<u8>, rpc: &str, target: &str, fields: &[Vec<u8>]) -> Vec<u8> {
    build_service_with_widget(
        widget,
        rpc,
        method_authz_custom(
            vec![requirement(3, "modify", Some(target), Some(TYPE), &[])],
            vec![],
        ),
        fields,
        "Widget",
        &[],
        &[],
        vec![],
        &[],
        rec(3, &service_options(DOMAIN, true)),
    )
}

/// §4.5: a server that cannot enforce a guard must not serve the writer, and
/// explicit requirements do not excuse one.
#[test]
fn a_guarded_writer_that_cannot_be_read_is_refused() {
    let plain_parent = field_def("parent", 1, 9, &[]);
    let body = field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]);
    let fields = [plain_parent, body];
    assert_eq!(
        interpret(&explicit_writer(
            guarded_widget(),
            "CreateWidget",
            "parent",
            &fields
        ))
        .err(),
        Some(RegistrationError::InvalidMethodShape)
    );
}

/// §4.5: the server enforces every guard on the fields that a standard writer
/// writes. Neither a handler policy nor the deployment learns which guards a
/// call needs, so such a writer cannot be served.
#[test]
fn a_guarded_writer_needs_declared_permissions() {
    use authz::client::{Client, Features, Retention};
    use authz::descriptor::AuthzExtensions;
    let body = || field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]);
    let build = |widget: Vec<u8>, name: &str, options: &[Vec<u8>]| {
        let request = format!("{name}Request");
        let rpc = rpc_def(
            name,
            &format!(".etag.v1.{request}"),
            ".etag.v1.Widget",
            options,
            &[],
        );
        let service = service_def(
            "WidgetService",
            &[rec(3, &service_options(DOMAIN, false))],
            &[rpc],
        );
        let mut files = base_files();
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[
                rec(4, &widget),
                rec(
                    4,
                    &message_def(&request, &[parent_request_field(), body()], &[]),
                ),
                rec(6, &service),
            ],
        ));
        file_set(&files)
    };
    let managed = || vec![rec(4, &method_options(str_field(2, "manage")))];
    for options in [managed(), Vec::new()] {
        let guarded = build(guarded_widget(), "CreateWidget", &options);
        assert_eq!(
            interpret(&guarded).err(),
            Some(RegistrationError::InvalidMethodShape)
        );
        // A client lets the server decide such a call (§4.2).
        for features in [Features::Core, Features::FieldGuards] {
            assert!(
                Client::from_descriptors(
                    &guarded,
                    "etag.v1.WidgetService",
                    AuthzExtensions::REFERENCE,
                    features,
                    "one",
                    Retention::Single,
                )
                .is_ok()
            );
        }
        // Without a guard, or without the shape of a writer, nothing is lost.
        assert!(interpret(&build(plain_widget(), "CreateWidget", &options)).is_ok());
        assert!(interpret(&build(guarded_widget(), "ImportWidget", &options)).is_ok());
    }
}

/// §4.5 holds for an RPC that this API only implements. One that it does not
/// implement is never served.
#[test]
fn an_imported_guarded_writer_needs_declared_permissions() {
    let request = message_def(
        "CreateWidgetRequest",
        &[
            parent_request_field(),
            field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
        ],
        &[],
    );
    let operations = service_def(
        "Operations",
        &[],
        &[rpc_def(
            "CreateWidget",
            ".ops.v1.CreateWidgetRequest",
            ".etag.v1.Widget",
            &[],
            &[],
        )],
    );
    let imported = proto3_file(
        "ops.proto",
        "ops.v1",
        &["google/api/resource.proto", "authz/v1/annotations.proto"],
        &[rec(4, &request), rec(6, &operations)],
    );
    let build = |widget: Vec<u8>, authz: Option<Vec<u8>>, unimplemented: bool| {
        let entry = (
            "ops.v1.Operations/CreateWidget",
            authz,
            false,
            unimplemented,
        );
        interpret(&build_service_with_widget(
            widget,
            "GetWidget",
            standard(&[]),
            &[name_request_field()],
            "Widget",
            &[],
            &[],
            vec![imported.clone()],
            &["ops.proto"],
            rec(3, &service_imported(DOMAIN, &[entry])),
        ))
        .err()
    };
    let managed = || Some(str_field(2, "manage"));
    assert_eq!(
        build(guarded_widget(), managed(), false),
        Some(RegistrationError::InvalidMethodShape)
    );
    assert_eq!(build(plain_widget(), managed(), false), None);
    assert_eq!(build(guarded_widget(), None, true), None);
}

/// AIP-134: `update_mask` is a FieldMask. Any other type would be ignored and
/// the fields it names written without their guards.
#[test]
fn an_update_mask_must_be_a_field_mask() {
    let body = field_def("widget", 1, 11, &[str_field(6, ".etag.v1.Widget")]);
    for mask in [
        field_def("update_mask", 2, 9, &[]),
        repeated_field_def("update_mask", 2, 9, &[]),
        field_def("update_mask", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
    ] {
        let fields = [body.clone(), mask];
        let descriptor = explicit_writer(guarded_widget(), "UpdateWidget", "widget.name", &fields);
        assert_eq!(
            interpret(&descriptor).err(),
            Some(RegistrationError::InvalidMethodShape)
        );
    }
}

#[test]
fn imported_explicit_writer_guard_marks_method_mutating() {
    let widget = guarded_widget();
    let request = message_def(
        "CreateWidgetRequest",
        &[
            parent_request_field(),
            field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
        ],
        &[],
    );
    let operations = service_def(
        "Operations",
        &[],
        &[rpc_def(
            "CreateWidget",
            ".ops.v1.CreateWidgetRequest",
            ".etag.v1.Widget",
            &[],
            &[],
        )],
    );
    let imported_file = proto3_file(
        "ops.proto",
        "ops.v1",
        &["google/api/resource.proto", "authz/v1/annotations.proto"],
        &[rec(4, &request), rec(6, &operations)],
    );
    let build = |side_effect_free: bool| {
        let service_option = rec(
            3,
            &service_imported(
                DOMAIN,
                &[(
                    "ops.v1.Operations/CreateWidget",
                    Some(requirements(&[requirement(
                        1,
                        "inspect",
                        Some("parent"),
                        Some(TYPE),
                        &[],
                    )])),
                    side_effect_free,
                    false,
                )],
            ),
        );
        build_service_with_widget(
            widget.clone(),
            "GetWidget",
            standard(&[]),
            &[name_request_field()],
            "Widget",
            &[],
            &[],
            vec![imported_file.clone()],
            &["ops.proto"],
            service_option,
        )
    };
    let descriptor = build(false);
    let catalog = interpret(&descriptor).expect("imported explicit writer");
    let method = catalog
        .method("ops.v1.Operations/CreateWidget")
        .expect("imported method");
    assert_eq!(method.effect(), MethodEffect::Mutating);
    assert!(catalog.key("widgets.setOwner").is_some());

    assert_eq!(
        interpret(&build(true)).err(),
        Some(RegistrationError::InvalidMethodShape),
        "imported no_side_effects must be rejected beside a mutating writer guard"
    );
}

fn message_field(name: &str, number: u64, message: &str) -> Vec<u8> {
    field_def(name, number, 11, &[str_field(6, message)])
}

/// `UpdateWidget`, the standard writer, over a widget with these fields.
fn update_widget(fields: &[Vec<u8>], messages: &[Vec<u8>]) -> Vec<u8> {
    let options = resource_options(
        TYPE,
        "companies/{company}/teams/{team}/widgets/{widget}",
        "widgets",
    );
    let mut widget = vec![field_def("name", 1, 9, &[])];
    widget.extend_from_slice(fields);
    build_service_with_widget(
        message_def("Widget", &widget, &[rec(7, &options)]),
        "UpdateWidget",
        standard(&[]),
        &[message_field("widget", 1, ".etag.v1.Widget")],
        "Widget",
        messages,
        &[],
        vec![],
        &[],
        rec(3, &service_options(DOMAIN, true)),
    )
}

#[test]
fn an_unannotated_resource_name_and_a_nested_name_are_different_fields() {
    let metadata = message_def(
        "Metadata",
        &[field_def(
            "name",
            1,
            9,
            &[rec(8, &field_authz(2, "setLabel"))],
        )],
        &[],
    );
    let descriptor = update_widget(
        &[message_field("metadata", 2, ".etag.v1.Metadata")],
        &[metadata],
    );
    let catalog = interpret(&descriptor).unwrap();
    let fields = catalog.methods()[0].writable_fields();
    let identifier = &fields[0][0];
    let label = &fields[fields[0][1].child().unwrap()][0];
    assert_eq!(identifier.name(), "name");
    assert_eq!(label.name(), "name");
    assert!(!identifier.is_writable());
    assert!(label.is_writable());
    assert_eq!(label.guard().unwrap().key(), "widgets.setLabel");
}

#[test]
fn shared_message_types_are_read_once_however_many_paths_reach_them() {
    // Each level names the next one twice, so 200 levels hold 2^200 paths.
    let depth = 200;
    let mut messages = Vec::new();
    for level in 0..depth {
        let next = format!(".etag.v1.M{}", level + 1);
        messages.push(message_def(
            &format!("M{level}"),
            &[message_field("a", 1, &next), message_field("b", 2, &next)],
            &[],
        ));
    }
    let owner = field_def("owner", 1, 9, &[rec(8, &field_authz(2, "setOwner"))]);
    messages.push(message_def(&format!("M{depth}"), &[owner], &[]));
    let descriptor = update_widget(&[message_field("root", 2, ".etag.v1.M0")], &messages);
    let catalog = interpret(&descriptor).unwrap();
    assert!(catalog.key("widgets.setOwner").is_some());
    assert!(!authz::server::descriptor_etag(&catalog).is_empty());
}

#[test]
fn a_guard_below_a_recursive_message_is_enforced() {
    // Only `Tree` is recursive, so the guard on `Detail` is valid (§4.5).
    let tree = message_def(
        "Tree",
        &[
            message_field("child", 1, ".etag.v1.Tree"),
            message_field("detail", 2, ".etag.v1.Detail"),
        ],
        &[],
    );
    let owner = field_def("owner", 1, 9, &[rec(8, &field_authz(2, "setOwner"))]);
    let detail = message_def("Detail", &[owner], &[]);
    let descriptor = update_widget(
        &[message_field("tree", 2, ".etag.v1.Tree")],
        &[tree, detail],
    );
    let catalog = interpret(&descriptor).unwrap();
    assert!(catalog.key("widgets.setOwner").is_some());
}

/// An API that imports one resource whose pattern no request can name.
fn importing_odd_resource(pattern: &str, referenced: bool) -> Vec<u8> {
    let odd = "other.example/Odd";
    let definition = msg(&[
        str_field(1, odd),
        str_field(2, pattern),
        str_field(5, "odds"),
    ]);
    let annotated = message_def(
        "Annotated",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options("other.example/Annotated", pattern, "annotateds"),
        )],
    );
    let ext_file = msg(&[
        str_field(1, "ext.proto"),
        str_field(2, "ext"),
        str_field(3, "google/api/resource.proto"),
        rec(4, &annotated),
        rec(8, &rec(1053, &definition)),
        str_field(12, "proto3"),
    ]);
    let mut fields = vec![name_request_field()];
    let mut list = vec![requirement(1, "get", Some("name"), None, &[])];
    if referenced {
        fields.push(field_def("odd", 2, 9, &[rec(8, &resource_reference(odd))]));
        list.push(requirement(1, "peek", Some("odd"), None, &[]));
    }
    build_service(
        "GetWidget",
        requirements(&list),
        &fields,
        "Widget",
        &[],
        &[],
        vec![ext_file],
        &["ext.proto"],
    )
}

#[test]
fn only_a_referenced_import_must_follow_the_pattern_rules() {
    for pattern in ["*", "_deleted-topic_/{a}_{b}", "odds/fixed"] {
        assert!(
            interpret(&importing_odd_resource(pattern, false)).is_ok(),
            "{pattern} is never bound"
        );
        assert!(
            interpret(&importing_odd_resource(pattern, true)).is_err(),
            "{pattern} cannot be bound"
        );
    }
    assert_eq!(
        interpret(&importing_odd_resource("odds/{odd}", true)).err(),
        None
    );
}

/// A condition is off in a plain Get, so only the permissions the Get always
/// needs decide whether a caller can name the resource (§3.6).
#[test]
fn a_conditional_requirement_does_not_make_a_readable_resource_unnameable() {
    use authz::context::{Profile, Projection};
    use authz::policy::{Assignment, Membership, Policy, Recipient};
    use authz::store::Store;
    let catalog = |always: &str, when_flagged: &str| {
        interpret(&build_service(
            "GetWidget",
            method_authz_custom(
                vec![
                    requirement(1, always, Some("name"), Some(TYPE), &[]),
                    requirement(
                        1,
                        when_flagged,
                        Some("name"),
                        Some(TYPE),
                        &[str_field(6, "flag")],
                    ),
                ],
                vec![],
            ),
            &[name_request_field(), field_def("flag", 2, 8, &[])],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ))
        .unwrap()
    };
    // Alice reads every widget of company A. Her group may not `reveal` one
    // of them: a rule about a widget she can already see needs no boundary.
    let accepted = |catalog: Catalog| {
        let mut policy = Policy::new();
        policy.memberships.push(Membership {
            group: text("ops"),
            subject: text("alice"),
        });
        policy.bindings.push(Assignment {
            recipient: Recipient::Group(text("ops")),
            grant: forbid(nm(CHILD), vec![operation_selector("reveal")]),
        });
        policy.assign_subject(
            "alice",
            permit(nm("companies/A"), vec![operation_selector("get")]),
        );
        let mode = Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        };
        Store::new(catalog, policy, mode).is_ok()
    };
    assert!(accepted(catalog("get", "reveal")));
    assert!(!accepted(catalog("reveal", "get")));
}

#[test]
fn client_refreshes_advisory_and_core_descriptors_in_place_preserving_floor() {
    use authz::client::{
        Client, ClientError, Features, Offer, Receipt, Retention, Unavailable, Verdict,
    };
    use authz::context::{Context, Group, KeySet, Kind, Profile, Response, Scope, Stamp};
    use authz::descriptor::AuthzExtensions;
    use authz::policy::Ceiling;
    let v1 = base_api();
    let v2 = {
        let touch_authz = requirements(&[requirement(99, "touch", Some("name"), Some(TYPE), &[])]);
        let service = service_def(
            "WidgetService",
            &[rec(3, &service_options(DOMAIN, true))],
            &[
                rpc_def(
                    "GetWidget",
                    ".etag.v1.GetWidgetRequest",
                    ".etag.v1.Widget",
                    &[rec(4, &method_options(msg(&[standard(&[])])))],
                    &[],
                ),
                rpc_def(
                    "TouchWidget",
                    ".etag.v1.GetWidgetRequest",
                    ".etag.v1.Widget",
                    &[rec(4, &method_options(touch_authz))],
                    &[],
                ),
            ],
        );
        let mut files = base_files();
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[
                rec(4, &widget_message()),
                rec(
                    4,
                    &message_def("GetWidgetRequest", &[name_request_field()], &[]),
                ),
                rec(6, &service),
            ],
        ));
        file_set(&files)
    };
    assert_eq!(
        interpret(&v2).err(),
        Some(RegistrationError::InvalidMethodShape)
    );

    let mut client = Client::from_descriptors(
        &v1,
        "etag.v1.WidgetService",
        AuthzExtensions::REFERENCE,
        Features::FieldGuards,
        "s1",
        Retention::Single,
    )
    .unwrap()
    .with_etag("\"v1\"")
    .unwrap();
    let now = ts(100, 0);
    let (_, t1) = client.dispatch_root().unwrap();
    let reply = Response {
        stamp: Stamp {
            service: text(DOMAIN),
            descriptor_etag: text("\"v1\""),
            subject: text("alice/session-1"),
            token: text("tok-1"),
            expires: ts(200, 0),
        },
        profile: Profile::GrantShaped,
        key_sets: vec![KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        }],
        contexts: vec![Context {
            anchor: authz::Name::root(),
            requested_anchors: vec![authz::Name::root()],
            claims: vec![Group {
                scope: Scope::Root,
                key_set: 1,
                kind: Kind::Allow,
                holes: vec![],
            }],
            descendants_omitted: false,
        }],
        discarded: 0,
    };
    assert!(client.receive(t1, &reply, now).accepted());
    let (_, inflight) = client.dispatch_root().unwrap();

    // Refreshing with v2 degrades TouchWidget in place while keeping floor and subject.
    client
        .refresh_descriptors(
            &v2,
            "etag.v1.WidgetService",
            AuthzExtensions::REFERENCE,
            Features::FieldGuards,
            "\"v2\"",
        )
        .unwrap();
    assert_eq!(client.loaded_etag(), Some("\"v2\""));
    assert_eq!(client.subject_context(), Some("alice/session-1"));
    assert!(matches!(
        client.receive(inflight, &reply, now),
        Receipt::Ignored
    ));
    let (next_query, _) = client.dispatch_root().unwrap();
    assert_eq!(next_query.floor.as_deref(), Some("tok-1"));
    let touch = client
        .catalog()
        .method("etag.v1.WidgetService/TouchWidget")
        .unwrap();
    assert!(matches!(touch.disposition(), Disposition::Undeclared));
    assert_eq!(touch.effect(), MethodEffect::Unknown);
    let touch_call = call("etag.v1.WidgetService/TouchWidget", get_call_bytes(CHILD));
    assert!(matches!(
        client
            .at(now)
            .offer(touch_call.as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Defer))
    ));
    assert_eq!(
        client
            .at(now)
            .offer(touch_call.as_call(), &read_only_ceiling())
            .err(),
        Some(Unavailable::Effect)
    );

    // Failed refreshes leave the live client state intact.
    assert_eq!(
        client
            .refresh_descriptors(
                &v2,
                "etag.v1.WidgetService",
                AuthzExtensions::REFERENCE,
                Features::FieldGuards,
                "",
            )
            .err(),
        Some(ClientError::EmptyEtag)
    );
    assert_eq!(
        client
            .refresh_descriptors(
                b"\xff",
                "etag.v1.WidgetService",
                AuthzExtensions::REFERENCE,
                Features::FieldGuards,
                "\"v3\"",
            )
            .err(),
        Some(ClientError::Descriptors(
            RegistrationError::MalformedDescriptor
        ))
    );
    assert_eq!(client.loaded_etag(), Some("\"v2\""));

    // A Core client refreshes guarded descriptors in place while keeping guards ignored.
    let mut core = Client::from_descriptors(
        SUITE_PB,
        SUITE_SERVICE,
        AuthzExtensions::REFERENCE,
        Features::Core,
        "s1",
        Retention::Single,
    )
    .unwrap();
    let (_, core_ticket) = core.dispatch_root().unwrap();
    assert!(core.receive(core_ticket, &reply, now).accepted());
    core.refresh_descriptors(
        SUITE_PB,
        SUITE_SERVICE,
        AuthzExtensions::REFERENCE,
        Features::Core,
        "\"core-v2\"",
    )
    .unwrap();
    assert!(core.catalog().key("widgets.setOwner").is_none());
    assert_eq!(core.loaded_etag(), Some("\"core-v2\""));
    assert_eq!(
        core.dispatch_root().unwrap().0.floor.as_deref(),
        Some("tok-1")
    );
}

fn gadget(resource_type: &str) -> Vec<u8> {
    message_def(
        "Gadget",
        &[
            field_def("name", 1, 9, &[]),
            field_def(
                "owner",
                2,
                9,
                &[rec(8, &msg(&[field_authz(1, "setOwner")]))],
            ),
        ],
        &[rec(
            7,
            &resource_options(
                resource_type,
                "companies/{company}/gadgets/{gadget}",
                "gadgets",
            ),
        )],
    )
}

fn plain_widget() -> Vec<u8> {
    message_def(
        "Widget",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options(
                TYPE,
                "companies/{company}/teams/{team}/widgets/{widget}",
                "widgets",
            ),
        )],
    )
}

/// §4.2 lets one package declare resources under several service names, so two
/// types can end in `Widget`. The response and request say which one is meant.
#[test]
fn a_type_name_shared_by_two_resources_does_not_hide_a_guard() {
    let catalog = interpret(&build_service_with_widget(
        plain_widget(),
        "UpdateWidget",
        method_authz_custom(
            vec![requirement(
                3,
                "modify",
                Some("gadget.name"),
                Some("other.example/Widget"),
                &[],
            )],
            vec![],
        ),
        &[field_def(
            "gadget",
            1,
            11,
            &[str_field(6, ".etag.v1.Gadget")],
        )],
        "Gadget",
        &[gadget("other.example/Widget")],
        &[],
        vec![],
        &[],
        rec(3, &service_options(DOMAIN, true)),
    ))
    .unwrap();
    let method = catalog
        .method("etag.v1.WidgetService/UpdateWidget")
        .unwrap();
    assert_eq!(method.address().unwrap().operation(), Standard::Update);
    assert!(catalog.key("gadgets.setOwner").is_some());
}

/// An operation response does not say which resource is written. The request
/// decides, unless the RPC might also write a guarded resource unwatched.
#[test]
fn an_operation_that_may_write_an_unmatched_guarded_resource_is_refused() {
    let build = |gadget: Vec<u8>| {
        let operations = proto3_file(
            "operations.proto",
            "google.longrunning",
            &[],
            &[
                rec(4, &message_def("Operation", &[], &[])),
                rec(6, &service_def("Operations", &[], &[])),
            ],
        );
        let modify = requirement(3, "modify", Some("widget.name"), None, &[]);
        let rpc = rpc_def(
            "UpdateWidget",
            ".etag.v1.UpdateWidgetRequest",
            ".google.longrunning.Operation",
            &[rec(4, &method_options(requirements(&[modify])))],
            &[],
        );
        let request = message_def(
            "UpdateWidgetRequest",
            &[field_def(
                "widget",
                1,
                11,
                &[str_field(6, ".etag.v1.Widget")],
            )],
            &[],
        );
        let service = service_def(
            "WidgetService",
            &[rec(3, &service_options(DOMAIN, false))],
            &[rpc],
        );
        let mut files = base_files();
        files.push(operations);
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &[
                "authz/v1/annotations.proto",
                "google/api/resource.proto",
                "operations.proto",
            ],
            &[
                rec(4, &gadget),
                rec(4, &guarded_widget()),
                rec(4, &request),
                rec(6, &service),
            ],
        ));
        interpret(&file_set(&files))
    };
    let options = resource_options(
        "other.example/Widget",
        "companies/{company}/gadgets/{gadget}",
        "gadgets",
    );
    let plain = message_def(
        "Gadget",
        &[field_def("name", 1, 9, &[])],
        &[rec(7, &options)],
    );
    let catalog = build(plain).unwrap();
    let method = catalog
        .method("etag.v1.WidgetService/UpdateWidget")
        .unwrap();
    assert!(matches!(
        method.address().unwrap().binding().target(),
        Target::Resource(path) if path == "widget.name"
    ));
    assert!(catalog.key("widgets.setOwner").is_some());
    assert_eq!(
        build(gadget("other.example/Widget")).err(),
        Some(RegistrationError::InvalidMethodShape)
    );
}

/// §4.5 holds for an imported RPC that this API implements, whichever package
/// declares the resource it writes.
#[test]
fn an_imported_writer_keeps_the_guards_of_its_own_package() {
    let build = |resource: Vec<u8>, fields: &[Vec<u8>]| {
        let service = service_def(
            "Gadgets",
            &[],
            &[
                rpc_def(
                    "GetGadget",
                    ".ops.v1.GetGadgetRequest",
                    ".ops.v1.Gadget",
                    &[],
                    &[],
                ),
                rpc_def(
                    "UpdateGadget",
                    ".ops.v1.UpdateGadgetRequest",
                    ".ops.v1.Gadget",
                    &[],
                    &[],
                ),
            ],
        );
        let file = proto3_file(
            "ops.proto",
            "ops.v1",
            &["google/api/resource.proto", "authz/v1/annotations.proto"],
            &[
                rec(4, &resource),
                rec(
                    4,
                    &message_def("GetGadgetRequest", &[name_request_field()], &[]),
                ),
                rec(4, &message_def("UpdateGadgetRequest", fields, &[])),
                rec(6, &service),
            ],
        );
        let inspect = requirement(1, "inspect", None, Some(TYPE), &[rec(4, &msg(&[]))]);
        let modify = requirement(3, "modify", None, Some(TYPE), &[rec(4, &msg(&[]))]);
        interpret(&build_service_with_widget(
            plain_widget(),
            "GetWidget",
            standard(&[]),
            &[name_request_field()],
            "Widget",
            &[],
            &[],
            vec![file],
            &["ops.proto"],
            rec(
                3,
                &service_imported(
                    DOMAIN,
                    &[
                        (
                            "ops.v1.Gadgets/GetGadget",
                            Some(requirements(&[inspect])),
                            false,
                            false,
                        ),
                        (
                            "ops.v1.Gadgets/UpdateGadget",
                            Some(requirements(&[modify])),
                            false,
                            false,
                        ),
                    ],
                ),
            ),
        ))
    };
    let body = [field_def(
        "gadget",
        1,
        11,
        &[str_field(6, ".ops.v1.Gadget")],
    )];
    let catalog = build(gadget("other.example/Gadget"), &body).unwrap();
    let method = catalog.method("ops.v1.Gadgets/UpdateGadget").unwrap();
    assert_eq!(method.address().unwrap().operation(), Standard::Update);
    assert!(catalog.key("gadgets.setOwner").is_some());
    // Reads write no guarded field, so they stay this API's own custom methods.
    let read = catalog.method("ops.v1.Gadgets/GetGadget").unwrap();
    assert!(read.address().is_none());
    // Nothing can say what a request without the resource writes.
    let flat = [field_def("name", 1, 9, &[]), field_def("owner", 2, 9, &[])];
    assert_eq!(
        build(gadget("other.example/Gadget"), &flat).err(),
        Some(RegistrationError::InvalidMethodShape)
    );
    // Without a guard the resource is none of this API's business.
    let plain = message_def(
        "Gadget",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options(
                "other.example/Gadget",
                "companies/{company}/gadgets/{gadget}",
                "",
            ),
        )],
    );
    let catalog = build(plain, &body).unwrap();
    let method = catalog.method("ops.v1.Gadgets/UpdateGadget").unwrap();
    assert!(method.address().is_none());
}

/// The default target is a field like any other: its reference says whether it
/// holds the name of a resource or that of a parent (§4.2).
#[test]
fn a_default_target_binds_what_its_reference_says() {
    let target = |name: &str, reference: Vec<u8>| {
        let catalog = interpret(&build_service(
            "InspectWidget",
            requirements(&[requirement(1, "inspect", None, None, &[])]),
            &[field_def(name, 1, 9, &[rec(8, &reference)])],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ))
        .unwrap();
        let method = catalog
            .method("etag.v1.WidgetService/InspectWidget")
            .unwrap();
        let requirement = &method.requirements()[0];
        assert_eq!(requirement.permission().resource_type(), TYPE);
        requirement.binding().target().clone()
    };
    for name in ["name", "parent"] {
        assert!(
            matches!(target(name, resource_reference(TYPE)), Target::Resource(path) if path == name),
            "{name} holds a resource"
        );
        assert!(
            matches!(target(name, child_reference(TYPE)), Target::Parent(path) if path == name),
            "{name} holds a parent"
        );
    }
}

/// §4.2 gives a requirement without a target field a default one, and a parent
/// target is the parent of whichever field that is.
#[test]
fn a_parent_target_can_use_the_default_field() {
    let build = |reference: Vec<u8>, name: &str| {
        let create = requirement(2, "create", None, None, &[int_field(9, 1)]);
        interpret(&build_service(
            "ImportWidget",
            requirements(&[create]),
            &[field_def(name, 1, 9, &[rec(8, &reference)])],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ))
    };
    let catalog = build(resource_reference(TYPE), "name").unwrap();
    let method = catalog
        .method("etag.v1.WidgetService/ImportWidget")
        .unwrap();
    let binding = method.requirements()[0].binding();
    assert!(matches!(binding.target(), Target::ParentOf(path) if path == "name"));
    // A field that already names a parent has no parent to derive (§4.2).
    assert_eq!(
        build(child_reference(TYPE), "parent").err(),
        Some(RegistrationError::InvalidMethodShape)
    );
}

/// Proto3 text and enum fields have no presence, so a default value that is
/// written out means the same as one that is left out (AIP-149).
#[test]
fn an_explicit_default_is_an_unset_option() {
    let build = |rpc: &str, authz: &[Vec<u8>]| {
        interpret(&build_service(
            rpc,
            msg(authz),
            &[name_request_field()],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ))
        .map(|_| ())
    };
    let get = |extra: &[Vec<u8>]| requirements(&[requirement(1, "get", None, None, extra)]);
    let filter = str_field(4, "");
    let partial = int_field(5, 0);
    for authz in [
        get(&[]),
        get(&[str_field(5, ""), str_field(6, "")]),
        handler_policy("owner"),
        standard(&[]),
    ] {
        let explicit = [authz, filter.clone(), partial.clone()];
        assert_eq!(build("GetWidget", &explicit), Ok(()));
    }
    // A member of a oneof does have presence.
    let named = requirements(&[requirement(1, "get", Some(""), None, &[])]);
    assert!(build("GetWidget", &[named]).is_err());
    assert!(build("GetWidget", &[handler_policy("")]).is_err());
}
