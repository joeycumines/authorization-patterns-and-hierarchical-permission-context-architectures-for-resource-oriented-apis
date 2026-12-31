//! The build rejections of §4.2, row by row. Every case pairs a declaration
//! that interprets with the same one carrying a single offending change, so
//! a refusal cannot come from an unrelated fault in the fixture.

use authz::descriptor::{Catalog, RegistrationError};

use crate::support::TYPE;
use crate::support::desc::*;

const SERVICE: &str = "etag.v1.WidgetService";
const PATTERN: &str = "companies/{company}/teams/{team}/widgets/{widget}";
const TEAM_TYPE: &str = "widgets.example/Team";

#[derive(Clone)]
struct Api {
    rpc: &'static str,
    authz: Vec<u8>,
    fields: Vec<Vec<u8>>,
    output: &'static str,
    /// Streaming flags and method options besides the authorization one.
    flags: Vec<Vec<u8>>,
    options: Vec<Vec<u8>>,
    widget: Vec<u8>,
    messages: Vec<Vec<u8>>,
    service: Vec<u8>,
    /// The options of further services beside `WidgetService`, which have no
    /// methods of their own.
    siblings: Vec<Vec<u8>>,
    /// The files of other packages.
    files: Vec<Vec<u8>>,
}

impl Api {
    /// `GetWidget`, the standard form, on one resource type.
    fn get() -> Self {
        Self {
            rpc: "GetWidget",
            authz: standard(&[]),
            fields: vec![name_request_field()],
            output: ".etag.v1.Widget",
            flags: vec![],
            options: vec![],
            widget: widget_message(),
            messages: vec![],
            service: service_options("widgets.example", true),
            siblings: vec![],
            files: vec![],
        }
    }

    /// `GetWidget` with the given explicit requirements.
    fn explicit(list: &[Vec<u8>]) -> Self {
        Self {
            authz: requirements(list),
            ..Self::get()
        }
    }

    /// A custom method, whose name is no AIP verb on the resource.
    fn custom(list: &[Vec<u8>]) -> Self {
        Self {
            rpc: "InspectWidget",
            ..Self::explicit(list)
        }
    }

    fn with(mut self, change: impl FnOnce(&mut Self)) -> Self {
        change(&mut self);
        self
    }

    fn accepted(&self) -> bool {
        self.error().is_none()
    }

    fn error(&self) -> Option<RegistrationError> {
        self.interpret().err()
    }

    fn interpret(&self) -> Result<Catalog, RegistrationError> {
        let request = message_def(&format!("{}Request", self.rpc), &self.fields, &[]);
        let mut method = vec![rec(51001, &self.authz)];
        method.extend(self.options.iter().cloned());
        let rpc = rpc_def(
            self.rpc,
            &format!(".etag.v1.{}Request", self.rpc),
            self.output,
            &[rec(4, &msg(&method))],
            &self.flags,
        );
        let mut parts = vec![rec(4, &self.widget), rec(4, &request)];
        parts.extend(self.messages.iter().map(|message| rec(4, message)));
        parts.push(rec(
            6,
            &service_def("WidgetService", &[rec(3, &self.service)], &[rpc]),
        ));
        for (index, options) in self.siblings.iter().enumerate() {
            let service = service_def(&format!("Sibling{index}"), &[rec(3, options)], &[]);
            parts.push(rec(6, &service));
        }
        let field_mask = proto3_file(
            "google/protobuf/field_mask.proto",
            "google.protobuf",
            &[],
            &[rec(
                4,
                &message_def("FieldMask", &[repeated_field_def("paths", 1, 9, &[])], &[]),
            )],
        );
        let operations = msg(&[
            str_field(1, "google/longrunning/operations.proto"),
            str_field(2, "google.longrunning"),
            rec(4, &message_def("Operation", &[], &[])),
            rec(
                4,
                &message_def("GetOperationRequest", &[field_def("name", 1, 9, &[])], &[]),
            ),
            rec(
                6,
                &service_def(
                    "Operations",
                    &[],
                    &[
                        operations_rpc("GetOperation"),
                        operations_rpc("WaitOperation"),
                    ],
                ),
            ),
            str_field(12, "proto3"),
        ]);
        let mut files = base_files();
        files.push(operations);
        files.push(field_mask);
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &[
                "google/protobuf/field_mask.proto",
                "authz/v1/annotations.proto",
                "google/api/resource.proto",
                "google/longrunning/operations.proto",
            ],
            &parts,
        ));
        files.extend(self.files.iter().cloned());
        Catalog::interpret(&file_set(&files), SERVICE)
    }
}

fn operations_rpc(name: &str) -> Vec<u8> {
    rpc_def(
        name,
        ".google.longrunning.GetOperationRequest",
        ".google.longrunning.Operation",
        &[],
        &[],
    )
}

#[track_caller]
fn rejects(label: &str, valid: &Api, change: impl FnOnce(&mut Api)) {
    assert_eq!(valid.error(), None, "{label}: the control must interpret");
    let changed = valid.clone().with(change);
    assert!(!changed.accepted(), "{label}: accepted");
}

fn resource(name: &str, type_name: &str, patterns: &[&str], plural: &str) -> Vec<u8> {
    let mut option = vec![str_field(1, type_name)];
    option.extend(patterns.iter().map(|pattern| str_field(2, pattern)));
    option.push(str_field(5, plural));
    message_def(
        name,
        &[field_def("name", 1, 9, &[])],
        &[rec(7, &rec(1053, &msg(&option)))],
    )
}

fn get_requirement() -> Vec<u8> {
    requirement(1, "get", Some("name"), None, &[])
}

fn at_root(operation: &str) -> Vec<u8> {
    requirement(1, operation, None, None, &[rec(4, &[])])
}

fn child(name: &str, fields: &[Vec<u8>]) -> Vec<u8> {
    message_def(name, fields, &[])
}

fn of(type_name: &str) -> Vec<u8> {
    str_field(6, type_name)
}

fn reference(name: &str, number: u64, target: &[u8]) -> Vec<u8> {
    field_def(name, number, 9, &[rec(8, target)])
}

#[test]
fn the_api_service_name_is_present_well_formed_and_unambiguous() {
    let get = Api::get();
    assert!(
        get.clone()
            .with(|api| api.service = service_options("", true))
            .accepted(),
        "local resources supply an omitted name"
    );
    for name in [
        "Widgets.example",
        "widgets..example",
        "-widgets.example",
        "widgets_.example",
    ] {
        rejects(name, &get, |api| api.service = service_options(name, true));
    }
    rejects("contradicts the resources", &get, |api| {
        api.service = service_options("other.example", true);
    });
    let two = get.clone().with(|api| {
        api.messages = vec![resource(
            "Gear",
            "widgets.example/Gear",
            &["gears/{gear}"],
            "gears",
        )];
        api.service = service_options("", true);
    });
    rejects("two resource prefixes and no name", &two, |api| {
        api.messages = vec![resource(
            "Gear",
            "gears.example/Gear",
            &["gears/{gear}"],
            "gears",
        )];
    });

    let handler = get.with(|api| {
        api.widget = child("Widget", &[field_def("name", 1, 9, &[])]);
        api.authz = handler_policy("self");
        api.service = service_options("", true);
    });
    rejects(
        "no resources, no name, and a requirement",
        &handler,
        |api| {
            api.authz = requirements(&[at_root("get")]);
        },
    );
}

#[test]
fn imported_methods_are_spelled_listed_and_declared_exactly_once() {
    type Entry = (&'static str, Option<Vec<u8>>, bool, bool);
    let imports = |entries: Vec<Entry>| {
        Api::get().with(|api| api.service = service_imported("widgets.example", &entries))
    };
    let policy = || Some(handler_policy("creator"));
    let get = "google.longrunning.Operations/GetOperation";
    let wait = "google.longrunning.Operations/WaitOperation";
    let valid = imports(vec![
        (get, policy(), true, false),
        (wait, None, false, true),
    ]);
    assert!(valid.accepted());
    let list: Vec<(&str, Vec<Entry>)> = vec![
        (
            "extra slash",
            vec![
                (
                    "google.longrunning.Operations/GetOperation/extra",
                    policy(),
                    false,
                    false,
                ),
                (wait, None, false, true),
            ],
        ),
        (
            "no rpc",
            vec![
                ("google.longrunning.Operations/", policy(), false, false),
                (wait, None, false, true),
            ],
        ),
        (
            "bad identifier",
            vec![
                (
                    "google.longrunning.Operations/Get-Operation",
                    policy(),
                    false,
                    false,
                ),
                (wait, None, false, true),
            ],
        ),
        (
            "undefined rpc",
            vec![
                (get, policy(), false, false),
                (wait, None, false, true),
                (
                    "google.longrunning.Operations/Nothing",
                    policy(),
                    false,
                    false,
                ),
            ],
        ),
        ("one rpc omitted", vec![(get, policy(), false, false)]),
        (
            "unimplemented with a policy",
            vec![(get, policy(), false, true), (wait, None, false, true)],
        ),
        (
            "unimplemented without side effects",
            vec![(get, None, true, true), (wait, None, false, true)],
        ),
        (
            "no form",
            vec![(get, None, false, false), (wait, None, false, true)],
        ),
        (
            "listed twice",
            vec![
                (get, policy(), false, false),
                (get, policy(), false, false),
                (wait, None, false, true),
            ],
        ),
        (
            "the standard form",
            vec![
                (get, Some(standard(&[])), false, false),
                (wait, None, false, true),
            ],
        ),
        (
            "an rpc of the service itself",
            vec![
                (get, policy(), false, false),
                (wait, None, false, true),
                ("etag.v1.WidgetService/GetWidget", policy(), false, false),
            ],
        ),
        (
            "a mutation without side effects",
            vec![
                (
                    get,
                    Some(requirements(&[requirement(
                        3,
                        "poke",
                        None,
                        None,
                        &[rec(4, &[])],
                    )])),
                    true,
                    false,
                ),
                (wait, None, false, true),
            ],
        ),
    ];
    for (label, entries) in list {
        assert!(!imports(entries).accepted(), "{label}: accepted");
    }
    rejects(
        "an Operation result without the Operations methods",
        &valid.with(|api| {
            api.rpc = "ImportWidget";
            api.output = ".google.longrunning.Operation";
            api.authz = requirements(&[get_requirement()]);
        }),
        |api| api.service = service_options("widgets.example", true),
    );
}

/// Sibling services of one API can share an import. Two entries for one RPC
/// have to say the same (§4.2).
#[test]
fn sibling_services_agree_on_the_methods_they_import() {
    type Entry = (&'static str, Option<Vec<u8>>, bool, bool);
    let service = |entries: Vec<Entry>| service_imported("widgets.example", &entries);
    let get = "google.longrunning.Operations/GetOperation";
    let wait = "google.longrunning.Operations/WaitOperation";
    let unimplemented = || (wait, None, false, true);
    let declared = |authz: Vec<u8>, quiet| (get, Some(authz), quiet, false);
    let look = |operation: &str| at_root(operation);
    let shared = [
        declared(handler_policy("creator"), false),
        declared(handler_policy("creator"), true),
        declared(requirements(&[look("look")]), false),
        declared(requirements(&[look("look"), look("stare")]), false),
        (get, None, false, true),
    ];
    for (index, entry) in shared.iter().enumerate() {
        let api = Api::get().with(|api| {
            api.service = service(vec![entry.clone(), unimplemented()]);
            api.siblings = vec![service(vec![entry.clone()])];
        });
        let catalog = api.interpret().expect("both say the same");
        let named = |rpc: &str| {
            let methods = catalog.methods().iter();
            methods.filter(|method| method.rpc() == rpc).count()
        };
        assert_eq!([named(get), named(wait)], [1, 1], "each is listed once");
        for (other, different) in shared.iter().enumerate() {
            if other != index {
                rejects("two entries that differ", &api, |api| {
                    api.siblings = vec![service(vec![different.clone()])];
                });
            }
        }
        rejects("another operation", &api, |api| {
            api.siblings = vec![service(vec![declared(
                requirements(&[look("glance")]),
                false,
            )])];
        });
    }

    // Together they have to list every RPC of the imported service.
    let split = Api::get().with(|api| {
        api.service = service(vec![declared(handler_policy("creator"), false)]);
        api.siblings = vec![service(vec![unimplemented()])];
    });
    rejects("an RPC that neither lists", &split, |api| {
        api.siblings = vec![service_options("widgets.example", false)];
    });
    rejects("an RPC that only another API lists", &split, |api| {
        let mut others = service_imported("gears.example", &[unimplemented()]);
        std::mem::swap(&mut api.siblings[0], &mut others);
    });
}

/// Services that share an API service name are interpreted together,
/// whatever their packages (§4.2).
#[test]
fn services_of_one_name_form_one_api_across_packages() {
    let gears = |type_name: &str, api_service: &str, plural: &str| {
        let gear = resource("Gear", type_name, &["gears/{gear}"], plural);
        let request = child(
            "GetGearRequest",
            &[reference("name", 1, &resource_reference(type_name))],
        );
        let rpc = rpc_def(
            "GetGear",
            ".gears.v1.GetGearRequest",
            ".gears.v1.Gear",
            &[rec(4, &method_options(standard(&[])))],
            &[],
        );
        let options = rec(3, &service_options(api_service, true));
        let service = service_def("GearService", &[options], &[rpc]);
        proto3_file(
            "gears.proto",
            "gears.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[rec(4, &gear), rec(4, &request), rec(6, &service)],
        )
    };
    let keys = |type_name: &str, api_service: &str| {
        let api = Api::get().with(|api| {
            api.files = vec![gears(type_name, api_service, "gears")];
        });
        let catalog = api.interpret().expect("a valid API");
        let keys = catalog.keys().iter();
        keys.map(|key| key.permission().key().to_owned())
            .collect::<Vec<_>>()
    };
    let both = ["widgets.get", "gears.get"];
    assert_eq!(keys("widgets.example/Gear", "widgets.example"), both);
    // Its resources supply the name that the other service leaves out.
    assert_eq!(keys("widgets.example/Gear", ""), both);
    assert_eq!(keys("gears.example/Gear", "gears.example"), both[..1]);
    assert_eq!(keys("gears.example/Gear", ""), both[..1]);

    let valid = Api::get().with(|api| api.files = vec![gears("widgets.example/Gear", "", "gears")]);
    rejects("two types of the API with one plural", &valid, |api| {
        api.files = vec![gears("widgets.example/Gear", "", "widgets")];
    });
}

#[test]
fn a_declaration_has_exactly_one_complete_form() {
    let get = Api::get();
    rejects("no form", &get, |api| api.authz = Vec::new());
    for (label, extra) in [
        ("standard and handler", handler_policy("x")),
        (
            "standard and requirements",
            requirements(&[get_requirement()]),
        ),
        ("standard and item_filter", item_filter("get")),
        ("standard and partial_success", partial_success(1)),
    ] {
        rejects(label, &get, |api| api.authz.extend(extra));
    }
    let handler = get.clone().with(|api| api.authz = handler_policy("x"));
    rejects("empty handler", &handler, |api| {
        api.authz = handler_policy("")
    });
    for (label, extra) in [
        ("handler and item_filter", item_filter("get")),
        ("handler and partial_success", partial_success(1)),
    ] {
        rejects(label, &handler, |api| api.authz.extend(extra));
    }
    rejects("an undeclared rpc of a required service", &get, |api| {
        // Field 51001 is the declaration. Another number leaves none.
        api.authz = Vec::new();
        api.options = vec![num(33, 0)];
    });
}

#[test]
fn the_standard_form_fits_only_the_aip_method_of_its_resource() {
    let get = Api::get();
    rejects("another package's response", &get, |api| {
        api.output = ".google.longrunning.Operation";
    });
    rejects("a noun that is not the resource", &get, |api| {
        api.rpc = "GetGadget";
    });
    rejects("server streaming", &get, |api| api.flags = vec![num(6, 1)]);
    rejects("client streaming", &get, |api| api.flags = vec![num(5, 1)]);
    rejects("a name of another type", &get, |api| {
        api.fields = vec![reference("name", 1, &resource_reference(TEAM_TYPE))];
    });

    let listed = child(
        "BatchGetWidgetsResponse",
        &[repeated_field_def(
            "widgets",
            1,
            11,
            &[of(".etag.v1.Widget")],
        )],
    );
    let names = repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]);
    let batch = get.with(|api| {
        api.rpc = "BatchGetWidgets";
        api.output = ".etag.v1.BatchGetWidgetsResponse";
        api.messages = vec![listed, child("GetWidgetRequest", &[name_request_field()])];
        api.fields = vec![parent_request_field(), names];
    });
    rejects("names in both forms", &batch, |api| {
        api.fields.push(repeated_field_def(
            "requests",
            3,
            11,
            &[of(".etag.v1.GetWidgetRequest")],
        ));
    });
    rejects("a parent that is the team itself", &batch, |api| {
        api.fields[0] = reference("parent", 1, &resource_reference(TEAM_TYPE));
    });
    rejects("a wildcard with no parent to apply to", &batch, |api| {
        api.authz = standard(&["team"]);
        api.fields.remove(0);
    });
    rejects("a batch returning an Operation", &batch, |api| {
        api.output = ".google.longrunning.Operation";
    });
    rejects("a partial BatchGet", &batch, |api| {
        api.authz = concat(&[
            requirements(&[requirement(1, "get", Some("names[]"), None, &[])]),
            partial_success(2),
        ]);
    });
}

/// `GetWidget` on `etag.v1` returning a `Widget` declared in `etag.v1`, or,
/// when `remote`, in `remote.v1`: a sibling package of the same API that
/// hosts a service, so its resource is in the API's roster.
fn get_returning_widget(remote: bool, authz: Vec<u8>) -> Result<Catalog, RegistrationError> {
    let mut files = base_files();
    let mut parts = Vec::new();
    let output = if remote {
        files.push(proto3_file(
            "remote.proto",
            "remote.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[
                rec(4, &widget_message()),
                rec(
                    6,
                    &service_def(
                        "Catalog",
                        &[rec(3, &service_options("widgets.example", false))],
                        &[],
                    ),
                ),
            ],
        ));
        ".remote.v1.Widget"
    } else {
        parts.push(rec(4, &widget_message()));
        ".etag.v1.Widget"
    };
    let method = rpc_def(
        "GetWidget",
        ".etag.v1.GetWidgetRequest",
        output,
        &[rec(4, &msg(&[rec(51001, &authz)]))],
        &[],
    );
    parts.push(rec(
        4,
        &message_def("GetWidgetRequest", &[name_request_field()], &[]),
    ));
    parts.push(rec(
        6,
        &service_def(
            "WidgetService",
            &[rec(3, &service_options("widgets.example", true))],
            &[method],
        ),
    ));
    let mut deps = vec!["authz/v1/annotations.proto", "google/api/resource.proto"];
    if remote {
        deps.push("remote.proto");
    }
    files.push(proto3_file("api.proto", "etag.v1", &deps, &parts));
    Catalog::interpret(&file_set(&files), SERVICE)
}

#[test]
fn a_standard_response_is_a_resource_of_the_services_own_package() {
    assert!(
        get_returning_widget(false, standard(&[])).is_ok(),
        "control: the Widget of this package interprets"
    );
    assert_eq!(
        get_returning_widget(true, standard(&[])).err(),
        Some(RegistrationError::InvalidMethodShape),
        "a sibling package's Widget is not this service's standard response"
    );
    let custom = get_returning_widget(true, requirements(&[get_requirement()]))
        .expect("an explicit method may return a sibling package's Widget");
    let method = custom
        .method("etag.v1.WidgetService/GetWidget")
        .expect("the declared method");
    assert!(
        method.address().is_none(),
        "a custom method binds no standard shape to a sibling package's Widget"
    );
}

fn concat(parts: &[Vec<u8>]) -> Vec<u8> {
    parts.concat()
}

/// AIP-233 to AIP-235 fix the synchronous batch shapes: a batch create or
/// update returns its resources in a repeated field, and a batch delete
/// returns Empty, or that field when it soft-deletes. A bare resource, or a
/// response without the field, is not a batch shape.
#[test]
fn synchronous_batch_responses_are_the_aip_shapes() {
    let bare = |api: &mut Api| api.output = ".etag.v1.Widget";
    rejects(
        "a batch update returning a bare resource",
        &batch_update(standard(&[])),
        bare,
    );
    let names = repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]);
    let delete = Api::get().with(|api| {
        api.rpc = "BatchDeleteWidgets";
        api.output = ".etag.v1.BatchDeleteWidgetsResponse";
        api.messages = vec![child(
            "BatchDeleteWidgetsResponse",
            &[repeated_field_def(
                "widgets",
                1,
                11,
                &[of(".etag.v1.Widget")],
            )],
        )];
        api.fields = vec![parent_request_field(), names];
    });
    rejects("a batch delete returning a bare resource", &delete, bare);
    rejects(
        "a batch delete response without the repeated field",
        &delete,
        |api| {
            api.messages = vec![child(
                "BatchDeleteWidgetsResponse",
                &[field_def("note", 1, 9, &[])],
            )];
        },
    );
}

#[test]
fn streaming_requests_carry_no_requirements() {
    let custom = Api::custom(&[get_requirement()]);
    assert!(
        custom
            .clone()
            .with(|api| api.flags = vec![num(6, 1)])
            .accepted(),
        "server streaming decides on its opening request"
    );
    rejects("client streaming", &custom, |api| {
        api.flags = vec![num(5, 1)];
    });
    rejects("bidirectional streaming", &custom, |api| {
        api.flags = vec![num(5, 1), num(6, 1)];
    });
}

/// `BatchUpdateWidgets` with both hoisted fields, in either form.
fn batch_update(authz: Vec<u8>) -> Api {
    let mask = |number| {
        field_def(
            "update_mask",
            number,
            11,
            &[of(".google.protobuf.FieldMask")],
        )
    };
    Api::get().with(|api| {
        api.rpc = "BatchUpdateWidgets";
        api.authz = authz;
        api.output = ".etag.v1.BatchUpdateWidgetsResponse";
        api.messages = vec![
            child(
                "BatchUpdateWidgetsResponse",
                &[repeated_field_def(
                    "widgets",
                    1,
                    11,
                    &[of(".etag.v1.Widget")],
                )],
            ),
            child(
                "UpdateWidgetRequest",
                &[
                    field_def("widget", 1, 11, &[of(".etag.v1.Widget")]),
                    mask(2),
                    field_def("allow_missing", 3, 8, &[]),
                ],
            ),
        ];
        api.fields = vec![
            repeated_field_def("requests", 1, 11, &[of(".etag.v1.UpdateWidgetRequest")]),
            mask(2),
            field_def("allow_missing", 3, 8, &[]),
        ];
    })
}

#[test]
fn hoisted_fields_match_the_child_request() {
    let explicit = requirements(&[requirement(
        3,
        "update",
        Some("requests[].widget.name"),
        None,
        &[],
    )]);
    for authz in [standard(&[]), explicit] {
        let batch = batch_update(authz);
        for (label, dropped) in [("update_mask", 2), ("allow_missing", 1)] {
            rejects(label, &batch, |api| {
                let mut fields = vec![
                    field_def("widget", 1, 11, &[of(".etag.v1.Widget")]),
                    field_def("update_mask", 2, 11, &[of(".google.protobuf.FieldMask")]),
                    field_def("allow_missing", 3, 8, &[]),
                ];
                fields.remove(if dropped == 2 { 1 } else { 2 });
                api.messages[1] = child("UpdateWidgetRequest", &fields);
            });
        }
    }

    let widget = || reference("target", 2, &resource_reference(TYPE));
    let flag = |number| field_def("loud", number, 8, &[]);
    let archive = Api::custom(&[
        requirement(3, "archive", Some("requests[].target"), None, &[]),
        requirement(
            3,
            "notify",
            Some("requests[].target"),
            None,
            &[str_field(6, "requests[].loud")],
        ),
    ])
    .with(|api| {
        api.messages = vec![child("Item", &[widget(), flag(3)])];
        api.fields = vec![
            repeated_field_def("requests", 1, 11, &[of(".etag.v1.Item")]),
            widget(),
            flag(3),
        ];
    });
    rejects("a hoisted target of another type", &archive, |api| {
        api.fields[1] = reference("target", 2, &resource_reference(TEAM_TYPE));
    });
    rejects("a hoisted condition that is a string", &archive, |api| {
        api.fields[2] = field_def("loud", 3, 9, &[]);
    });
}

#[test]
fn a_requirement_names_its_class_operation_and_target() {
    let custom = Api::custom(&[get_requirement()]);
    for (label, bad) in [
        ("no class", requirement(0, "get", Some("name"), None, &[])),
        (
            "unknown class",
            requirement(99, "get", Some("name"), None, &[]),
        ),
        ("no operation", requirement(1, "", Some("name"), None, &[])),
        ("capital", requirement(1, "Get", Some("name"), None, &[])),
        ("non-ASCII", requirement(1, "gét", Some("name"), None, &[])),
        (
            "contradicts the reference",
            requirement(1, "get", Some("name"), Some("widgets.example/Other"), &[]),
        ),
        (
            "missing field",
            requirement(1, "get", Some("nope"), None, &[]),
        ),
        (
            "parent_target beside service_root",
            requirement(1, "get", None, None, &[rec(4, &[]), num(9, 1)]),
        ),
    ] {
        rejects(label, &custom, |api| api.authz = requirements(&[bad]));
    }
    // A resource message's own name field supplies its type.
    let body = Api::custom(&[requirement(1, "get", Some("widget.name"), None, &[])]).with(|api| {
        api.fields = vec![field_def("widget", 1, 11, &[of(".etag.v1.Widget")])];
    });
    rejects("contradicts the resource message", &body, |api| {
        api.authz = requirements(&[requirement(
            1,
            "get",
            Some("widget.name"),
            Some("widgets.example/Other"),
            &[],
        )]);
    });
    rejects("no reference and no stated type", &custom, |api| {
        api.fields = vec![field_def("name", 1, 9, &[])];
    });
    rejects("a path that ends at a number", &custom, |api| {
        api.fields = vec![field_def("name", 1, 5, &[])];
    });
    rejects(
        "parent_target on a child_type",
        &Api::custom(&[requirement(1, "get", Some("parent"), None, &[])])
            .with(|api| api.fields = vec![parent_request_field()]),
        |api| {
            api.authz = requirements(&[requirement(1, "get", Some("parent"), None, &[num(9, 1)])]);
        },
    );
    // The reference of a default target has to agree with a stated type too,
    // and the type alone does not say which field names the resource.
    for (field, stated) in [
        (name_request_field(), Some(TYPE)),
        (parent_request_field(), Some(TYPE)),
    ] {
        let valid = Api::custom(&[requirement(1, "get", None, stated, &[])])
            .with(|api| api.fields = vec![field]);
        assert!(
            valid
                .clone()
                .with(|api| api.authz = requirements(&[requirement(1, "get", None, None, &[])]))
                .accepted(),
            "the reference supplies the type"
        );
        rejects("a default field of another type", &valid, |api| {
            let other = Some(TEAM_TYPE);
            api.messages = vec![resource("Team", TEAM_TYPE, &["teams/{team}"], "teams")];
            api.authz = requirements(&[requirement(1, "get", None, other, &[])]);
        });
        rejects("an undeclared type", &valid, |api| {
            let other = Some("widgets.example/Other");
            api.authz = requirements(&[requirement(1, "get", None, other, &[])]);
        });
        rejects("no field that names a resource", &valid, |api| {
            api.fields = vec![field_def("note", 1, 9, &[])];
        });
    }
    let carried = Api::custom(&[requirement(1, "get", None, Some(TYPE), &[])]).with(|api| {
        api.fields = vec![field_def("widget", 1, 11, &[of(".etag.v1.Widget")])];
        api.messages = vec![resource("Team", TEAM_TYPE, &["teams/{team}"], "teams")];
    });
    rejects("a default resource of another type", &carried, |api| {
        api.authz = requirements(&[requirement(1, "get", None, Some(TEAM_TYPE), &[])]);
    });
    let unannotated = Api::custom(&[requirement(1, "get", None, Some(TYPE), &[])])
        .with(|api| api.fields = vec![field_def("name", 1, 9, &[])]);
    rejects("a default field with no type at all", &unannotated, |api| {
        api.authz = requirements(&[requirement(1, "get", None, None, &[])]);
    });
    let nested =
        Api::custom(&[requirement(1, "get", Some("outer[].name"), None, &[])]).with(|api| {
            api.messages = vec![
                child(
                    "Outer",
                    &[
                        name_request_field(),
                        repeated_field_def("inner", 2, 11, &[of(".etag.v1.Inner")]),
                    ],
                ),
                child("Inner", &[name_request_field()]),
            ];
            api.fields = vec![repeated_field_def("outer", 1, 11, &[of(".etag.v1.Outer")])];
        });
    rejects("two repeated fields", &nested, |api| {
        api.authz = requirements(&[requirement(
            1,
            "get",
            Some("outer[].inner[].name"),
            None,
            &[],
        )]);
    });
}

#[test]
fn plurals_and_keys_are_well_formed_and_never_collide() {
    let get = Api::get();
    for plural in ["Widgets", "wid-gets", "service", ""] {
        rejects(plural, &get, |api| {
            api.widget = resource("Widget", TYPE, &[PATTERN], plural);
        });
    }
    let two = get.with(|api| {
        api.messages = vec![resource(
            "Gear",
            "widgets.example/Gear",
            &["gears/{gear}"],
            "gears",
        )];
    });
    rejects("one plural twice", &two, |api| {
        api.messages = vec![resource(
            "Gear",
            "widgets.example/Gear",
            &["gears/{gear}"],
            "widgets",
        )];
    });

    let pair = Api::custom(&[get_requirement(), at_root("observe")]);
    rejects("one key with two classes", &pair, |api| {
        api.authz = requirements(&[
            get_requirement(),
            requirement(3, "get", Some("name"), None, &[]),
        ]);
    });
    rejects("one key, explicit and not", &pair, |api| {
        api.authz = requirements(&[
            get_requirement(),
            requirement(1, "get", Some("name"), None, &[num(7, 1)]),
        ]);
    });
}

#[test]
fn wildcards_name_a_parent_id_of_a_read() {
    let wild = |names: &[&str]| standard(names);
    let get = Api::get().with(|api| api.authz = wild(&["team"]));
    rejects("an unknown variable", &get, |api| {
        api.authz = wild(&["planet"])
    });
    rejects("the resource's own ID", &get, |api| {
        api.authz = wild(&["widget"]);
    });
    let custom = |class, target: Option<&str>, extra: &[Vec<u8>]| {
        let mut parts = vec![str_field(8, "team")];
        parts.extend_from_slice(extra);
        requirements(&[requirement(class, "scan", target, None, &parts)])
    };
    let scan = Api::custom(&[]).with(|api| {
        api.authz = custom(1, Some("name"), &[]);
        api.fields.push(repeated_field_def(
            "names",
            2,
            9,
            &[rec(8, &resource_reference(TYPE))],
        ));
    });
    rejects("a write", &scan, |api| {
        api.authz = custom(3, Some("name"), &[])
    });
    rejects("the root", &scan, |api| {
        api.authz = custom(1, None, &[rec(4, &[])]);
    });
    rejects("a per-item target", &scan, |api| {
        api.authz = custom(1, Some("names[]"), &[]);
    });
    let delete = Api::get().with(|api| api.rpc = "DeleteWidget");
    rejects("a standard Delete", &delete, |api| {
        api.authz = wild(&["team"])
    });
}

#[test]
fn an_item_filter_belongs_to_a_custom_collection_read() {
    let search = |first: Vec<u8>, filter: &str| {
        concat(&[
            requirements(&[
                first,
                requirement(1, "get", Some("sample"), None, &[]),
                requirement(3, "touch", Some("sample"), None, &[]),
            ]),
            item_filter(filter),
        ])
    };
    let parent = || requirement(1, "search", Some("parent"), None, &[]);
    let valid = Api::custom(&[]).with(|api| {
        api.rpc = "SearchWidgets";
        api.authz = search(parent(), "get");
        api.output = ".etag.v1.ListWidgetsResponse";
        api.messages = vec![child(
            "ListWidgetsResponse",
            &[repeated_field_def(
                "widgets",
                1,
                11,
                &[of(".etag.v1.Widget")],
            )],
        )];
        api.fields = vec![
            parent_request_field(),
            reference("sample", 2, &resource_reference(TYPE)),
        ];
    });
    rejects("a List", &valid, |api| api.rpc = "ListWidgets");
    rejects("a first requirement on one resource", &valid, |api| {
        api.authz = search(requirement(1, "search", Some("sample"), None, &[]), "get");
    });
    // At the root, the type searched for has to be stated. The service's own
    // type has a permission of that name here, but no items to check it on.
    let at_root = |operation, ty| requirement(1, operation, None, ty, &[rec(4, &[])]);
    let rooted = valid.clone().with(|api| {
        api.authz = search(at_root("search", Some(TYPE)), "get");
    });
    rejects("a filter on the service's own type", &rooted, |api| {
        let own = [at_root("search", None), at_root("get", None)];
        api.authz = concat(&[requirements(&own), item_filter("get")]);
    });
    // The parent of a named resource is a parent too.
    let siblings = requirement(1, "search", Some("sample"), None, &[num(9, 1)]);
    let siblings = valid
        .clone()
        .with(|api| api.authz = search(siblings, "get"));
    rejects(
        "a first requirement that loses its parent target",
        &siblings,
        |api| {
            api.authz = search(requirement(1, "search", Some("sample"), None, &[]), "get");
        },
    );
    // A list of named resources is a batch (AIP-231), not a collection.
    let items = requirements(&[parent(), requirement(1, "get", Some("names[]"), None, &[])]);
    let named = valid.clone().with(|api| {
        api.authz = items.clone();
        api.fields.push(repeated_field_def(
            "names",
            3,
            9,
            &[rec(8, &resource_reference(TYPE))],
        ));
    });
    rejects("a requirement on each named item", &named, |api| {
        api.authz = concat(&[items, item_filter("get")]);
    });
    rejects("an undeclared operation", &valid, |api| {
        api.authz = search(parent(), "nothing");
    });
    rejects("an operation that writes", &valid, |api| {
        api.authz = search(parent(), "touch");
    });
    // §4.2: each returned item must pass, and only a parent can pass these.
    rejects("an operation checked only on parents", &valid, |api| {
        api.authz = search(parent(), "search");
    });
    rejects("an operation checked only at the root", &rooted, |api| {
        let both = [at_root("search", Some(TYPE)), at_root("get", Some(TYPE))];
        api.authz = concat(&[requirements(&both), item_filter("get")]);
    });
}

#[test]
fn patterns_bind_every_name_at_most_once() {
    let get = Api::get();
    for (label, pattern) in [
        ("a fixed ID", "configs/default/widgets/{widget}"),
        ("two variables in a segment", "widgets/{a}_{b}"),
        ("a repeated variable", "companies/{x}/widgets/{x}"),
        ("a bare wildcard", "*"),
        ("an empty segment", "companies//widgets/{widget}"),
    ] {
        rejects(label, &get, |api| {
            api.widget = resource("Widget", TYPE, &[pattern], "widgets");
        });
    }
    let two = get.clone().with(|api| {
        api.widget = resource("Widget", TYPE, &[PATTERN, "widgets/{widget}"], "widgets");
    });
    rejects("two patterns for one name", &two, |api| {
        api.widget = resource(
            "Widget",
            TYPE,
            &["widgets/{widget}", "widgets/{other}"],
            "widgets",
        );
    });
    let settings = get.with(|api| {
        api.messages = vec![resource(
            "Settings",
            "widgets.example/Settings",
            &["companies/{company}/settings"],
            "settings",
        )];
    });
    rejects("a singleton that is also a collection", &settings, |api| {
        api.messages.push(resource(
            "Setting",
            "widgets.example/Setting",
            &["companies/{parent}/settings/{setting}"],
            "settingItems",
        ));
    });
}

#[test]
fn partial_success_needs_one_list_of_separate_items() {
    let item = |field: &str, operation: &str| requirement(4, operation, Some(field), None, &[]);
    let names = |name: &str, number| {
        repeated_field_def(name, number, 9, &[rec(8, &resource_reference(TYPE))])
    };
    let partial = |list: &[Vec<u8>], mode| concat(&[requirements(list), partial_success(mode)]);
    let valid = Api::custom(&[]).with(|api| {
        api.rpc = "PurgeWidgets";
        api.authz = partial(&[item("names[]", "purge")], 2);
        api.output = ".google.longrunning.Operation";
        api.fields = vec![
            names("names", 1),
            names("others", 2),
            name_request_field_at(3),
        ];
        api.service = service_imported(
            "widgets.example",
            &[
                (
                    "google.longrunning.Operations/GetOperation",
                    Some(handler_policy("creator")),
                    false,
                    false,
                ),
                (
                    "google.longrunning.Operations/WaitOperation",
                    None,
                    false,
                    true,
                ),
            ],
        );
    });
    rejects("a singular method", &valid, |api| {
        api.authz = partial(&[item("name", "purge")], 2);
    });
    rejects("even when it asks for none", &valid, |api| {
        api.authz = partial(&[item("name", "purge")], 1);
    });
    rejects("streaming", &valid, |api| api.flags = vec![num(6, 1)]);
    rejects("a synchronous batch", &valid, |api| {
        api.output = ".etag.v1.Widget";
    });
    rejects("two repeated fields", &valid, |api| {
        api.authz = partial(&[item("names[]", "purge"), item("others[]", "drop")], 2);
    });
    rejects("a request that cannot choose", &valid, |api| {
        api.authz = partial(&[item("names[]", "purge")], 3);
    });
    rejects("an undefined mode", &valid, |api| {
        api.authz = partial(&[item("names[]", "purge")], 4);
    });

    // No target identifies the item list. A unique message field can
    // supply it, but declaration order cannot choose between two lists.
    let request = |name, number| repeated_field_def(name, number, 11, &[of(".etag.v1.Item")]);
    let inferred = valid.clone().with(|api| {
        api.authz = partial(&[requirement(4, "purge", None, None, &[rec(4, &[])])], 3);
        api.messages = vec![child("Item", &[name_request_field()])];
        api.fields = vec![
            request("requests", 1),
            field_def("return_partial_success", 2, 8, &[]),
        ];
    });
    rejects(
        "ambiguous item indices without a per-item permission",
        &inferred,
        |api| {
            api.fields.push(request("others", 3));
        },
    );
    rejects("empty field before []", &valid, |api| {
        api.authz = partial(&[item("names.[]", "purge")], 2);
    });
}

fn name_request_field_at(number: u64) -> Vec<u8> {
    reference("name", number, &resource_reference(TYPE))
}

#[test]
fn a_method_without_side_effects_requires_no_mutation() {
    let quiet = Api::custom(&[requirement(1, "look", Some("name"), None, &[])])
        .with(|api| api.options = vec![num(34, 1)]);
    for class in [2, 3, 4, 6] {
        rejects("a mutating class", &quiet, |api| {
            api.authz = requirements(&[requirement(class, "look", Some("name"), None, &[])]);
        });
    }
    let delete = Api::get().with(|api| api.rpc = "DeleteWidget");
    rejects("a standard mutation", &delete, |api| {
        api.options = vec![num(34, 1)];
    });
}

#[test]
fn conditions_are_bool_fields_that_can_be_evaluated() {
    let when = |field: &str, target: &str| {
        requirement(1, "peek", Some(target), None, &[str_field(6, field)])
    };
    let valid = Api::custom(&[get_requirement(), when("loud", "name")]).with(|api| {
        api.fields = vec![
            name_request_field(),
            field_def("loud", 2, 8, &[]),
            field_def("note", 3, 9, &[]),
            repeated_field_def("items", 4, 11, &[of(".etag.v1.Item")]),
            repeated_field_def("others", 5, 11, &[of(".etag.v1.Item")]),
        ];
        api.messages = vec![child(
            "Item",
            &[name_request_field(), field_def("loud", 2, 8, &[])],
        )];
    });
    for (label, list) in [
        ("every requirement conditional", vec![when("loud", "name")]),
        ("a string", vec![get_requirement(), when("note", "name")]),
        (
            "no such field",
            vec![get_requirement(), when("nope", "name")],
        ),
        (
            "items the target does not expand",
            vec![get_requirement(), when("items[].loud", "name")],
        ),
        (
            "items of another field",
            vec![get_requirement(), when("others[].loud", "items[].name")],
        ),
    ] {
        rejects(label, &valid, |api| api.authz = requirements(&list));
    }
    assert!(
        valid
            .with(|api| {
                api.authz =
                    requirements(&[get_requirement(), when("items[].loud", "items[].name")]);
            })
            .accepted()
    );
}
