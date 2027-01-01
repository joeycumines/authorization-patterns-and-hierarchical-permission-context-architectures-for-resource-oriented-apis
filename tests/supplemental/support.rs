//! Shared builders and fixture helpers for the supplemental tests.
//!
//! These tests exercise the public Rust API end to end. They are not the
//! source of truth: `src/` is the executable specification and `proof/`
//! checks its laws. This module only makes hand-built inputs concise.

use authz::client::{Client, Retention};
use authz::context::{
    Context, Group, KeySet, Profile, Projection, Query, Response, Scope, Snapshot, Stamp,
};
use authz::descriptor::{AccessClass, Catalog};
use authz::freshness::{Source, Timestamp};
use authz::policy::{Ceiling, ErrorPolicy, Facts, Grant, Limit, ResourceType, Selection, Selector};
use authz::policy::{Policy, Role};
use authz::request::{EncodedCall, Encoding};
use authz::server::{Caller, Handlers, Observation, Presence, Server};
use authz::{Name, Pattern};

pub const GET_PB: &[u8] = include_bytes!("../fixtures/get.pb");
pub const WIDGETS_PB: &[u8] = include_bytes!("../fixtures/widgets.pb");
pub const EDITION_PB: &[u8] = include_bytes!("../fixtures/edition.pb");
pub const SUITE_PB: &[u8] = include_bytes!("../fixtures/suite.pb");

pub const SERVICE: &str = "widgets.v1.WidgetService";
pub const SUITE_SERVICE: &str = "suite.v1.WidgetService";
pub const DOMAIN: &str = "widgets.example";
pub const TYPE: &str = "widgets.example/Widget";

pub const GET: &str = "widgets.v1.WidgetService/GetWidget";
pub const LIST: &str = "widgets.v1.WidgetService/ListWidgets";
pub const SUITE_GET: &str = "suite.v1.WidgetService/GetWidget";
pub const SUITE_LIST: &str = "suite.v1.WidgetService/ListWidgets";
pub const SUITE_CREATE: &str = "suite.v1.WidgetService/CreateWidget";
pub const SUITE_UPDATE: &str = "suite.v1.WidgetService/UpdateWidget";
pub const SUITE_INSPECT: &str = "suite.v1.WidgetService/InspectWidget";
pub const SUITE_SEARCH: &str = "suite.v1.WidgetService/SearchWidgets";
pub const SUITE_BATCH_GET: &str = "suite.v1.WidgetService/BatchGetWidgets";
pub const SUITE_BATCH_UPDATE: &str = "suite.v1.WidgetService/BatchUpdateWidgets";

pub const TEAM: &str = "companies/A/teams/B";
pub const CHILD: &str = "companies/A/teams/B/widgets/w1";
pub const OTHER: &str = "companies/A/teams/B2/widgets/w1";

pub fn text(value: &str) -> String {
    String::from(value)
}

pub fn nm(value: &str) -> Name {
    Name::parse(value).expect("test name must be valid")
}

pub fn pattern(parts: &[&str]) -> Pattern {
    Pattern::parse(&parts.join("/")).unwrap()
}

pub fn ts(seconds: i64, nanos: u32) -> Timestamp {
    Timestamp::new(seconds, nanos).expect("valid timestamp")
}

pub fn catalog(bytes: &[u8], service: &str) -> Catalog {
    Catalog::interpret(bytes, service).expect("fixture descriptors must interpret")
}

pub fn get_catalog() -> Catalog {
    catalog(GET_PB, SERVICE)
}

pub fn widgets_catalog() -> Catalog {
    catalog(WIDGETS_PB, SERVICE)
}

pub fn edition_catalog() -> Catalog {
    catalog(EDITION_PB, "wire.v1.WidgetService")
}

pub fn suite_catalog() -> Catalog {
    catalog(SUITE_PB, SUITE_SERVICE)
}

pub fn caller() -> Caller {
    Caller::new(authz::server::CallerIdentity {
        subject: "alice",
        subject_context_id: "alice/session-1",
    })
    .unwrap()
}

pub fn class_selector(class: AccessClass) -> Selector {
    Selector::class(TYPE, class)
}

pub fn read_selector() -> Selector {
    class_selector(AccessClass::Read)
}

pub fn operation_selector(operation: &str) -> Selector {
    Selector::operation(TYPE, operation)
}

pub fn permit(scope: Name, selectors: Vec<Selector>) -> Grant {
    Grant::permit(scope, Selection::Selectors(selectors))
}

pub fn forbid(scope: Name, selectors: Vec<Selector>) -> Grant {
    Grant::forbid(scope, Selection::Selectors(selectors))
}

pub fn role_viewer() -> Role {
    Role::new("viewer", vec![read_selector()])
}

pub fn viewer_policy(scope: Name) -> Policy {
    let mut policy = Policy::new();
    policy.roles.push(role_viewer());
    policy.assign_subject(
        "alice",
        Grant::permit(scope, Selection::Roles(vec![text("viewer")])),
    );
    policy
}
pub fn server_with(catalog: Catalog, policy: Policy) -> Server {
    let store = authz::store::Store::new(catalog, policy, Projection::Direct).unwrap();
    Server::register(store, suite_handlers(), ErrorPolicy::FailClosed)
        .expect("Direct server registration")
}

pub fn suite_handlers() -> Handlers {
    let mut handlers = Handlers::none();
    handlers.item_filters.push(SUITE_SEARCH.into());
    handlers.predicates.push("owner".into());
    handlers
}

pub fn indexed_server_with(catalog: Catalog, policy: Policy, errors: ErrorPolicy) -> Server {
    authz::store::Store::new(
        catalog,
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, suite_handlers(), errors))
    .expect("indexed server registration")
}
pub fn read_only_ceiling() -> Ceiling {
    Ceiling::Restricted(vec![Limit {
        resource: ResourceType::Exact(text(TYPE)),
        class: AccessClass::Read,
    }])
}
pub fn observation(name: &Name, revision: &str, row: Presence) -> Observation {
    Observation {
        name: name.clone(),
        revision: text(revision),
        row,
    }
}

pub fn member() -> Presence {
    Presence::Member(Facts::unknown())
}

/// Goes on with a call for as long as it only asks whether rows exist, and says
/// that they do, except for those that are missing.
pub fn with_rows(
    step: Result<authz::server::Step, authz::server::Status>,
    missing: &[&str],
) -> Result<authz::server::Step, authz::server::Status> {
    use authz::server::{Evidence, Obligation, Step};
    match step? {
        Step::Pending(pending) => {
            let name = match pending.obligation() {
                Obligation::Read(demand)
                    if demand.predicates().is_empty() && demand.evaluations().is_empty() =>
                {
                    demand.target().clone()
                }
                _ => return Ok(Step::Pending(pending)),
            };
            let row = if missing.contains(&name.as_str()) {
                Presence::Absent
            } else {
                member()
            };
            let row = observation(&name, pending.revision(), row);
            with_rows(pending.resume(Evidence::Row(row)), missing)
        }
        ready => Ok(ready),
    }
}

pub fn row_demand(pending: &authz::server::Pending) -> &authz::server::Demand {
    let authz::server::Obligation::Read(demand) = pending.obligation() else {
        panic!("expected a row demand")
    };
    demand
}

// ------------------------------------------------------------------ wire

pub fn varint(mut value: u64) -> Vec<u8> {
    let mut out = Vec::new();
    while value >= 0x80 {
        out.push((value as u8) | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
    out
}

pub fn tag(number: u32, wire_type: u8) -> Vec<u8> {
    varint(((number as u64) << 3) | wire_type as u64)
}

pub fn int_field(number: u32, value: u64) -> Vec<u8> {
    let mut out = tag(number, 0);
    out.extend(varint(value));
    out
}

pub fn bytes_field(number: u32, value: &[u8]) -> Vec<u8> {
    let mut out = tag(number, 2);
    out.extend(varint(value.len() as u64));
    out.extend_from_slice(value);
    out
}

pub fn message_field(number: u32, value: &[u8]) -> Vec<u8> {
    bytes_field(number, value)
}

pub fn concat(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for part in parts {
        out.extend_from_slice(part);
    }
    out
}

pub fn wire_group(number: u32, body: &[u8]) -> Vec<u8> {
    let mut out = tag(number, 3);
    out.extend_from_slice(body);
    out.extend(tag(number, 4));
    out
}

pub fn fixed32_field(number: u32, value: u32) -> Vec<u8> {
    let mut out = tag(number, 5);
    out.extend_from_slice(&value.to_le_bytes());
    out
}

pub fn fixed64_field(number: u32, value: u64) -> Vec<u8> {
    let mut out = tag(number, 1);
    out.extend_from_slice(&value.to_le_bytes());
    out
}
pub fn get_call_bytes(target: &str) -> Vec<u8> {
    bytes_field(1, target.as_bytes())
}

pub fn call(rpc: &str, protobuf_body: Vec<u8>) -> EncodedCall {
    EncodedCall {
        rpc: (rpc).into(),
        encoding: Encoding::Protobuf,
        body: protobuf_body,
    }
}

pub fn json_call(rpc: &str, json: &str) -> EncodedCall {
    EncodedCall {
        rpc: (rpc).into(),
        encoding: Encoding::ProtoJson,
        body: json.as_bytes().to_vec(),
    }
}

pub fn get_call(target: &str) -> EncodedCall {
    call(GET, get_call_bytes(target))
}
pub fn suite_get_call_bytes(target: &str) -> Vec<u8> {
    bytes_field(1, target.as_bytes())
}

pub fn suite_get_call(target: &str) -> EncodedCall {
    call(SUITE_GET, suite_get_call_bytes(target))
}

pub fn field_mask(paths: &[&str]) -> Vec<u8> {
    let mut parts = Vec::new();
    for path in paths {
        parts.push(bytes_field(1, path.as_bytes()));
    }
    concat(&parts)
}

pub fn update_body(
    widget_name: &str,
    extra_widget: &[Vec<u8>],
    mask: Option<&[&str]>,
    allow_missing: bool,
) -> Vec<u8> {
    let mut widget_fields = vec![bytes_field(1, widget_name.as_bytes())];
    widget_fields.extend(extra_widget.iter().cloned());
    let mut out = message_field(1, &concat(&widget_fields));
    if let Some(paths) = mask {
        out.extend(message_field(2, &field_mask(paths)));
    }
    if allow_missing {
        out.extend(int_field(3, 1));
    }
    out
}

pub fn suite_update_binary(
    widget_name: &str,
    allow_missing: bool,
    extra_widget: &[Vec<u8>],
) -> Vec<u8> {
    update_body(widget_name, extra_widget, None, allow_missing)
}

pub fn batch_update_body(items: &[Vec<u8>], mask: Option<&[&str]>, allow_missing: bool) -> Vec<u8> {
    let mut parts = Vec::new();
    for item in items {
        parts.push(message_field(1, item));
    }
    if let Some(paths) = mask {
        parts.push(message_field(2, &field_mask(paths)));
    }
    if allow_missing {
        parts.push(int_field(3, 1));
    }
    concat(&parts)
}

pub fn batch_get_body(names: &[&str]) -> Vec<u8> {
    let mut parts = Vec::new();
    for name in names {
        let item = bytes_field(1, name.as_bytes());
        parts.push(message_field(1, &item));
    }
    concat(&parts)
}

pub fn map_entry(key: &str, value: &[u8]) -> Vec<u8> {
    concat(&[bytes_field(1, key.as_bytes()), message_field(2, value)])
}

// --------------------------------------------------------------- responses

pub fn stamp(subject: &str, token: &str, etag: &str, expires: i64) -> Stamp {
    Stamp {
        service: text(DOMAIN),
        descriptor_etag: text(etag),
        subject: text(subject),
        token: text(token),
        expires: ts(expires, 0),
    }
}

pub fn context(anchor: &Name, claims: Vec<Group>) -> Context {
    Context {
        anchor: anchor.clone(),
        requested_anchors: vec![anchor.clone()],
        claims,
        descendants_omitted: false,
    }
}

pub fn group(scope: Scope, key_set: i32, kind: authz::context::Kind, holes: Vec<Scope>) -> Group {
    Group {
        scope,
        key_set,
        kind,
        holes,
    }
}

pub fn response(
    stamp: Stamp,
    profile: Profile,
    key_sets: Vec<KeySet>,
    contexts: Vec<Context>,
) -> Response {
    Response {
        stamp,
        profile,
        key_sets,
        contexts,
        discarded: 0,
    }
}

pub fn base_response() -> Response {
    response(
        stamp("alice", "v1:auth:1:1", "\"etag\"", 2_000_000_000),
        Profile::ScopedClaims,
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        }],
        vec![context(
            &nm(TEAM),
            vec![group(
                Scope::Resource(nm(TEAM)),
                1,
                authz::context::Kind::Allow,
                vec![],
            )],
        )],
    )
}

// --------------------------------------------------------------- gateway

pub fn gateway_pairs(items: &[(&str, &str)]) -> Vec<(String, String)> {
    items
        .iter()
        .map(|(left, right)| (text(left), text(right)))
        .collect()
}

// ----------------------------------------------------------- descriptor DSL

/// A tiny protobuf wire builder for descriptor sets in tests.
///
/// The consolidated `suite.pb` fixture supplies the ordinary valid API. This
/// module synthesizes small valid/invalid descriptor sets from the normative
/// rules without copying opaque binary fixtures from earlier worktrees.
pub mod desc {
    use super::*;

    pub fn rec(number: u32, payload: &[u8]) -> Vec<u8> {
        bytes_field(number, payload)
    }

    pub fn num(number: u32, value: u64) -> Vec<u8> {
        int_field(number, value)
    }

    pub fn str_field(number: u32, value: &str) -> Vec<u8> {
        bytes_field(number, value.as_bytes())
    }

    pub fn msg(parts: &[Vec<u8>]) -> Vec<u8> {
        concat(parts)
    }

    pub fn proto_file(name: &str, package: &str, deps: &[&str], children: &[Vec<u8>]) -> Vec<u8> {
        let mut parts = vec![str_field(1, name), str_field(2, package)];
        for dep in deps {
            parts.push(str_field(3, dep));
        }
        parts.extend(children.iter().cloned());
        parts.push(str_field(12, "proto3"));
        msg(&parts)
    }

    pub fn proto3_file(name: &str, package: &str, deps: &[&str], children: &[Vec<u8>]) -> Vec<u8> {
        proto_file(name, package, deps, children)
    }

    pub fn metadata_file() -> Vec<u8> {
        let names = [
            "FileDescriptorSet",
            "FileDescriptorProto",
            "DescriptorProto",
            "FieldDescriptorProto",
            "FeatureSet",
            "FileOptions",
            "MessageOptions",
            "FieldOptions",
            "OneofOptions",
            "EnumOptions",
            "EnumValueOptions",
            "ServiceOptions",
            "MethodOptions",
            "ExtensionRangeOptions",
        ];
        let messages: Vec<Vec<u8>> = names
            .iter()
            .map(|name| msg(&[str_field(1, name)]))
            .collect();
        let mut parts = vec![
            str_field(1, "google/protobuf/descriptor.proto"),
            str_field(2, "google.protobuf"),
        ];
        for message in messages {
            parts.push(rec(4, &message));
        }
        parts.push(str_field(12, "proto3"));
        msg(&parts)
    }

    pub fn field_def(name: &str, number: u64, kind: u64, extras: &[Vec<u8>]) -> Vec<u8> {
        let mut parts = vec![str_field(1, name), num(3, number), num(4, 1), num(5, kind)];
        parts.extend(extras.iter().cloned());
        msg(&parts)
    }

    pub fn repeated_field_def(name: &str, number: u64, kind: u64, extras: &[Vec<u8>]) -> Vec<u8> {
        let mut parts = vec![str_field(1, name), num(3, number), num(4, 3), num(5, kind)];
        parts.extend(extras.iter().cloned());
        msg(&parts)
    }

    pub fn message_def(name: &str, fields: &[Vec<u8>], extras: &[Vec<u8>]) -> Vec<u8> {
        let mut parts = vec![str_field(1, name)];
        for field in fields {
            parts.push(rec(2, field));
        }
        parts.extend(extras.iter().cloned());
        msg(&parts)
    }

    pub fn extension_def(name: &str, target: &str, number: u64, type_name: &str) -> Vec<u8> {
        msg(&[
            str_field(1, name),
            str_field(2, target),
            num(3, number),
            num(4, 1),
            num(5, 11),
            str_field(6, type_name),
        ])
    }

    pub fn resource_options(type_name: &str, pattern: &str, plural: &str) -> Vec<u8> {
        rec(
            1053,
            &msg(&[
                str_field(1, type_name),
                str_field(2, pattern),
                str_field(5, plural),
            ]),
        )
    }

    pub fn resource_reference(type_name: &str) -> Vec<u8> {
        rec(1055, &msg(&[str_field(1, type_name)]))
    }

    pub fn child_reference(type_name: &str) -> Vec<u8> {
        rec(1055, &msg(&[str_field(2, type_name)]))
    }

    pub fn field_authz(class: u64, operation: &str) -> Vec<u8> {
        rec(51003, &msg(&[num(1, class), str_field(2, operation)]))
    }

    pub fn service_options(api: &str, required: bool) -> Vec<u8> {
        let mut parts = Vec::new();
        if !api.is_empty() {
            parts.push(str_field(1, api));
        }
        if required {
            parts.push(num(2, 1));
        }
        rec(51002, &msg(&parts))
    }

    pub fn service_imported(api: &str, entries: &[(&str, Option<Vec<u8>>, bool, bool)]) -> Vec<u8> {
        let mut parts = Vec::new();
        if !api.is_empty() {
            parts.push(str_field(1, api));
        }
        parts.push(num(2, 1));
        for (method, authz, no_side_effects, unimplemented) in entries {
            let mut entry = vec![str_field(1, method)];
            if let Some(authz) = authz {
                entry.push(rec(2, authz));
            }
            if *no_side_effects {
                entry.push(num(3, 1));
            }
            if *unimplemented {
                entry.push(num(4, 1));
            }
            parts.push(rec(3, &msg(&entry)));
        }
        rec(51002, &msg(&parts))
    }

    pub fn method_options(authz: Vec<u8>) -> Vec<u8> {
        rec(51001, &authz)
    }

    pub fn standard(wildcards: &[&str]) -> Vec<u8> {
        let mut parts = Vec::new();
        for variable in wildcards {
            parts.push(str_field(1, variable));
        }
        msg(&[rec(1, &msg(&parts))])
    }

    pub fn handler_policy(name: &str) -> Vec<u8> {
        msg(&[str_field(2, name)])
    }

    pub fn requirement(
        class: u64,
        operation: &str,
        target_field: Option<&str>,
        resource_type: Option<&str>,
        extra: &[Vec<u8>],
    ) -> Vec<u8> {
        let mut parts = vec![num(1, class), str_field(2, operation)];
        if let Some(field) = target_field {
            parts.push(str_field(3, field));
        }
        if let Some(ty) = resource_type {
            parts.push(str_field(5, ty));
        }
        parts.extend(extra.iter().cloned());
        msg(&parts)
    }

    pub fn requirements(requirements: &[Vec<u8>]) -> Vec<u8> {
        let mut parts = Vec::new();
        for requirement in requirements {
            parts.push(rec(3, requirement));
        }
        msg(&parts)
    }

    pub fn item_filter(name: &str) -> Vec<u8> {
        msg(&[str_field(4, name)])
    }

    pub fn partial_success(value: u64) -> Vec<u8> {
        msg(&[num(5, value)])
    }

    pub fn rpc_def(
        name: &str,
        input: &str,
        output: &str,
        options: &[Vec<u8>],
        extras: &[Vec<u8>],
    ) -> Vec<u8> {
        let mut parts = vec![
            str_field(1, name),
            str_field(2, input),
            str_field(3, output),
        ];
        parts.extend(options.iter().cloned());
        parts.extend(extras.iter().cloned());
        msg(&parts)
    }

    pub fn service_def(name: &str, options: &[Vec<u8>], methods: &[Vec<u8>]) -> Vec<u8> {
        let mut parts = vec![str_field(1, name)];
        for method in methods {
            parts.push(rec(2, method));
        }
        parts.extend(options.iter().cloned());
        msg(&parts)
    }

    pub fn resource_proto() -> Vec<u8> {
        let descriptor = message_def(
            "ResourceDescriptor",
            &[
                field_def("type", 1, 9, &[]),
                repeated_field_def("pattern", 2, 9, &[]),
                field_def("name_field", 3, 9, &[]),
                field_def("plural", 5, 9, &[]),
                field_def("singular", 6, 9, &[]),
            ],
            &[],
        );
        let reference = message_def(
            "ResourceReference",
            &[
                field_def("type", 1, 9, &[]),
                field_def("child_type", 2, 9, &[]),
            ],
            &[],
        );
        let mut parts = vec![
            str_field(1, "google/api/resource.proto"),
            str_field(2, "google.api"),
            str_field(12, "proto3"),
        ];
        parts.push(rec(4, &descriptor));
        parts.push(rec(4, &reference));
        parts.push(rec(
            7,
            &extension_def(
                "resource",
                "google.protobuf.MessageOptions",
                1053,
                ".google.api.ResourceDescriptor",
            ),
        ));
        parts.push(rec(
            7,
            &extension_def(
                "resource_reference",
                "google.protobuf.FieldOptions",
                1055,
                ".google.api.ResourceReference",
            ),
        ));
        parts.push(rec(
            7,
            &msg(&[
                str_field(1, "resource_definition"),
                str_field(2, "google.protobuf.FileOptions"),
                num(3, 1053),
                num(4, 3),
                num(5, 11),
                str_field(6, ".google.api.ResourceDescriptor"),
            ]),
        ));
        msg(&parts)
    }

    pub fn annotations_proto() -> Vec<u8> {
        annotation_declarations("authz.v1", 51001, 51002, Some(51003))
    }

    /// Independent declarations of the complete v1 wire schema, including
    /// the distinct guard and requirement class enums.
    pub fn annotation_declarations(
        package: &str,
        method: u64,
        service: u64,
        field: Option<u64>,
    ) -> Vec<u8> {
        let mut parts = vec![
            str_field(1, "authz/v1/annotations.proto"),
            str_field(2, package),
            str_field(3, "google/protobuf/descriptor.proto"),
            str_field(12, "proto3"),
        ];
        let ty = |name: &str| str_field(6, &format!(".{package}.{name}"));
        let oneof = |name| rec(8, &str_field(1, name));
        let enumeration = |name, labels: &[&str]| {
            let mut fields = vec![str_field(1, name)];
            for (i, label) in labels.iter().enumerate() {
                fields.push(rec(2, &msg(&[str_field(1, label), num(2, i as u64)])));
            }
            rec(4, &msg(&fields))
        };
        parts.push(rec(
            4,
            &message_def(
                "ServiceAuthz",
                &[
                    field_def("api_service", 1, 9, &[]),
                    field_def("required", 2, 8, &[]),
                    repeated_field_def("imported_methods", 3, 11, &[ty("ImportedMethod")]),
                ],
                &[],
            ),
        ));
        parts.push(rec(
            4,
            &message_def(
                "ImportedMethod",
                &[
                    field_def("method", 1, 9, &[]),
                    field_def("authz", 2, 11, &[ty("MethodAuthz")]),
                    field_def("no_side_effects", 3, 8, &[]),
                    field_def("unimplemented", 4, 8, &[]),
                ],
                &[],
            ),
        ));
        parts.push(rec(
            4,
            &message_def(
                "MethodAuthz",
                &[
                    field_def("standard", 1, 11, &[ty("Standard"), num(9, 0)]),
                    field_def("handler_policy", 2, 9, &[num(9, 0)]),
                    repeated_field_def("requirements", 3, 11, &[ty("Requirement")]),
                    field_def("item_filter", 4, 9, &[]),
                    field_def(
                        "partial_success",
                        5,
                        14,
                        &[ty("MethodAuthz.PartialSuccess")],
                    ),
                ],
                &[
                    oneof("form"),
                    enumeration(
                        "PartialSuccess",
                        &[
                            "PARTIAL_SUCCESS_UNSPECIFIED",
                            "NEVER",
                            "ALWAYS",
                            "REQUEST_SELECTED",
                        ],
                    ),
                ],
            ),
        ));
        parts.push(rec(
            4,
            &message_def(
                "Requirement",
                &[
                    field_def("access_class", 1, 14, &[ty("Requirement.AccessClass")]),
                    field_def("operation", 2, 9, &[]),
                    field_def("target_field", 3, 9, &[num(9, 0)]),
                    field_def("service_root", 4, 11, &[ty("ServiceRoot"), num(9, 0)]),
                    field_def("resource_type", 5, 9, &[]),
                    field_def("condition", 6, 9, &[]),
                    field_def("explicit_grant_only", 7, 8, &[]),
                    repeated_field_def("wildcard_variables", 8, 9, &[]),
                    field_def("parent_target", 9, 8, &[]),
                ],
                &[
                    oneof("target"),
                    enumeration(
                        "AccessClass",
                        &[
                            "ACCESS_CLASS_UNSPECIFIED",
                            "READ",
                            "CREATE",
                            "UPDATE",
                            "DELETE",
                            "ADMIN",
                            "EXECUTE",
                        ],
                    ),
                ],
            ),
        ));
        parts.push(rec(
            4,
            &message_def(
                "Standard",
                &[repeated_field_def("wildcard_variables", 1, 9, &[])],
                &[],
            ),
        ));
        parts.push(rec(4, &message_def("ServiceRoot", &[], &[])));
        parts.push(rec(
            7,
            &extension_def(
                "method",
                "google.protobuf.MethodOptions",
                method,
                &format!(".{package}.MethodAuthz"),
            ),
        ));
        parts.push(rec(
            7,
            &extension_def(
                "service",
                "google.protobuf.ServiceOptions",
                service,
                &format!(".{package}.ServiceAuthz"),
            ),
        ));
        if let Some(tag) = field {
            parts.push(rec(
                4,
                &message_def(
                    "FieldAuthz",
                    &[
                        field_def("access_class", 1, 14, &[ty("FieldAuthz.AccessClass")]),
                        field_def("operation", 2, 9, &[]),
                        field_def("explicit_grant_only", 3, 8, &[]),
                    ],
                    &[enumeration(
                        "AccessClass",
                        &["ACCESS_CLASS_UNSPECIFIED", "UPDATE", "ADMIN"],
                    )],
                ),
            ));
            parts.push(rec(
                7,
                &extension_def(
                    "field",
                    "google.protobuf.FieldOptions",
                    tag,
                    &format!(".{package}.FieldAuthz"),
                ),
            ));
        }
        msg(&parts)
    }

    pub fn file_set(files: &[Vec<u8>]) -> Vec<u8> {
        let mut out = Vec::new();
        for file in files {
            out.extend(rec(1, file));
        }
        out
    }

    pub fn base_files() -> Vec<Vec<u8>> {
        vec![metadata_file(), resource_proto(), annotations_proto()]
    }

    /// `google.longrunning.Operations` with its one method in use.
    pub fn operations_proto() -> Vec<u8> {
        proto3_file(
            "google/longrunning/operations.proto",
            "google.longrunning",
            &["google/protobuf/descriptor.proto"],
            &[
                rec(4, &message_def("Operation", &[], &[])),
                rec(4, &message_def("GetOperationRequest", &[], &[])),
                rec(4, &message_def("OperationInfo", &[], &[])),
                rec(
                    7,
                    &extension_def(
                        "operation_info",
                        "google.protobuf.MethodOptions",
                        1049,
                        ".google.longrunning.OperationInfo",
                    ),
                ),
                rec(
                    6,
                    &service_def(
                        "Operations",
                        &[],
                        &[rpc_def(
                            "GetOperation",
                            ".google.longrunning.GetOperationRequest",
                            ".google.longrunning.Operation",
                            &[],
                            &[],
                        )],
                    ),
                ),
            ],
        )
    }

    /// The options of a service that returns operations and serves none.
    pub fn operation_options() -> Vec<u8> {
        service_imported(
            DOMAIN,
            &[(
                "google.longrunning.Operations/GetOperation",
                None,
                false,
                true,
            )],
        )
    }

    pub fn widget_message() -> Vec<u8> {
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

    #[allow(clippy::too_many_arguments)]
    pub fn build_service(
        rpc_name: &str,
        method_authz: Vec<u8>,
        input_fields: &[Vec<u8>],
        output_name: &str,
        extra_messages: &[Vec<u8>],
        method_options_extra: &[Vec<u8>],
        extra_files: Vec<Vec<u8>>,
        deps: &[&str],
    ) -> Vec<u8> {
        build_service_with_options(
            rpc_name,
            method_authz,
            input_fields,
            output_name,
            extra_messages,
            method_options_extra,
            extra_files,
            deps,
            rec(3, &service_options(DOMAIN, true)),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn build_service_with_options(
        rpc_name: &str,
        method_authz: Vec<u8>,
        input_fields: &[Vec<u8>],
        output_name: &str,
        extra_messages: &[Vec<u8>],
        method_options_extra: &[Vec<u8>],
        extra_files: Vec<Vec<u8>>,
        deps: &[&str],
        service_option_record: Vec<u8>,
    ) -> Vec<u8> {
        build_service_with_widget(
            widget_message(),
            rpc_name,
            method_authz,
            input_fields,
            output_name,
            extra_messages,
            method_options_extra,
            extra_files,
            deps,
            service_option_record,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn build_service_with_widget(
        widget: Vec<u8>,
        rpc_name: &str,
        method_authz: Vec<u8>,
        input_fields: &[Vec<u8>],
        output_name: &str,
        extra_messages: &[Vec<u8>],
        method_options_extra: &[Vec<u8>],
        extra_files: Vec<Vec<u8>>,
        deps: &[&str],
        service_option_record: Vec<u8>,
    ) -> Vec<u8> {
        let request_name = format!("{rpc_name}Request");
        let request = message_def(&request_name, input_fields, &[]);
        let mut method_options_fields = vec![rec(51001, &method_authz)];
        method_options_fields.extend(method_options_extra.iter().cloned());
        let method_options = rec(4, &msg(&method_options_fields));
        let rpc = rpc_def(
            rpc_name,
            &format!(".etag.v1.{request_name}"),
            &format!(".etag.v1.{output_name}"),
            std::slice::from_ref(&method_options),
            &[],
        );
        let service = service_def("WidgetService", &[service_option_record], &[rpc]);
        let mut files = base_files();
        files.extend(extra_files);
        let mut file_deps = vec!["authz/v1/annotations.proto", "google/api/resource.proto"];
        file_deps.extend_from_slice(deps);
        let mut file_parts = vec![rec(4, &widget), rec(4, &request)];
        for message in extra_messages {
            file_parts.push(rec(4, message));
        }
        file_parts.push(rec(6, &service));
        files.push(proto3_file("api.proto", "etag.v1", &file_deps, &file_parts));
        file_set(&files)
    }

    pub const TEAM_TYPE: &str = "widgets.example/Team";

    /// The standard List of teams or widgets.
    pub fn list_of(plural: &str) -> Vec<u8> {
        let rpc = if plural == "teams" {
            "ListTeams"
        } else {
            "ListWidgets"
        };
        let options = rec(4, &method_options(standard(&[])));
        let (input, output) = (
            format!(".etag.v1.{rpc}Request"),
            format!(".etag.v1.{rpc}Response"),
        );
        rpc_def(rpc, &input, &output, &[options], &[])
    }

    /// A service of both teams and widgets, whose Lists have their messages.
    pub fn team_service(messages: &[Vec<u8>], methods: &[Vec<u8>]) -> Vec<u8> {
        team_service_with(&service_options(DOMAIN, true), messages, methods)
    }

    /// The same, over the complete `ServiceOptions`.
    pub fn team_service_with(options: &[u8], messages: &[Vec<u8>], methods: &[Vec<u8>]) -> Vec<u8> {
        let pattern = "companies/{company}/teams/{team}";
        let team = message_def(
            "Team",
            &[field_def("name", 1, 9, &[])],
            &[rec(7, &resource_options(TEAM_TYPE, pattern, "teams"))],
        );
        let mut all = vec![team, widget_message()];
        for (rpc, noun, child) in [
            ("ListTeams", "Team", TEAM_TYPE),
            ("ListWidgets", "Widget", TYPE),
        ] {
            let request = field_def("parent", 1, 9, &[rec(8, &child_reference(child))]);
            let item = str_field(6, &format!(".etag.v1.{noun}"));
            let items = repeated_field_def("items", 1, 11, &[item]);
            all.push(message_def(&format!("{rpc}Request"), &[request], &[]));
            all.push(message_def(&format!("{rpc}Response"), &[items], &[]));
        }
        all.extend_from_slice(messages);
        let service = service_def("WidgetService", &[rec(3, options)], methods);
        let mut parts: Vec<_> = all.iter().map(|message| rec(4, message)).collect();
        parts.push(rec(6, &service));
        let empty = "google/protobuf/empty.proto";
        let deps = [
            "authz/v1/annotations.proto",
            "google/api/resource.proto",
            "google/longrunning/operations.proto",
            empty,
        ];
        let mut files = base_files();
        files.push(operations_proto());
        let nothing = rec(4, &message_def("Empty", &[], &[]));
        files.push(proto3_file(empty, "google.protobuf", &[], &[nothing]));
        files.push(proto3_file("api.proto", "etag.v1", &deps, &parts));
        file_set(&files)
    }

    pub fn name_request_field() -> Vec<u8> {
        field_def("name", 1, 9, &[rec(8, &resource_reference(TYPE))])
    }

    pub fn parent_request_field() -> Vec<u8> {
        field_def("parent", 1, 9, &[rec(8, &child_reference(TYPE))])
    }

    pub fn api_with_method_custom(
        method_authz: Vec<u8>,
        extra_files: Vec<Vec<u8>>,
        deps: &[&str],
    ) -> Vec<u8> {
        let widget = message_def(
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
        );
        let request = message_def(
            "GetWidgetRequest",
            &[field_def(
                "name",
                1,
                9,
                &[rec(8, &resource_reference(TYPE))],
            )],
            &[],
        );
        let service = service_def(
            "WidgetService",
            &[rec(3, &service_options(DOMAIN, true))],
            &[rpc_def(
                "GetWidget",
                ".etag.v1.GetWidgetRequest",
                ".etag.v1.Widget",
                &[rec(4, &method_options(method_authz))],
                &[],
            )],
        );
        let mut files = base_files();
        files.extend(extra_files);
        let mut file_deps = vec!["authz/v1/annotations.proto", "google/api/resource.proto"];
        file_deps.extend_from_slice(deps);
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &file_deps,
            &[rec(4, &widget), rec(4, &request), rec(6, &service)],
        ));
        file_set(&files)
    }

    pub fn base_api() -> Vec<u8> {
        api_with_method_custom(msg(&[standard(&[])]), vec![], &[])
    }
}

// ---------------------------------------------------------- misc utilities
pub fn client_for(catalog: Catalog, retention: Retention) -> Client {
    Client::new(catalog, "session-1", retention).unwrap()
}

pub fn query_for(anchors: &[&str], maximum: Profile) -> Query {
    Query {
        service: text(DOMAIN),
        anchors: anchors.iter().map(|value| nm(value)).collect(),
        maximum,
        floor: None,
    }
}

pub fn snapshot_current(token: &str, expiry: i64) -> Snapshot {
    Snapshot {
        source: Source::current(token).unwrap(),
        proof_expiry: ts(expiry, 0),
        session_expiry: ts(expiry, 0),
    }
}
