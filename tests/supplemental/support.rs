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
use authz::request::{Call, Gateway};
use authz::server::{Caller, Handlers, Observation, Presence, Server};
use authz::store::{Policy, Role};
use authz::{Atom, Name, Pattern, Text};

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

pub fn text(value: &str) -> Text {
    Text::from(value)
}

pub fn nm(value: &str) -> Name {
    Name::parse(value.as_bytes()).expect("test name must be valid")
}

pub fn pattern(parts: &[&str]) -> Pattern {
    let atoms = parts
        .iter()
        .map(|part| {
            if let Some(inner) = part.strip_prefix('{').and_then(|x| x.strip_suffix('}')) {
                Atom::Id(text(inner))
            } else {
                Atom::Literal(text(part))
            }
        })
        .collect();
    Pattern { atoms }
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
    Caller::new("alice", "alice/session-1")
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
    let mut policy = Policy::empty();
    policy.roles.push(role_viewer());
    policy.assign(
        "alice",
        Grant::permit(scope, Selection::Roles(vec![text("viewer")])),
    );
    policy
}
pub fn server_with(catalog: Catalog, policy: Policy) -> Server {
    Server::new(catalog, policy).expect("Direct server registration")
}

pub fn indexed_server_with(catalog: Catalog, policy: Policy, errors: ErrorPolicy) -> Server {
    Server::register(
        catalog,
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
        Handlers::none(),
        errors,
    )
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

pub fn call(rpc: &str, protobuf_body: Vec<u8>) -> Call {
    Call::protobuf(rpc, protobuf_body)
}

pub fn json_call(rpc: &str, json: &str) -> Call {
    Call::proto_json(rpc, json.as_bytes().to_vec())
}

pub fn get_call(target: &str) -> Call {
    call(GET, get_call_bytes(target))
}
pub fn suite_get_call_bytes(target: &str) -> Vec<u8> {
    bytes_field(1, target.as_bytes())
}

pub fn suite_get_call(target: &str) -> Call {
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

pub fn base_response_json() -> serde_json::Value {
    use serde_json::json;
    json!({
        "service": DOMAIN,
        "descriptorEtag": "\"d\"",
        "subjectContextId": "alice",
        "snapshotToken": "v1:auth:1:1",
        "expireTime": "2099-01-01T00:00:00Z",
        "profile": "PROFILE_SCOPED_CLAIMS",
        "keySets": [{"id": 1, "keys": ["widgets.get"]}],
        "contexts": [{
            "anchor": {"resource": CHILD},
            "requestedAnchors": [{"resource": CHILD}],
            "claims": [{
                "keySet": 1,
                "kind": "ALLOW",
                "scope": {"resource": CHILD},
                "holes": []
            }]
        }]
    })
}
// --------------------------------------------------------------- gateway

pub fn get_gateway() -> Gateway {
    Gateway::with_body(
        &text("GET"),
        &text(GET),
        &text("/v1/{name=companies/*/teams/*/widgets/*}"),
        None,
    )
    .expect("GET route template")
}

pub fn gateway_pairs(items: &[(&str, &str)]) -> Vec<(Text, Text)> {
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
        let mut parts = vec![
            str_field(1, "authz/v1/annotations.proto"),
            str_field(2, "authz.v1"),
            str_field(3, "google/protobuf/descriptor.proto"),
            str_field(12, "proto3"),
        ];
        for name in [
            "ServiceAuthz",
            "MethodAuthz",
            "Requirement",
            "Standard",
            "FieldAuthz",
        ] {
            parts.push(rec(4, &message_def(name, &[], &[])));
        }
        parts.push(rec(
            7,
            &extension_def(
                "method",
                "google.protobuf.MethodOptions",
                51001,
                ".authz.v1.MethodAuthz",
            ),
        ));
        parts.push(rec(
            7,
            &extension_def(
                "service",
                "google.protobuf.ServiceOptions",
                51002,
                ".authz.v1.ServiceAuthz",
            ),
        ));
        parts.push(rec(
            7,
            &extension_def(
                "field",
                "google.protobuf.FieldOptions",
                51003,
                ".authz.v1.FieldAuthz",
            ),
        ));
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
    Client::new(catalog, text("session-1"), retention)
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
        source: Source::Current { token: text(token) },
        proof_expiry: ts(expiry, 0),
        session_expiry: ts(expiry, 0),
    }
}
