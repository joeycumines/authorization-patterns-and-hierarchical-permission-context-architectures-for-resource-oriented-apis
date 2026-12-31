//! What a release changes, for the people who review it (§3.7).

use crate::support::{desc::*, *};
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{CapabilityDiff, Change, KeyPart, MethodPart, ResourcePart, Role, Selector};

const PEEK: &str = "etag.v1.WidgetService/PeekWidget";
const PARENT: &str = "companies/{company}/teams/{team}";

/// An API with one custom RPC, each part of which one edit replaces.
#[derive(Clone)]
struct Api {
    options: Vec<u8>,
    authz: Vec<u8>,
    fields: Vec<Vec<u8>>,
    resource: Vec<u8>,
    owner: Vec<u8>,
    more: Vec<Vec<u8>>,
    extras: Vec<Vec<u8>>,
}

fn need(class: u64, extra: &[Vec<u8>]) -> Vec<u8> {
    requirement(class, "peek", Some("name"), None, extra)
}

fn base() -> Api {
    let other = field_def("other", 2, 9, &[rec(8, &resource_reference(TYPE))]);
    Api {
        options: service_options(DOMAIN, true),
        authz: requirements(&[need(1, &[])]),
        fields: vec![name_request_field(), other, field_def("full", 3, 8, &[])],
        resource: resource_options(TYPE, &format!("{PARENT}/widgets/{{widget}}"), "widgets"),
        owner: field_def("owner", 2, 9, &[]),
        more: Vec::new(),
        extras: Vec::new(),
    }
}

fn rpc(name: &str, input: &str, authz: &[u8], extras: &[Vec<u8>]) -> Vec<u8> {
    let options = [rec(4, &method_options(authz.to_vec()))];
    let input = format!(".etag.v1.{input}");
    rpc_def(name, &input, ".etag.v1.Widget", &options, extras)
}

impl Api {
    fn catalog(&self) -> Catalog {
        let widget = message_def(
            "Widget",
            &[field_def("name", 1, 9, &[]), self.owner.clone()],
            &[rec(7, &self.resource)],
        );
        let write = message_def(
            "UpdateWidgetRequest",
            &[field_def(
                "widget",
                1,
                11,
                &[str_field(6, ".etag.v1.Widget")],
            )],
            &[],
        );
        let mut methods = vec![rpc("PeekWidget", "PeekRequest", &self.authz, &self.extras)];
        methods.push(rpc(
            "UpdateWidget",
            "UpdateWidgetRequest",
            &standard(&[]),
            &[],
        ));
        methods.extend(self.more.iter().cloned());
        let parts = [
            rec(4, &widget),
            rec(4, &message_def("PeekRequest", &self.fields, &[])),
            rec(4, &message_def("GlanceRequest", &self.fields, &[])),
            rec(4, &write),
            rec(
                6,
                &service_def("WidgetService", &[rec(3, &self.options)], &methods),
            ),
        ];
        let imports = [
            "authz/v1/annotations.proto",
            "google/api/resource.proto",
            "google/longrunning/operations.proto",
        ];
        let mut files = base_files();
        files.push(operations_proto());
        files.push(proto3_file("api.proto", "etag.v1", &imports, &parts));
        match Catalog::interpret(&file_set(&files), "etag.v1.WidgetService") {
            Ok(catalog) => catalog,
            Err(error) => panic!("{error}"),
        }
    }
}

fn reader() -> Role {
    Role::new("reader", vec![Selector::class(TYPE, AccessClass::Read)])
}

fn compare(before: &Api, after: &Api) -> CapabilityDiff {
    let roles = [reader()];
    after
        .catalog()
        .capability_diff(Some(&before.catalog()), &roles)
}

type Parts<T> = Vec<(String, Change, Vec<T>)>;

fn methods(diff: CapabilityDiff) -> Parts<MethodPart> {
    let changes = diff.methods.into_iter();
    changes.map(|c| (c.rpc, c.change, c.parts)).collect()
}

fn keys(diff: CapabilityDiff) -> Parts<KeyPart> {
    let changes = diff.keys.into_iter();
    changes.map(|c| (c.key, c.change, c.parts)).collect()
}

fn resources(diff: CapabilityDiff) -> Parts<ResourcePart> {
    let changes = diff.resources.into_iter();
    changes
        .map(|c| (c.resource_type, c.change, c.parts))
        .collect()
}

#[test]
fn a_release_that_changes_nothing_lists_nothing() {
    let diff = compare(&base(), &base());
    assert!(diff.service.is_none());
    assert_eq!(diff.roles.len(), 1);
    assert!(diff.roles[0].gained.is_empty() && diff.roles[0].lost.is_empty());
    assert!(diff.roles[0].opened.is_empty() && diff.roles[0].closed.is_empty());
    assert!(diff.effects.is_empty() && diff.methods.is_empty());
    assert!(diff.keys.is_empty() && diff.resources.is_empty());
}

#[test]
fn everything_in_the_first_release_is_new() {
    let diff = base().catalog().capability_diff(None, &[reader()]);
    let name = diff.service.as_ref().unwrap();
    assert_eq!(
        (name.before.as_deref(), name.after.as_deref()),
        (None, Some(DOMAIN))
    );
    assert_eq!(diff.roles[0].gained, ["widgets.peek"]);
    assert_eq!(diff.roles[0].opened, [PEEK]);
    assert!(diff.effects.is_empty());
    let added = |name: &str| (name.to_owned(), Change::Added);
    let methods: Vec<_> = diff
        .methods
        .iter()
        .map(|c| (c.rpc.clone(), c.change))
        .collect();
    assert_eq!(
        methods,
        [added(PEEK), added("etag.v1.WidgetService/UpdateWidget")]
    );
    let keys: Vec<_> = diff
        .keys
        .iter()
        .map(|c| (c.key.clone(), c.change))
        .collect();
    assert_eq!(keys, [added("widgets.peek"), added("widgets.update")]);
    let types: Vec<_> = diff
        .resources
        .iter()
        .map(|c| c.resource_type.as_str())
        .collect();
    assert_eq!(types, [TYPE]);
}

/// The key is an old one, so the lists of keys do not show it.
#[test]
fn a_new_rpc_under_an_old_key_is_opened_to_those_who_have_the_key() {
    let mut next = base();
    next.more
        .push(rpc("GlanceWidget", "GlanceRequest", &next.authz, &[]));
    let glance = "etag.v1.WidgetService/GlanceWidget".to_owned();
    let diff = compare(&base(), &next);
    assert!(diff.roles[0].gained.is_empty() && diff.keys.is_empty());
    assert_eq!(diff.roles[0].opened, [glance.as_str()]);
    assert!(diff.roles[0].closed.is_empty());
    assert_eq!(methods(diff), [(glance.clone(), Change::Added, Vec::new())]);
    let diff = compare(&next, &base());
    assert_eq!(diff.roles[0].closed, [glance.as_str()]);
    assert!(diff.roles[0].opened.is_empty());
    assert_eq!(methods(diff), [(glance, Change::Removed, Vec::new())]);
}

/// A condition can leave a permission out, and then the role can call it.
#[test]
fn a_role_needs_only_the_unconditional_permissions_of_an_rpc() {
    let with = |extra: &[Vec<u8>]| {
        let mut api = base();
        let write = requirement(3, "poke", Some("name"), None, extra);
        api.authz = requirements(&[need(1, &[]), write]);
        api
    };
    let conditional = [str_field(6, "full")];
    let diff = compare(&with(&[]), &with(&conditional));
    assert_eq!(diff.roles[0].opened, [PEEK]);
    assert!(diff.roles[0].gained.is_empty());
    let expected = (
        PEEK.to_owned(),
        Change::Edited,
        vec![MethodPart::Conditions],
    );
    assert_eq!(methods(diff), [expected]);
}

fn edited(edit: impl FnOnce(&mut Api)) -> CapabilityDiff {
    let mut next = base();
    edit(&mut next);
    compare(&base(), &next)
}

/// The parts in which only the custom RPC changed.
fn parts(edit: impl FnOnce(&mut Api)) -> Vec<MethodPart> {
    let mut changes = methods(edited(edit));
    assert_eq!(changes.len(), 1, "{changes:?}");
    let (rpc, change, parts) = changes.remove(0);
    assert_eq!((rpc.as_str(), change), (PEEK, Change::Edited));
    parts
}

#[test]
fn an_edit_of_a_method_names_the_part_that_changed() {
    use MethodPart::*;
    let policy = |name| handler_policy(name);
    assert_eq!(
        parts(|api| api.authz = policy("peek")),
        [Disposition, Permissions]
    );
    let mut named = base();
    named.authz = policy("one");
    let mut renamed = named.clone();
    renamed.authz = policy("two");
    let (_, _, changed) = methods(compare(&named, &renamed)).remove(0);
    assert_eq!(changed, [Disposition]);
    assert_eq!(parts(|api| api.extras.push(num(6, 1))), [Signature]);
    let other = |api: &mut Api| {
        api.authz = requirements(&[requirement(1, "peek", Some("other"), None, &[])]);
    };
    assert_eq!(parts(other), [Targets]);
    let on_parent = |extra: &[Vec<u8>]| {
        let mut api = base();
        let reference = rec(8, &child_reference(TYPE));
        api.fields.push(field_def("parent", 4, 9, &[reference]));
        api.authz = requirements(&[requirement(1, "peek", Some("parent"), None, extra)]);
        api
    };
    let wild = on_parent(&[str_field(8, "team")]);
    let (_, _, changed) = methods(compare(&on_parent(&[]), &wild)).remove(0);
    assert_eq!(changed, [Wildcards]);
    let scan = requirement(1, "scan", Some("name"), None, &[]);
    assert_eq!(
        parts(|api| api.authz = requirements(&[need(1, &[]), scan])),
        [Permissions]
    );
}

/// The wildcards of a standard batch are those that its parent accepts.
#[test]
fn a_new_wildcard_of_a_batch_is_part_of_the_batch() {
    let batch = |wildcards: &[&str]| {
        let names = repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]);
        let widgets = repeated_field_def("widgets", 1, 11, &[str_field(6, ".etag.v1.Widget")]);
        let set = build_service(
            "BatchGetWidgets",
            standard(wildcards),
            &[parent_request_field(), names],
            "BatchGetWidgetsResponse",
            &[message_def("BatchGetWidgetsResponse", &[widgets], &[])],
            &[],
            vec![],
            &[],
        );
        Catalog::interpret(&set, "etag.v1.WidgetService").unwrap()
    };
    let (one, every) = (batch(&[]), batch(&["team"]));
    for (before, after) in [(&one, &every), (&every, &one)] {
        let changes = methods(after.capability_diff(Some(before), &[]));
        let rpc = "etag.v1.WidgetService/BatchGetWidgets".into();
        assert_eq!(changes, [(rpc, Change::Edited, vec![MethodPart::Batch])]);
    }
}

/// Renaming an RPC's request changes nothing else about it.
#[test]
fn a_new_request_type_is_part_of_the_signature() {
    let mut next = base();
    next.more
        .push(rpc("GlanceWidget", "GlanceRequest", &next.authz, &[]));
    let mut moved = base();
    moved
        .more
        .push(rpc("GlanceWidget", "PeekRequest", &moved.authz, &[]));
    let (_, change, changed) = methods(compare(&next, &moved)).remove(0);
    assert_eq!(
        (change, changed),
        (Change::Edited, vec![MethodPart::Signature])
    );
}

/// Each of these methods stays an Update.
#[test]
fn an_edit_of_a_guard_names_the_methods_that_write_the_field() {
    let update = "etag.v1.WidgetService/UpdateWidget".to_owned();
    let guard = |class| field_def("owner", 2, 9, &[rec(8, &field_authz(class, "setOwner"))]);
    let expected = (update, Change::Edited, vec![MethodPart::Guards]);
    let diff = edited(|api| api.owner = guard(1));
    let added = ("widgets.setOwner".to_owned(), Change::Added, Vec::new());
    assert_eq!(methods(diff), [expected]);
    assert_eq!(keys(edited(|api| api.owner = guard(1))), [added]);
    // A field without a guard is not worth a review.
    assert!(methods(edited(|api| api.owner = field_def("title", 2, 9, &[]))).is_empty());
    let (mut before, mut after) = (base(), base());
    before.owner = guard(1);
    after.owner = guard(2);
    let diff = compare(&before, &after);
    let class = (
        "widgets.setOwner".to_owned(),
        Change::Edited,
        vec![KeyPart::Class],
    );
    assert_eq!(keys(diff), [class]);
}

#[test]
fn an_edit_of_a_permission_names_the_part_that_changed() {
    let peek = |parts| ("widgets.peek".to_owned(), Change::Edited, parts);
    let diff = edited(|api| api.authz = requirements(&[need(5, &[])]));
    assert_eq!(diff.roles[0].lost, ["widgets.peek"]);
    assert_eq!(diff.roles[0].closed, [PEEK]);
    assert_eq!(keys(diff), [peek(vec![KeyPart::Class])]);
    let diff = edited(|api| api.authz = requirements(&[need(1, &[num(7, 1)])]));
    assert_eq!(diff.roles[0].lost, ["widgets.peek"]);
    assert_eq!(keys(diff), [peek(vec![KeyPart::ExplicitGrantOnly])]);
}

#[test]
fn an_edit_of_a_type_names_the_part_that_changed() {
    let with = |pattern: &str, plural: &str| {
        let options = resource_options(TYPE, pattern, plural);
        edited(move |api| api.resource = options)
    };
    let shallow = "companies/{company}/widgets/{widget}";
    let ty = |parts| (TYPE.to_owned(), Change::Edited, parts);
    assert_eq!(
        resources(with(shallow, "widgets")),
        [ty(vec![ResourcePart::Patterns])]
    );
    let diff = with(shallow, "widgets");
    let update = "etag.v1.WidgetService/UpdateWidget";
    for (found, rpc) in methods(diff).into_iter().zip([PEEK, update]) {
        assert_eq!(
            found,
            (rpc.to_owned(), Change::Edited, vec![MethodPart::Patterns])
        );
    }
    let deep = format!("{PARENT}/widgets/{{widget}}");
    let diff = with(&deep, "gizmos");
    // The role selects by type and class, so it has the keys by any name.
    assert_eq!(diff.roles[0].lost, ["widgets.peek"]);
    assert_eq!(diff.roles[0].gained, ["gizmos.peek"]);
    assert!(diff.roles[0].opened.is_empty() && diff.roles[0].closed.is_empty());
    assert_eq!(resources(diff), [ty(vec![ResourcePart::Plural])]);
}

#[test]
fn a_new_logical_name_is_a_change_of_its_own() {
    let mut next = base();
    let ty = "gizmos.example/Widget";
    next.options = service_options("gizmos.example", true);
    next.resource = resource_options(ty, &format!("{PARENT}/widgets/{{widget}}"), "widgets");
    next.fields = vec![field_def("name", 1, 9, &[rec(8, &resource_reference(ty))])];
    let diff = compare(&base(), &next);
    let name = diff.service.as_ref().unwrap();
    assert_eq!(name.before.as_deref(), Some(DOMAIN));
    assert_eq!(name.after.as_deref(), Some("gizmos.example"));
    let peek = &diff.keys[0];
    assert_eq!(
        (peek.change, &*peek.parts),
        (Change::Edited, &[KeyPart::ResourceType][..])
    );
    assert_eq!(
        resources(diff),
        [
            (TYPE.to_owned(), Change::Removed, Vec::new()),
            (ty.to_owned(), Change::Added, Vec::new()),
        ]
    );
}

/// An RPC that a service does not implement is not there yet, or no longer.
#[test]
fn implementing_an_imported_rpc_adds_it() {
    let operation = "google.longrunning.Operations/GetOperation";
    let with = |authz: Option<Vec<u8>>| {
        let mut api = base();
        let absent = authz.is_none();
        api.options = service_imported(DOMAIN, &[(operation, authz, false, absent)]);
        api
    };
    let (absent, served) = (with(None), with(Some(handler_policy("creator"))));
    assert!(methods(compare(&base(), &absent)).is_empty());
    let change = |change| [(operation.to_owned(), change, Vec::new())];
    assert_eq!(methods(compare(&absent, &served)), change(Change::Added));
    assert_eq!(methods(compare(&served, &absent)), change(Change::Removed));
}

/// The order in which files and methods come says nothing.
#[test]
fn the_order_of_the_patterns_of_a_key_does_not_matter() {
    let mut one = base();
    let parent = field_def("parent", 4, 9, &[rec(8, &child_reference(TYPE))]);
    one.fields.push(parent);
    let on_parent = requirements(&[requirement(1, "peek", Some("parent"), None, &[])]);
    one.more
        .push(rpc("GlanceWidget", "GlanceRequest", &on_parent, &[]));
    let mut two = one.clone();
    std::mem::swap(&mut two.authz, &mut two.more[0]);
    two.more = vec![rpc("GlanceWidget", "GlanceRequest", &one.authz, &[])];
    two.authz = on_parent;
    assert!(keys(compare(&one, &two)).is_empty());
}
