//! The interpretation manifest for the service's own browser application.

use crate::support::*;
use authz::Name;
use authz::descriptor::Catalog;
use authz::server::descriptor_etag;

fn manifest(catalog: &Catalog) -> String {
    let bytes = catalog.manifest().expect("a small API has a manifest");
    String::from_utf8(bytes).expect("JSON is text")
}

#[track_caller]
fn assert_has(manifest: &str, part: &str) {
    assert!(manifest.contains(part), "no {part} in {manifest}");
}

#[test]
fn a_manifest_is_the_interpretation() {
    let catalog = get_catalog();
    let etag = descriptor_etag(&catalog);
    let widget = r#"["companies/{company}/teams/{team}/widgets/{widget}"]"#;
    let binding = format!(
        r#"{{"target":{{"resource":"name"}},"patterns":{widget},"perItem":false,"wildcardVariables":[]}}"#
    );
    let expected = [
        r#"{"schemaVersion":1,"descriptorEtag":"\"#,
        etag.trim_end_matches('"'),
        r#"\"","service":"widgets.v1.WidgetService","apiService":"widgets.example","#,
        r#""enabledExtensions":[],"#,
        r#""resources":[{"type":"widgets.example/Widget","plural":"widgets","patterns":"#,
        widget,
        r#"}],"keys":[{"key":"widgets.get","resourceType":"widgets.example/Widget","#,
        r#""operation":"get","accessClass":"READ","explicitGrantOnly":false,"patterns":"#,
        widget,
        r#"}],"methods":[{"rpc":"widgets.v1.WidgetService/GetWidget","#,
        r#""input":"widgets.v1.GetWidgetRequest","disposition":"REQUIREMENTS","#,
        r#""effect":"READ_ONLY","serverStreaming":false,"#,
        r#""requirements":[{"key":"widgets.get","binding":"#,
        &binding,
        r#"}],"address":{"operation":"GET","resourceType":"widgets.example/Widget","binding":"#,
        &binding,
        r#"}}],"messages":[{"name":"widgets.v1.GetWidgetRequest","mapEntry":false,"#,
        r#""fields":[{"name":"name","jsonName":"name","kind":"STRING","#,
        r#""repeated":false,"explicit":false}]}],"enums":[]}"#,
    ];
    assert_eq!(manifest(&catalog), expected.concat());
}

#[test]
fn a_server_gives_the_manifest_of_its_catalog() {
    let server = server_with(suite_catalog(), viewer_policy(Name::root()));
    let text = String::from_utf8(server.manifest().unwrap()).unwrap();
    assert_eq!(text, manifest(&suite_catalog()));
    let etag = server.descriptor_etag().trim_matches('"');
    assert_has(&text, &format!(r#""descriptorEtag":"\"{etag}\"""#));
}

#[test]
fn a_manifest_says_which_fields_a_write_changes_and_what_they_need() {
    let text = manifest(&suite_catalog());
    assert_has(&text, r#""enabledExtensions":["FIELD_GUARDS"]"#);
    // Where a creation has its parent, its ID and its resource.
    assert_has(
        &text,
        r#"},"idField":"widget_id"},"writer":{"operation":"CREATE","body":"widget","allowMissing":false,"binding":{"target":{"parent":"parent"}"#,
    );
    // The resource comes first, and a field below it leads to another type.
    let fields = [
        r#""messages":[[{"name":"name","collection":false,"writable":false},"#,
        r#"{"name":"display_name","collection":false,"writable":true,"guard":"widgets.setDisplayName"},"#,
        r#"{"name":"summary","collection":false,"writable":true,"guard":"widgets.setSummary"},"#,
        r#"{"name":"slot","collection":false,"writable":true,"oneof":"placement"},"#,
        r#"{"name":"owner","collection":false,"writable":true,"oneof":"placement","guard":"widgets.setOwner"},"#,
        r#"{"name":"items","child":1,"collection":true,"writable":true},"#,
    ];
    assert_has(&text, &fields.concat());
    // An update that may create, and the check that it then needs.
    assert_has(
        &text,
        r#""writer":{"operation":"UPDATE","body":"widget","allowMissing":true,"#,
    );
    assert_has(
        &text,
        r#"{"key":"widgets.create","binding":{"target":{"parentOf":"widget.name"}"#,
    );
    assert_has(&text, r#""condition":"allow_missing"}"#);
    // Items that say themselves what they write, or have the batch say it, a
    // filter, and a collection under every parent.
    assert_has(
        &text,
        r#""batch":{"items":"requests","hoistedFields":["update_mask","allow_missing"],"partialSuccess":"NEVER"}"#,
    );
    assert_has(&text, r#""itemFilter":"widgets.get""#);
    assert_has(&text, r#""wildcardVariables":["team"]"#);
}

#[test]
fn a_manifest_says_which_parent_a_batch_has_and_whether_items_can_fail() {
    let partials = include_bytes!("../fixtures/partials.pb");
    let text = manifest(&catalog(partials, "partials.v1.WidgetService"));
    let publish = text.split(r#"{"rpc":""#);
    let publish = publish
        .into_iter()
        .find(|method| method.contains("/PublishWidgets"));
    let publish = publish.expect("the method is there");
    assert_has(
        publish,
        r#""batch":{"items":"names","parent":{"target":{"parent":"parent"},"#,
    );
    assert_has(
        publish,
        r#","hoistedFields":[],"partialSuccess":"REQUEST_SELECTED"}"#,
    );
    assert_has(publish, r#"{"target":{"resource":"names[]"},"#);
    assert_has(publish, r#""perItem":true"#);
    // One is always partial, and one says nothing about failed items.
    assert_has(&text, r#""partialSuccess":"ALWAYS""#);
    assert_has(&text, r#""partialSuccess":"NEVER""#);
}

#[test]
fn a_manifest_says_how_a_method_without_requirements_is_governed() {
    let ops = include_bytes!("../fixtures/archetypes_ops.pb");
    let text = manifest(&catalog(ops, SERVICE));
    let get = [
        r#"{"rpc":"google.longrunning.Operations/GetOperation","#,
        r#""input":"google.longrunning.GetOperationRequest","#,
        r#""disposition":"HANDLER_POLICY","handlerPolicy":"operation_creator_recheck","#,
        r#""effect":"READ_ONLY","serverStreaming":false,"requirements":[]}"#,
    ];
    assert_has(&text, &get.concat());
    let cancel = [
        r#"{"rpc":"google.longrunning.Operations/CancelOperation","#,
        r#""input":"google.longrunning.CancelOperationRequest","#,
        r#""disposition":"UNIMPLEMENTED","effect":"UNKNOWN","#,
    ];
    assert_has(&text, &cancel.concat());
}

#[test]
fn a_manifest_names_what_an_any_can_hold_if_a_request_can_have_one() {
    let bytes = include_bytes!("../fixtures/wellknown.pb");
    let text = manifest(&catalog(bytes, "wellknown.v1.WidgetService"));
    let (types, any) = text.split_once(r#""anyTypes":["#).expect("an `Any` field");
    // A message that no request has can still be in an `Any`.
    assert!(!types.contains(r#"{"name":"google.api.ResourceDescriptor""#));
    assert_has(any, r#""google.api.ResourceDescriptor""#);
    assert_has(any, r#""wellknown.v1.Widget""#);
    // Structures lead back to themselves, and a map has an entry type.
    assert_eq!(
        types.matches(r#"{"name":"google.protobuf.Value","#).count(),
        1
    );
    assert_has(
        types,
        r#"{"name":"google.protobuf.Struct.FieldsEntry","mapEntry":true,"#,
    );
    assert_has(
        types,
        r#""enums":[{"name":"google.protobuf.NullValue","closed":false,"values":[{"name":"NULL_VALUE","number":0}]}]"#,
    );
    assert_has(
        types,
        r#"{"name":"seen","jsonName":"seen","kind":"MESSAGE","type":"google.protobuf.Timestamp","repeated":false,"explicit":true}"#,
    );

    assert!(!manifest(&edition_catalog()).contains("anyTypes"));
}

#[test]
fn a_manifest_has_the_fields_and_enums_that_a_request_is_read_with() {
    let text = manifest(&edition_catalog());
    let fields = [
        r#"{"name":"wire.v1.GetWidgetRequest","mapEntry":false,"fields":["#,
        r#"{"name":"name","jsonName":"name","kind":"STRING","repeated":false,"explicit":true},"#,
        r#"{"name":"child","jsonName":"child","kind":"MESSAGE","type":"wire.v1.Child","repeated":false,"explicit":true},"#,
        r#"{"name":"delimited","jsonName":"delimited","kind":"MESSAGE","type":"wire.v1.Child","repeated":false,"explicit":true},"#,
        r#"{"name":"codes","jsonName":"codes","kind":"ENUM","type":"wire.v1.Closed","repeated":true,"explicit":false},"#,
        r#"{"name":"selection","jsonName":"selection","kind":"ENUM","type":"wire.v1.Closed","repeated":false,"explicit":true,"oneof":"choice"},"#,
        r#"{"name":"alternate","jsonName":"alternate","kind":"MESSAGE","type":"wire.v1.Child","repeated":false,"explicit":true,"oneof":"choice"},"#,
        r#"{"name":"open","jsonName":"open","kind":"ENUM","type":"wire.v1.Open","repeated":false,"explicit":true},"#,
        r#"{"name":"raw","jsonName":"raw","kind":"STRING","repeated":false,"explicit":true},"#,
        r#"{"name":"implicit","jsonName":"implicit","kind":"FIXED32","repeated":false,"explicit":false},"#,
        r#"{"name":"explicit","jsonName":"explicit","kind":"FIXED32","repeated":false,"explicit":true},"#,
        r#"{"name":"words","jsonName":"words","kind":"FIXED64","repeated":true,"explicit":false},"#,
        r#"{"name":"by_name","jsonName":"byName","kind":"MESSAGE","type":"wire.v1.GetWidgetRequest.ByNameEntry","repeated":true,"explicit":false}]}"#,
    ];
    assert_has(&text, &fields.concat());
    let enums = [
        r#""enums":[{"name":"wire.v1.Closed","closed":true,"values":["#,
        r#"{"name":"CLOSED_ZERO","number":0},{"name":"CLOSED_ONE","number":1}]},"#,
        r#"{"name":"wire.v1.Open","closed":false,"values":["#,
        r#"{"name":"OPEN_ZERO","number":0},{"name":"OPEN_ONE","number":1}]}]}"#,
    ];
    assert_has(&text, &enums.concat());
}

/// An API with methods that name one resource, whose name has this pattern.
fn api_of(pattern: &str, methods: usize) -> Catalog {
    use desc::*;
    let widget = message_def(
        "Widget",
        &[field_def("name", 1, 9, &[])],
        &[rec(7, &resource_options(TYPE, pattern, "widgets"))],
    );
    let get = [requirement(1, "get", Some("name"), None, &[])];
    let methods: Vec<_> = (0..methods)
        .map(|index| {
            let options = method_options(requirements(&get));
            let name = format!("Inspect{index}");
            let (input, output) = (".etag.v1.InspectRequest", ".etag.v1.Widget");
            rpc_def(&name, input, output, &[rec(4, &options)], &[])
        })
        .collect();
    let service = service_def(
        "WidgetService",
        &[rec(3, &service_options(DOMAIN, true))],
        &methods,
    );
    let request = message_def("InspectRequest", &[name_request_field()], &[]);
    let deps = ["authz/v1/annotations.proto", "google/api/resource.proto"];
    let parts = [rec(4, &widget), rec(4, &request), rec(6, &service)];
    let mut files = base_files();
    files.push(proto3_file("api.proto", "etag.v1", &deps, &parts));
    catalog(&file_set(&files), "etag.v1.WidgetService")
}

#[test]
fn an_api_whose_manifest_is_too_long_has_none() {
    // Each method has the pattern once more.
    let pattern = format!("{}/{{widget}}", "a".repeat(60_000));
    let size = |methods| api_of(&pattern, methods).manifest().map(|text| text.len());
    let (one, two) = (size(1).unwrap(), size(2).unwrap());
    let most = 1 + ((64 << 20) - one) / (two - one + 3);
    assert!(size(most).is_some_and(|size| size <= 64 << 20));
    assert_eq!(size(most + 2), None);
}
