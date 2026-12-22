use crate::support::*;
use authz::descriptor::{Catalog, Target};

#[test]
fn archetypes_fixture_interprets_all_twelve_patterns() {
    let catalog = catalog(
        include_bytes!("../fixtures/archetypes.pb"),
        "widgets.v1.WidgetService",
    );
    assert_eq!(
        catalog.api_service().map(|s| s.as_bytes().to_vec()),
        Some(b"widgets.example".to_vec())
    );
    let rpcs: Vec<Vec<u8>> = catalog
        .methods()
        .iter()
        .map(|method| method.rpc().as_bytes().to_vec())
        .collect();
    for suffix in [
        "/GetWidget",
        "/ListWidgets",
        "/SearchWidgets",
        "/CreateWidget",
        "/UpdateWidget",
        "/ExpungeWidget",
        "/MoveWidget",
        "/BatchUpdateWidgets",
        "/InspectAccessPolicy",
        "/ExportAuditLog",
    ] {
        let full = format!("widgets.v1.WidgetService{suffix}").into_bytes();
        assert!(rpcs.contains(&full), "missing {suffix}");
    }
    for full in [
        "google.longrunning.Operations/GetOperation",
        "google.longrunning.Operations/CancelOperation",
    ] {
        assert!(
            rpcs.iter().any(|rpc| rpc == full.as_bytes()),
            "missing {full}"
        );
    }
    for key in [
        "widgets.get",
        "widgets.list",
        "widgets.search",
        "widgets.create",
        "widgets.update",
        "widgets.setOwner",
        "widgets.expunge",
        "widgets.delete",
        "teams.inspectAccessPolicy",
        "service.exportAuditLog",
    ] {
        assert!(catalog.key(key).is_some(), "missing key {key}");
    }
    let search = catalog
        .method("widgets.v1.WidgetService/SearchWidgets")
        .expect("SearchWidgets");
    assert!(search.item_filter().is_some());
    assert_eq!(
        catalog
            .method("google.longrunning.Operations/GetOperation")
            .expect("imported GetOperation")
            .effect(),
        authz::descriptor::MethodEffect::ReadOnly
    );
}

#[test]
fn archetype_lite_fixtures_interpret() {
    for (name, bytes) in [
        (
            "core",
            &include_bytes!("../fixtures/archetypes_core.pb")[..],
        ),
        (
            "custom",
            &include_bytes!("../fixtures/archetypes_custom.pb")[..],
        ),
        (
            "batch_admin",
            &include_bytes!("../fixtures/archetypes_batch_admin.pb")[..],
        ),
        ("ops", &include_bytes!("../fixtures/archetypes_ops.pb")[..]),
    ] {
        let catalog = Catalog::interpret(bytes, "widgets.v1.WidgetService")
            .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert!(!catalog.methods().is_empty(), "{name}");
        assert!(!catalog.keys().is_empty(), "{name}");
    }
}

#[test]
fn walkthrough_fixture_interprets_minimal_update_api() {
    let catalog = Catalog::interpret(
        include_bytes!("../fixtures/walkthrough.pb"),
        "suite.v1.WidgetService",
    )
    .expect("walkthrough descriptors");
    assert_eq!(catalog.methods().len(), 3);
    assert_eq!(catalog.keys().len(), 4);
    assert!(catalog.key("widgets.update").is_some());
    assert!(catalog.key("widgets.create").is_some());
}

#[test]
fn service_root_requirement_uses_service_type_and_root_pattern() {
    let catalog = catalog(
        include_bytes!("../fixtures/archetypes.pb"),
        "widgets.v1.WidgetService",
    );
    let method = catalog
        .method("widgets.v1.WidgetService/ExportAuditLog")
        .expect("ExportAuditLog");
    let requirement = &method.requirements()[0];
    assert_eq!(
        requirement.permission().key().as_bytes(),
        b"service.exportAuditLog"
    );
    assert_eq!(
        requirement.permission().resource_type().as_bytes(),
        b"widgets.example/service"
    );
    assert!(matches!(requirement.binding().target(), Target::Root));
    assert_eq!(requirement.binding().patterns().len(), 1);
    assert!(requirement.binding().patterns()[0].atoms().is_empty());
    let key = catalog.key("service.exportAuditLog").expect("root key");
    assert_eq!(
        key.permission().resource_type().as_bytes(),
        b"widgets.example/service"
    );
    assert_eq!(key.patterns().len(), 1);
    assert!(key.patterns()[0].atoms().is_empty());
}
