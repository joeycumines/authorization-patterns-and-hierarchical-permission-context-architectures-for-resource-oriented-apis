use authz::Name;
use authz::descriptor::{AccessClass, Catalog, MethodEffect, RegistrationError, Standard, Target};

const FIRST: &[u8] = include_bytes!("fixtures/get.pb");
const NEXT: &[u8] = include_bytes!("fixtures/widgets.pb");
const SERVICE: &str = "widgets.v1.WidgetService";

#[test]
fn unknown_occurrence_with_the_file_number_is_not_a_file() {
    let mut bytes = vec![8, 0];
    bytes.extend_from_slice(FIRST);
    let catalog = Catalog::interpret(&bytes, SERVICE).unwrap();
    assert_eq!(catalog.methods().len(), 1);
    assert_eq!(
        catalog.keys()[0].permission().key().as_bytes(),
        b"widgets.get"
    );
    bytes.extend_from_slice(&[10, 1, 8]);
    assert_eq!(
        Catalog::interpret(&bytes, SERVICE).err(),
        Some(RegistrationError::MalformedDescriptor)
    );
}

#[test]
fn standard_get_is_derived_from_the_descriptor() {
    let catalog = Catalog::interpret(FIRST, SERVICE).unwrap();
    assert_eq!(
        catalog.api_service().unwrap().as_bytes(),
        b"widgets.example"
    );
    assert_eq!(catalog.methods().len(), 1);
    let get = catalog
        .method("widgets.v1.WidgetService/GetWidget")
        .unwrap();
    assert_eq!(get.effect(), MethodEffect::ReadOnly);
    assert_eq!(get.address().unwrap().operation(), Standard::Get);
    assert_eq!(get.requirements().len(), 1);
    let required = &get.requirements()[0];
    assert_eq!(required.permission().class(), AccessClass::Read);
    assert_eq!(required.permission().key().as_bytes(), b"widgets.get");
    assert_eq!(
        required.permission().resource_type().as_bytes(),
        b"widgets.example/Widget"
    );
    assert!(
        matches!(required.binding().target(), Target::Resource(path) if path.as_bytes() == b"name")
    );
    assert!(required.condition().is_none());
    assert_eq!(catalog.keys().len(), 1);
    assert!(catalog.key("widgets.list").is_none());
    let team = Name::parse("companies/A/teams/B").unwrap();
    let widget = Name::parse("companies/A/teams/B/widgets/w1").unwrap();
    assert!(catalog.is_resource(&team));
    assert!(catalog.is_resource(&widget));
    assert!(!catalog.is_resource(&Name::parse("companies/A/teams").unwrap()));
    assert!(catalog.is_collection(&Name::parse("companies/A/teams").unwrap()));
    assert!(!catalog.is_collection(&Name::root()));
    assert!(!catalog.is_collection(&team));
    assert!(!catalog.is_collection(&widget));
    assert!(required.binding().patterns()[0].matches(&widget));
    assert!(!required.binding().patterns()[0].matches(&team));
}

#[test]
fn list_binds_to_the_parent_not_the_item() {
    let catalog = Catalog::interpret(NEXT, SERVICE).unwrap();
    let list = catalog
        .method("widgets.v1.WidgetService/ListWidgets")
        .unwrap();
    assert_eq!(list.requirements().len(), 1);
    let required = &list.requirements()[0];
    assert_eq!(required.permission().key().as_bytes(), b"widgets.list");
    assert_eq!(required.permission().class(), AccessClass::Read);
    assert!(
        matches!(required.binding().target(), Target::Parent(path) if path.as_bytes() == b"parent")
    );
    assert_eq!(
        required.binding().wildcard_variables()[0].as_bytes(),
        b"team"
    );
    let key = catalog.key("widgets.list").unwrap();
    assert!(key.patterns()[0].matches(&Name::parse("companies/A/teams/B").unwrap()));
    assert!(!key.patterns()[0].matches(&Name::parse("companies/A/teams/B/widgets/w1").unwrap()));
    assert_eq!(catalog.keys().len(), 2);
}

#[test]
fn a_service_name_is_not_a_protobuf_path() {
    assert_eq!(
        Catalog::interpret(FIRST, "widgets.example").err(),
        Some(RegistrationError::MissingService)
    );
    assert_eq!(
        Catalog::interpret(&FIRST[..FIRST.len() - 1], SERVICE).err(),
        Some(RegistrationError::MalformedDescriptor)
    );
}
