//! What several files or services declare about one resource type or RPC (§4.2).
//! The order in which a descriptor set lists them must decide nothing.

use crate::support::{desc::*, *};
use authz::descriptor::{AccessClass, Catalog, RegistrationError};

const OTHER: &str = "other.example/Gadget";
const RPC: &str = "etag.v1.WidgetService/GetWidget";

fn file(name: &str, parts: &[Vec<u8>]) -> Vec<u8> {
    let imports = ["google/api/resource.proto", "authz/v1/annotations.proto"];
    proto3_file(&format!("{name}.proto"), name, &imports, parts)
}

/// A file that defines the type by itself, as AIP-4231 has it.
fn defined(name: &str, ty: &str, pattern: &str, plural: &str) -> Vec<u8> {
    file(name, &[rec(8, &resource_options(ty, pattern, plural))])
}

/// A file with a message of the type, whose `owner` can have a guard.
fn message(name: &str, ty: &str, pattern: &str, plural: &str, guard: Option<&str>) -> Vec<u8> {
    let options = guard.map(|operation| rec(8, &msg(&[field_authz(1, operation)])));
    let fields = [
        field_def("name", 1, 9, &[]),
        field_def("owner", 2, 9, options.as_slice()),
    ];
    let options = [rec(7, &resource_options(ty, pattern, plural))];
    file(name, &[rec(4, &message_def("Gadget", &fields, &options))])
}

type Outcome = Result<Catalog, RegistrationError>;

fn read(descriptors: &[u8]) -> Outcome {
    Catalog::interpret(descriptors, "etag.v1.WidgetService")
}

/// The API of the widgets, where Get also names one of the others if asked to,
/// with these two files in either order.
fn both(refers: bool, files: [Vec<u8>; 2]) -> [Outcome; 2] {
    let with = |files: Vec<Vec<u8>>| {
        let mut needs = vec![requirement(1, "get", Some("name"), None, &[])];
        if refers {
            needs.push(requirement(1, "inspect", Some("gadget"), None, &[]));
        }
        let gadget = field_def("gadget", 2, 9, &[rec(8, &resource_reference(OTHER))]);
        read(&build_service(
            "GetWidget",
            requirements(&needs),
            &[name_request_field(), gadget],
            "Widget",
            &[],
            &[],
            files,
            &["one.proto", "two.proto"],
        ))
    };
    let [one, two] = files;
    [with(vec![one.clone(), two.clone()]), with(vec![two, one])]
}

fn errors(outcomes: [Outcome; 2]) -> [Option<RegistrationError>; 2] {
    outcomes.map(Result::err)
}

#[test]
fn a_referenced_type_has_one_definition_whatever_the_file_order() {
    let conflict = [Some(RegistrationError::ConflictingResource); 2];
    let one = || defined("one", OTHER, "gadgets/{gadget}", "gadgets");
    for (pattern, plural) in [
        ("companies/{company}/gadgets/{gadget}", "gadgets"),
        ("gadgets/{id}", "gadgets"),
        ("gadgets/{gadget}", "devices"),
    ] {
        let files = || {
            [
                [one(), defined("two", OTHER, pattern, plural)],
                [one(), message("two", OTHER, pattern, plural, None)],
            ]
        };
        for pair in files() {
            assert_eq!(errors(both(true, pair)), conflict, "{pattern} {plural}");
        }
        // No declaration has to know what an unused type means.
        for pair in files() {
            assert_eq!(errors(both(false, pair)), [None; 2], "{pattern} {plural}");
        }
    }
    let files = [one(), defined("two", OTHER, "gadgets/{gadget}", "gadgets")];
    assert_eq!(errors(both(true, files)), [None; 2]);
}

/// A definition that this API could not use by itself is still one that says
/// something else about the type.
#[test]
fn a_definition_of_no_use_disputes_the_others() {
    let other = |patterns: &[&str], plural: &str| {
        let mut parts = vec![str_field(1, OTHER)];
        parts.extend(patterns.iter().map(|pattern| str_field(2, pattern)));
        parts.push(str_field(5, plural));
        file("two", &[rec(8, &rec(1053, &msg(&parts)))])
    };
    let one = || defined("one", OTHER, "gadgets/{gadget}", "gadgets");
    for two in [
        other(&["*"], "gadgets"),
        other(&["gadgets/{gadget}", "*"], "gadgets"),
        other(&["teams/{team}/gadgets/{gadget}~{version}"], "gadgets"),
        other(&["gadgets/{gadget}"], "Devices"),
        other(&[], "gadgets"),
    ] {
        assert_eq!(
            errors(both(true, [one(), two.clone()])),
            [Some(RegistrationError::ConflictingResource); 2]
        );
        assert_eq!(errors(both(false, [one(), two.clone()])), [None; 2]);
        // By itself it only leaves the type undefined.
        let unrelated = defined("one", "other.example/Gear", "gears/{gear}", "gears");
        assert_eq!(
            errors(both(true, [unrelated, two])),
            [Some(RegistrationError::InvalidReference); 2]
        );
    }
}

/// Files shared by many APIs define types without a plural, which only a type
/// that is used needs.
#[test]
fn a_definition_without_a_plural_leaves_it_to_another() {
    let files = [
        defined("one", OTHER, "gadgets/{gadget}", ""),
        defined("two", OTHER, "gadgets/{gadget}", "gadgets"),
    ];
    for outcome in both(true, files) {
        let catalog = outcome.unwrap();
        let method = catalog.method(RPC).unwrap();
        assert_eq!(
            method.requirements()[1].permission().key(),
            "gadgets.inspect"
        );
    }
    let neither = ["one", "two"].map(|name| defined(name, OTHER, "gadgets/{gadget}", ""));
    assert_eq!(
        errors(both(true, neither)),
        [Some(RegistrationError::ConflictingPlural); 2]
    );
}

/// Two versions of a package have a message each for the type. The guards of
/// both are on a resource, so neither is misplaced.
#[test]
fn each_message_of_a_type_can_have_field_guards() {
    let version = |name, operation| {
        let pattern = "gadgets/{gadget}";
        message(name, OTHER, pattern, "gadgets", Some(operation))
    };
    for refers in [false, true] {
        let files = [version("one", "setOwner"), version("two", "setOwner")];
        assert_eq!(errors(both(refers, files)), [None; 2]);
    }
    // A guard refers to the type of its message.
    let pattern = "companies/{company}/gadgets/{gadget}";
    let files = [
        version("one", "setOwner"),
        message("two", OTHER, pattern, "gadgets", None),
    ];
    assert_eq!(
        errors(both(false, files)),
        [Some(RegistrationError::ConflictingResource); 2]
    );
}

/// An earlier version of the API can be in the set, with other patterns.
#[test]
fn the_package_of_a_service_decides_what_its_own_types_are() {
    let files = [
        message("one", TYPE, "widgets/{widget}", "gizmos", Some("setOwner")),
        defined("two", TYPE, "*", ""),
    ];
    for outcome in both(false, files) {
        let catalog = outcome.unwrap();
        let [widget] = catalog.resources() else {
            panic!("only the widgets are used");
        };
        assert_eq!(widget.plural(), "widgets");
        let name = nm("companies/A/teams/B/widgets/w1");
        assert!(widget.patterns()[0].matches(&name));
        assert_eq!(widget.patterns().len(), 1);
    }
}

/// An API can have 2,048 types, over however many packages they are spread.
#[test]
fn the_packages_of_an_api_share_the_limit_on_types() {
    let package = |name: &str, count: usize| {
        let mut parts = Vec::new();
        for i in 0..count {
            let ty = format!("widgets.example/{}{i}", name.to_uppercase());
            let plural = format!("{name}{i}");
            let options = resource_options(&ty, &format!("{plural}/{{id}}"), &plural);
            let fields = [field_def("name", 1, 9, &[])];
            let message = message_def(&format!("M{i}"), &fields, &[rec(7, &options)]);
            parts.push(rec(4, &message));
        }
        let options = [rec(3, &service_options(DOMAIN, false))];
        parts.push(rec(6, &service_def("Service", &options, &[])));
        file(name, &parts)
    };
    // The service that is read has a type of its own.
    let read = |second| errors(both(false, [package("one", 1024), package("two", second)]));
    assert_eq!(read(1023), [None; 2]);
    assert_eq!(read(1024), [Some(RegistrationError::TooManyResources); 2]);
}

/// Two sibling services that both import an RPC, each with its own entry.
fn siblings(entries: [Vec<u8>; 2]) -> Outcome {
    let imported = file(
        "ops",
        &[
            rec(
                4,
                &message_def("InspectRequest", &[field_def("name", 1, 9, &[])], &[]),
            ),
            rec(4, &message_def("Report", &[], &[])),
            rec(
                6,
                &service_def(
                    "Operations",
                    &[],
                    &[rpc_def(
                        "Inspect",
                        ".ops.InspectRequest",
                        ".ops.Report",
                        &[],
                        &[],
                    )],
                ),
            ),
        ],
    );
    let [first, second] = entries.map(|entry| {
        rec(
            51002,
            &msg(&[str_field(1, DOMAIN), num(2, 1), rec(3, &entry)]),
        )
    });
    let sibling = file(
        "sibling",
        &[rec(6, &service_def("Other", &[rec(3, &second)], &[]))],
    );
    read(&build_service_with_options(
        "GetWidget",
        standard(&[]),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![imported, sibling],
        &["ops.proto", "sibling.proto"],
        rec(3, &first),
    ))
}

/// The same declaration can be encoded in more than one way.
#[test]
fn siblings_repeat_an_import_by_what_it_says() {
    let entry = |authz: Vec<u8>, extra: &[Vec<u8>]| {
        let mut parts = vec![str_field(1, "ops.Operations/Inspect"), rec(2, &authz)];
        parts.extend(extra.iter().cloned());
        msg(&parts)
    };
    let need = |parts: &[Vec<u8>]| rec(3, &msg(parts));
    let [read, inspect] = [num(1, 1), str_field(2, "inspect")];
    let root = rec(4, &[]);
    let ty = str_field(5, "widgets.example/Widget");
    let base = [read.clone(), inspect.clone(), root.clone(), ty.clone()];
    let usual = entry(need(&base), &[]);
    let same = [
        need(&[ty.clone(), root.clone(), inspect.clone(), read.clone()]),
        need(&[
            num(1, 5),
            str_field(2, "erase"),
            read.clone(),
            inspect.clone(),
            root.clone(),
            root.clone(),
            ty.clone(),
            num(7, 0),
            str_field(6, ""),
            num(9, 0),
        ]),
        concat(&[num(5, 0), str_field(4, ""), need(&base)]),
    ];
    for authz in same {
        for unset in [vec![], vec![num(3, 0), num(4, 0)]] {
            for pair in [
                [usual.clone(), entry(authz.clone(), &unset)],
                [entry(authz.clone(), &unset), usual.clone()],
            ] {
                let catalog = siblings(pair).unwrap();
                let method = catalog.method("ops.Operations/Inspect").unwrap();
                let [need] = method.requirements() else {
                    panic!("one requirement")
                };
                assert_eq!(need.permission().key(), "widgets.inspect");
                assert_eq!(need.permission().class(), AccessClass::Read);
            }
        }
    }
    let with = |extra: Vec<u8>| {
        let mut parts = base.to_vec();
        parts.push(extra);
        need(&parts)
    };
    let other = [
        need(&[num(1, 5), inspect.clone(), root.clone(), ty.clone()]),
        need(&[read.clone(), str_field(2, "get"), root.clone(), ty.clone()]),
        need(&[read.clone(), inspect.clone(), str_field(3, "name"), ty]),
        need(&[read, inspect, root]),
        with(str_field(6, "flag")),
        with(num(7, 1)),
        with(str_field(8, "team")),
        with(num(9, 1)),
        concat(&[need(&base), need(&base)]),
        concat(&[need(&base), str_field(4, "get")]),
        concat(&[need(&base), num(5, 1)]),
        // A later version of the vocabulary can add a restriction.
        with(num(10, 1)),
        concat(&[need(&base), num(6, 1)]),
        handler_policy("inspect"),
        standard(&[]),
    ];
    for (i, authz) in other.into_iter().enumerate() {
        for pair in [
            [usual.clone(), entry(authz.clone(), &[])],
            [entry(authz.clone(), &[]), usual.clone()],
        ] {
            let error = siblings(pair).err();
            assert_eq!(error, Some(RegistrationError::DuplicateOption), "{i}");
        }
    }
    for flag in [3, 4] {
        let error = siblings([usual.clone(), entry(need(&base), &[num(flag, 1)])]).err();
        let expected = if flag == 3 {
            RegistrationError::DuplicateOption
        } else {
            RegistrationError::InvalidReference
        };
        assert_eq!(error, Some(expected));
    }
}
