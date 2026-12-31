//! Where descriptors are wrong, and what the files of one module declare.

use crate::support::{desc::*, *};
use crate::trace::worlds::api::wire::{chunks, text as read_text};
use authz::descriptor::{
    AuthzExtensions, Catalog, Diagnostic, Idempotency, Module, Place, RegistrationError,
};

const SERVICE: &str = "etag.v1.WidgetService";
const EXTENSIONS: AuthzExtensions = AuthzExtensions::REFERENCE;
const GADGET: &str = "other.example/Gadget";

/// Follow a source path through the descriptors themselves, and name what is
/// there: `file: Message.field` and then the option, if it goes on to one.
fn follow(descriptors: &[u8], place: &Place) -> String {
    let mut files = chunks(descriptors, 1);
    if place.path.is_empty() {
        return place.file.clone();
    }
    let mut at = files.find(|file| read_text(file, 1) == place.file).unwrap();
    let (mut kind, mut names) = ("file", Vec::new());
    let mut steps = place.path.iter().map(|step| u32::try_from(*step).unwrap());
    while let Some(tag) = steps.next() {
        let step = steps.next().unwrap();
        let next = match (kind, tag) {
            ("file", 4) | ("message", 3) => "message",
            ("file", 6) => "service",
            ("message", 2) => "field",
            ("service", 2) => "method",
            ("option", 3) => "entry",
            ("message", 7) | ("service", 3) | ("method", 4) | ("field", 8) => "option",
            _ => panic!("{:?} leads nowhere from a {kind}", place.path),
        };
        kind = next;
        if kind == "option" {
            at = chunks(at, tag)
                .find_map(|options| chunks(options, step).next())
                .unwrap();
            names.push(format!("({step})"));
        } else {
            at = chunks(at, tag).nth(step as usize).unwrap();
            names.push(read_text(at, 1).to_owned());
        }
    }
    format!("{}: {}", place.file, names.join(" "))
}

/// The faults, each with what its place leads to.
fn faults(descriptors: &[u8]) -> Vec<(RegistrationError, String)> {
    let refused = Catalog::interpret(descriptors, SERVICE).err();
    match Catalog::diagnose(descriptors, SERVICE, EXTENSIONS) {
        Ok(_) => {
            assert_eq!(refused, None);
            Vec::new()
        }
        Err(found) => {
            let known = |fault: &Diagnostic| Some(fault.error) == refused;
            assert!(found.iter().any(known), "{refused:?} is missing");
            let found = found.iter();
            found
                .map(|fault| (fault.error, follow(descriptors, &fault.place)))
                .collect()
        }
    }
}

fn assert_faults(descriptors: &[u8], expected: &[(RegistrationError, &str)]) {
    let found = faults(descriptors);
    let found: Vec<_> = found.iter().map(|(e, at)| (*e, at.as_str())).collect();
    assert_eq!(found, expected);
}

fn get(name: &str, options: Option<Vec<u8>>) -> Vec<u8> {
    let options: Vec<_> = options
        .map(|authz| rec(4, &method_options(authz)))
        .into_iter()
        .collect();
    rpc_def(
        name,
        ".etag.v1.GetWidgetRequest",
        ".etag.v1.Widget",
        &options,
        &[],
    )
}

/// An API file with these messages beside those of a Get, and these methods.
fn api(options: Vec<u8>, messages: &[Vec<u8>], methods: &[Vec<u8>]) -> Vec<u8> {
    let request = message_def("GetWidgetRequest", &[name_request_field()], &[]);
    let mut parts = vec![rec(4, &widget_message()), rec(4, &request)];
    parts.extend(messages.iter().map(|message| rec(4, message)));
    parts.push(rec(
        6,
        &service_def("WidgetService", &[rec(3, &options)], methods),
    ));
    let imports = [
        "authz/v1/annotations.proto",
        "google/api/resource.proto",
        "google/longrunning/operations.proto",
    ];
    proto3_file("api.proto", "etag.v1", &imports, &parts)
}

fn set(files: Vec<Vec<u8>>) -> Vec<u8> {
    let mut all = base_files();
    all.push(operations_proto());
    all.extend(files);
    file_set(&all)
}

fn typed(name: &str, ty: &str, pattern: &str, plural: &str, extras: &[Vec<u8>]) -> Vec<u8> {
    let mut options = vec![rec(7, &resource_options(ty, pattern, plural))];
    options.extend_from_slice(extras);
    message_def(name, &[field_def("name", 1, 9, &[])], &options)
}

#[test]
fn valid_descriptors_have_no_faults() {
    let set = set(vec![api(
        service_options(DOMAIN, true),
        &[],
        &[get("GetWidget", Some(standard(&[])))],
    )]);
    let catalog = Catalog::diagnose(&set, SERVICE, EXTENSIONS).unwrap();
    assert_eq!(catalog.methods().len(), 1);
}

/// One mistake must not hide the next. Good methods between them do not count.
#[test]
fn every_faulty_method_is_named() {
    let unknown = requirements(&[requirement(1, "peek", Some("missing"), None, &[])]);
    let set = set(vec![api(
        service_options(DOMAIN, true),
        &[],
        &[
            get("FetchWidget", Some(standard(&[]))),
            get("GetWidget", Some(standard(&[]))),
            get("PeekWidget", Some(unknown)),
            get("ScanWidget", None),
            get("ReadWidget", Some(msg(&[]))),
        ],
    )]);
    assert_faults(
        &set,
        &[
            (
                RegistrationError::InvalidMethodShape,
                "api.proto: WidgetService FetchWidget (51001)",
            ),
            (
                RegistrationError::InvalidMethodShape,
                "api.proto: WidgetService PeekWidget (51001)",
            ),
            (
                RegistrationError::MissingDeclaration,
                "api.proto: WidgetService ScanWidget",
            ),
            (
                RegistrationError::AmbiguousDeclaration,
                "api.proto: WidgetService ReadWidget (51001)",
            ),
        ],
    );
}

/// The types come before the methods that use them. Nested ones count from
/// the message that they are in.
#[test]
fn faulty_types_are_found_where_they_are_nested() {
    let plain = |name: &str| rec(3, &message_def(name, &[], &[]));
    let deep = typed("Deep", "widgets.example/Deep", "deeps/{deep}", "", &[]);
    let inner = message_def("Inner", &[], &[plain("One"), plain("Two"), rec(3, &deep)]);
    let outer = message_def("Outer", &[], &[plain("Zero"), rec(3, &inner)]);
    let gear = typed(
        "Gear",
        "widgets.example/Gear",
        "gears//{gear}",
        "gears",
        &[],
    );
    let set = set(vec![api(
        service_options(DOMAIN, true),
        &[outer, gear],
        &[get("FetchWidget", Some(standard(&[])))],
    )]);
    assert_faults(
        &set,
        &[
            (RegistrationError::InvalidPattern, "api.proto: Gear (1053)"),
            (
                RegistrationError::ConflictingPlural,
                "api.proto: Outer Inner Deep (1053)",
            ),
        ],
    );
}

/// Nobody reads more, and a hostile set must not make this take long.
#[test]
fn a_list_of_faults_ends_at_a_thousand() {
    let faulty = |i: usize| message_def(&format!("M{i}"), &[], &[rec(7, &rec(1053, &[]))]);
    let types: Vec<_> = (0..100_000).map(faulty).collect();
    let methods = [get("GetWidget", Some(standard(&[])))];
    let set = set(vec![api(service_options(DOMAIN, true), &types, &methods)]);
    let found = Catalog::diagnose(&set, SERVICE, AuthzExtensions::REFERENCE);
    let found = found.err().unwrap();
    assert_eq!(found.len(), 1_000);
    for i in [0, 999] {
        let at = follow(&set, &found[i].place);
        assert_eq!(at, format!("api.proto: M{i} (1053)"));
    }
}

#[test]
fn a_faulty_service_option_is_named() {
    for (options, at) in [
        (
            service_options("Widgets", true),
            "api.proto: WidgetService (51002)",
        ),
        (
            service_imported(DOMAIN, &[("Operations", None, false, true)]),
            "api.proto: WidgetService (51002)",
        ),
    ] {
        let set = set(vec![api(
            options,
            &[],
            &[get("GetWidget", Some(standard(&[])))],
        )]);
        let found = faults(&set);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].1, at);
    }
}

#[test]
fn a_misplaced_field_guard_is_named() {
    let guard = rec(8, &field_authz(1, "setOwner"));
    let owner = field_def("owner", 2, 9, &[guard]);
    let stray = message_def("Stray", &[field_def("name", 1, 9, &[]), owner], &[]);
    let set = set(vec![api(
        service_options(DOMAIN, true),
        &[stray],
        &[get("GetWidget", Some(standard(&[])))],
    )]);
    let at = "api.proto: Stray owner (51003)";
    assert_faults(&set, &[(RegistrationError::InvalidField, at)]);
}

#[test]
fn a_faulty_import_is_named_by_its_entry() {
    let entry = "google.longrunning.Operations/GetOperation";
    let entries = [
        (entry, None, false, true),
        ("google.longrunning.Operations/Missing", None, false, true),
        ("missing.v1.Service/Get", None, false, true),
    ];
    let set = set(vec![api(
        service_imported(DOMAIN, &entries),
        &[],
        &[get("GetWidget", Some(standard(&[])))],
    )]);
    let option = "api.proto: WidgetService (51002)";
    let missing = RegistrationError::InvalidReference;
    assert_faults(
        &set,
        &[
            (
                missing,
                &format!("{option} google.longrunning.Operations/Missing"),
            ),
            (missing, &format!("{option} missing.v1.Service/Get")),
            // The service that has to list every RPC of the missing one.
            (missing, option),
        ],
    );
}

/// Only a method option can declare an RPC of the API's own services.
#[test]
fn an_import_of_a_method_of_the_same_api_is_named() {
    let turn = rpc_def(
        "Turn",
        ".gears.Gear",
        ".gears.Gear",
        &[rec(4, &method_options(handler_policy("turn")))],
        &[],
    );
    let gears = second(
        "gears",
        service_options(DOMAIN, true),
        "widgets.example/Gear",
        &[turn],
    );
    let policy = || Some(handler_policy("self"));
    for own in ["etag.v1.WidgetService/GetWidget", "gears.GearService/Turn"] {
        let widgets = api(
            service_imported(DOMAIN, &[(own, policy(), false, false)]),
            &[],
            &[get("GetWidget", Some(standard(&[])))],
        );
        let at = format!("api.proto: WidgetService (51002) {own}");
        assert_faults(
            &set(vec![gears.clone(), widgets]),
            &[(RegistrationError::DuplicateOption, &at)],
        );
    }
}

#[test]
fn an_import_that_is_not_listed_is_missing_from_the_required_service() {
    let operation = rpc_def(
        "GetWidget",
        ".etag.v1.GetWidgetRequest",
        ".google.longrunning.Operation",
        &[rec(4, &method_options(handler_policy("start")))],
        &[],
    );
    let set = set(vec![api(service_options(DOMAIN, true), &[], &[operation])]);
    let at = "api.proto: WidgetService (51002)";
    assert_faults(&set, &[(RegistrationError::MissingDeclaration, at)]);
}

/// Each method is valid alone.
#[test]
fn the_later_of_two_methods_that_disagree_is_named() {
    let peek = |class| requirements(&[requirement(class, "peek", None, None, &[])]);
    let set = set(vec![api(
        service_options(DOMAIN, true),
        &[],
        &[
            get("PeekWidget", Some(peek(1))),
            get("GlanceWidget", Some(peek(3))),
        ],
    )]);
    let at = "api.proto: WidgetService GlanceWidget (51001)";
    assert_faults(&set, &[(RegistrationError::ConflictingPermission, at)]);
}

#[test]
fn a_method_that_uses_an_undefined_or_disputed_type_is_named() {
    let gadget = |name: &str, pattern| {
        let definition = rec(8, &resource_options(GADGET, pattern, "gadgets"));
        proto3_file(name, name, &["google/api/resource.proto"], &[definition])
    };
    let inspect = requirements(&[requirement(1, "inspect", None, None, &[])]);
    let field = field_def("name", 1, 9, &[rec(8, &resource_reference(GADGET))]);
    let request = message_def("InspectRequest", &[field], &[]);
    let options = [rec(4, &method_options(inspect))];
    let rpc = rpc_def(
        "Inspect",
        ".etag.v1.InspectRequest",
        ".etag.v1.Widget",
        &options,
        &[],
    );
    let file = api(
        service_options(DOMAIN, true),
        &[request],
        &[get("GetWidget", Some(standard(&[]))), rpc],
    );
    let at = "api.proto: WidgetService Inspect (51001)";
    let none = set(vec![file.clone()]);
    assert_faults(&none, &[(RegistrationError::InvalidReference, at)]);
    let two = set(vec![gadget("one", "a/{a}"), gadget("two", "b/{b}"), file]);
    assert_faults(&two, &[(RegistrationError::ConflictingResource, at)]);
}

/// Files that cannot be read, and only those.
#[test]
fn unreadable_files_are_named() {
    let bad = |name: &str| msg(&[str_field(1, name), str_field(12, "proto4")]);
    let good = proto3_file("good.proto", "good", &[], &[]);
    let set = file_set(&[bad("one.proto"), good, bad("two.proto")]);
    let unknown = RegistrationError::UnsupportedEdition;
    assert_faults(&set, &[(unknown, "one.proto"), (unknown, "two.proto")]);
}

#[test]
fn a_set_as_a_whole_can_be_at_fault() {
    let one = proto3_file("one.proto", "one", &[], &[]);
    for (descriptors, error) in [
        (vec![0xff], RegistrationError::MalformedDescriptor),
        (
            file_set(&[one.clone(), one]),
            RegistrationError::InvalidImport,
        ),
        (set(Vec::new()), RegistrationError::MissingService),
    ] {
        assert_faults(&descriptors, &[(error, "")]);
    }
}

fn second(package: &str, option: Vec<u8>, ty: &str, methods: &[Vec<u8>]) -> Vec<u8> {
    let name = format!("{package}.proto");
    let imports = ["authz/v1/annotations.proto", "google/api/resource.proto"];
    let gear = typed("Gear", ty, "gears/{gear}", "gears", &[]);
    let service = service_def("GearService", &[rec(3, &option)], methods);
    proto3_file(&name, package, &imports, &[rec(4, &gear), rec(6, &service)])
}

/// Services of one logical name are one API, wherever their files are. What
/// is wrong with another API is not this one's fault.
#[test]
fn faults_of_siblings_count_and_those_of_other_apis_do_not() {
    let rpc = rpc_def("Turn", ".gears.Gear", ".gears.Gear", &[], &[]);
    let first = || {
        api(
            service_options(DOMAIN, true),
            &[],
            &[get("GetWidget", Some(standard(&[])))],
        )
    };
    let sibling = second(
        "gears",
        service_options(DOMAIN, true),
        "widgets.example/Gear",
        std::slice::from_ref(&rpc),
    );
    let set_of_two = set(vec![sibling, first()]);
    let at = "gears.proto: GearService Turn";
    assert_faults(&set_of_two, &[(RegistrationError::MissingDeclaration, at)]);
    let other = second(
        "gears",
        service_options("", true),
        "gears.example/Gear",
        &[rpc],
    );
    assert_faults(&set(vec![other, first()]), &[]);
}

fn names(names: &[&str]) -> Vec<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

/// A module's own services by API, whatever else the set needs to be complete.
#[test]
fn a_module_groups_its_services_by_api() {
    let methods = [
        get("GetWidget", Some(standard(&[]))),
        get("ScanWidget", None),
    ];
    let first = api(service_options("", false), &[], &methods);
    let sibling = second(
        "gears",
        service_options(DOMAIN, true),
        "widgets.example/Gear",
        &[],
    );
    let other = second(
        "wheels",
        service_options("", true),
        "wheels.example/Gear",
        &[],
    );
    let broken = second("odd", service_options("Odd", true), "odd.example/Gear", &[]);
    let set = set(vec![first, sibling, other, broken]);
    let read = |files: &[&str]| Module::read(&set, Some(EXTENSIONS), &names(files)).unwrap();
    let apis = |files: &[&str]| -> Vec<(Option<String>, Vec<String>)> {
        let module = read(files);
        let apis = module.apis.into_iter();
        apis.map(|api| (api.api_service, api.services)).collect()
    };
    assert_eq!(
        apis(&["api.proto", "gears.proto", "wheels.proto", "odd.proto"]),
        [
            (Some(DOMAIN.into()), names(&[SERVICE, "gears.GearService"])),
            (
                Some("wheels.example".into()),
                names(&["wheels.GearService"])
            ),
            (None, names(&["odd.GearService"])),
        ]
    );
    assert_eq!(apis(&["gears.proto"]).len(), 1);
    assert_eq!(apis(&["google/longrunning/operations.proto"]), []);
    let module = read(&["api.proto"]);
    let rpcs: Vec<_> = module
        .rpcs
        .iter()
        .map(|rpc| (rpc.rpc.as_str(), rpc.declared))
        .collect();
    assert_eq!(
        rpcs,
        [
            ("etag.v1.WidgetService/GetWidget", true),
            ("etag.v1.WidgetService/ScanWidget", false),
        ]
    );
    assert!(module.orphans.is_empty());
    let places: Vec<_> = module
        .rpcs
        .iter()
        .map(|rpc| follow(&set, &rpc.place))
        .collect();
    assert_eq!(
        places,
        [
            "api.proto: WidgetService GetWidget (51001)",
            "api.proto: WidgetService ScanWidget",
        ]
    );
}

/// No API takes the options of a service without `ServiceAuthz` into account.
#[test]
fn options_outside_every_api_are_orphans() {
    let guard = rec(8, &field_authz(1, "setOwner"));
    let stray = message_def("Stray", &[field_def("owner", 1, 9, &[guard])], &[]);
    let methods = [
        get("GetWidget", Some(standard(&[]))),
        get("ScanWidget", None),
    ];
    let orphans = |files: Vec<Vec<u8>>, of: &[&str]| -> Vec<String> {
        let set = set(files);
        let module = Module::read(&set, Some(EXTENSIONS), &names(of)).unwrap();
        assert!(module.rpcs.iter().all(|rpc| !rpc.declared));
        module
            .orphans
            .iter()
            .map(|place| follow(&set, place))
            .collect()
    };
    let file = || api(Vec::new(), std::slice::from_ref(&stray), &methods);
    let method = "api.proto: WidgetService GetWidget (51001)";
    let field = "api.proto: Stray owner (51003)";
    assert_eq!(orphans(vec![file()], &["api.proto"]), [method, field]);
    assert!(orphans(vec![file()], &["other.proto"]).is_empty());
    // Interpreting the other API is what judges the guard now.
    let other = second(
        "gears",
        service_options("", true),
        "gears.example/Gear",
        &[],
    );
    assert_eq!(orphans(vec![file(), other], &["api.proto"]), [method]);
}

#[test]
fn an_omitted_idempotency_level_is_the_unknown_one() {
    let with = |name: &str, options: Vec<u8>| {
        rpc_def(
            name,
            ".etag.v1.GetWidgetRequest",
            ".etag.v1.Widget",
            &[options],
            &[],
        )
    };
    let methods = [
        get("One", None),
        with("Two", rec(4, &num(34, 0))),
        with("Three", rec(4, &num(34, 1))),
        with("Four", rec(4, &num(34, 2))),
        with("Five", rec(4, &num(34, 9))),
    ];
    let set = set(vec![api(Vec::new(), &[], &methods)]);
    // These need no declarations at all, not even of the options.
    let module = Module::read(&set, None, &names(&["api.proto"])).unwrap();
    let levels: Vec<_> = module.rpcs.iter().map(|rpc| rpc.idempotency).collect();
    assert_eq!(
        levels,
        [
            Idempotency::Unknown,
            Idempotency::Unknown,
            Idempotency::NoSideEffects,
            Idempotency::Idempotent,
            Idempotency::Other(9),
        ]
    );
}

#[test]
fn a_module_that_cannot_be_read_says_why() {
    let bad = msg(&[str_field(1, "one.proto"), str_field(12, "proto4")]);
    let found = Module::read(&file_set(&[bad]), None, &[]).err().unwrap();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].error, RegistrationError::UnsupportedEdition);
    assert_eq!(found[0].place.file, "one.proto");
    let files = file_set(&[metadata_file()]);
    let found = Module::read(&files, Some(EXTENSIONS), &[]).err().unwrap();
    assert_eq!(found[0].error, RegistrationError::InvalidExtension);
}

/// An organization can register a copy of the options under its own numbers.
#[test]
fn the_numbers_of_the_options_follow_from_their_package() {
    let files = |field| {
        let options = annotation_declarations("acme.authz.v1", 60_001, 60_002, field);
        file_set(&[metadata_file(), options])
    };
    let numbers = |set: &[u8], package| {
        let found = AuthzExtensions::find(set, package).unwrap();
        found.map(|found| (found.method, found.service, found.field))
    };
    let guarded = files(Some(60_003));
    let expected = Some((60_001, 60_002, Some(60_003)));
    assert_eq!(numbers(&guarded, "acme.authz.v1"), expected);
    assert_eq!(numbers(&guarded, "authz.v1"), None);
    let core = files(None);
    assert_eq!(
        numbers(&core, "acme.authz.v1"),
        Some((60_001, 60_002, None))
    );
    let half = proto3_file(
        "half.proto",
        "half",
        &[],
        &[rec(
            7,
            &extension_def("method", "google.protobuf.MethodOptions", 60_001, ".half.M"),
        )],
    );
    let refused = AuthzExtensions::find(&file_set(&[half]), "half").err();
    assert_eq!(refused, Some(RegistrationError::InvalidExtension));
}

#[test]
fn a_diagnostic_reads_as_its_file_and_its_error() {
    let mut fault = Diagnostic {
        error: RegistrationError::UnresolvedType,
        place: Place {
            file: "api.proto".into(),
            path: vec![4, 0],
        },
    };
    let error = RegistrationError::UnresolvedType.to_string();
    assert_eq!(fault.to_string(), format!("api.proto: {error}"));
    fault.place.file.clear();
    assert_eq!(fault.to_string(), error);
}
