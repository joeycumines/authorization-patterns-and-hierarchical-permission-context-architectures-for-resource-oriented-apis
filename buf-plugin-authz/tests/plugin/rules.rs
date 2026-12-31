//! What each rule reports, through Buf itself.

use crate::support::{Report, Workspace, assert_reports, bare, buf, workspace};

const VALID: &str = "AUTHZ_VALID";
const STAYS_VALID: &str = "AUTHZ_STAYS_VALID";
const NO_DELETE: &str = "AUTHZ_RPC_NO_DELETE";
const EFFECT: &str = "AUTHZ_RPC_SAME_EFFECT";
const LEVEL: &str = "AUTHZ_RPC_SAME_IDEMPOTENCY_LEVEL";

const WIDGETS: &str = r#"syntax = "proto3";

package widgets.v1;

import "authz/v1/annotations.proto";
import "google/api/resource.proto";
import "google/longrunning/operations.proto";

service WidgetService {
  option (authz.v1.service) = {
    required: true
    imported_methods: {method: "google.longrunning.Operations/GetOperation" authz: {handler_policy: "operations"}}
    imported_methods: {method: "google.longrunning.Operations/ListOperations" unimplemented: true}
    imported_methods: {method: "google.longrunning.Operations/DeleteOperation" unimplemented: true}
    imported_methods: {method: "google.longrunning.Operations/CancelOperation" unimplemented: true}
    imported_methods: {method: "google.longrunning.Operations/WaitOperation" unimplemented: true}
  };

  rpc GetWidget(GetWidgetRequest) returns (Widget) {
    option (authz.v1.method).standard = {};
  }

  rpc InspectWidget(GetWidgetRequest) returns (Widget) {
    option (authz.v1.method).handler_policy = "inspect";
  }

  rpc ExportWidget(GetWidgetRequest) returns (google.longrunning.Operation) {
    option (authz.v1.method).requirements = {access_class: EXECUTE operation: "export" target_field: "name"};
    option (google.longrunning.operation_info) = {response_type: "Widget" metadata_type: "Widget"};
  }
}

service PlainService {
  rpc Ping(GetWidgetRequest) returns (Widget);
}

message Widget {
  option (google.api.resource) = {
    type: "widgets.example/Widget"
    pattern: "widgets/{widget}"
    plural: "widgets"
    singular: "widget"
  };
  string name = 1;
}

message GetWidgetRequest {
  string name = 1 [(google.api.resource_reference).type = "widgets.example/Widget"];
}
"#;

const PATH: &str = "api/widgets/v1/widgets.proto";
const GET: &str = "rpc GetWidget(GetWidgetRequest) returns (Widget) {";
const INSPECT: &str = "rpc InspectWidget(GetWidgetRequest) returns (Widget) {";
const EXPORT: &str = "rpc ExportWidget(GetWidgetRequest) returns (google.longrunning.Operation) {";
const PING: &str = "rpc Ping(GetWidgetRequest) returns (Widget)";
const SERVICE: &str = "service WidgetService {";
const STANDARD: &str = "option (authz.v1.method).standard = {};";
const INSPECT_POLICY: &str = "option (authz.v1.method).handler_policy = \"inspect\";";
const EXECUTE: &str = "option (authz.v1.method).requirements = {access_class: EXECUTE operation: \"export\" target_field: \"name\"};";
const READ_ONLY: &str = "option idempotency_level = NO_SIDE_EFFECTS;";
const IDEMPOTENT: &str = "option idempotency_level = IDEMPOTENT;";

fn widgets() -> Workspace {
    workspace(&[(PATH, WIDGETS)])
}

/// `widgets` with another line at the start of an RPC.
fn option(workspace: &Workspace, rpc: &str, line: &str) -> Workspace {
    match rpc.strip_suffix('{') {
        Some(_) => workspace.with(rpc, &format!("{rpc}\n    {line}")),
        None => workspace.with(&format!("{rpc};"), &format!("{rpc} {{\n    {line}\n  }}")),
    }
}

#[test]
fn valid_declarations_pass() {
    assert_reports(widgets().lint(), &[]);
    assert_reports(widgets().breaking(&widgets()), &[]);
}

#[test]
fn each_invalid_declaration_is_reported_where_it_is() {
    let invalid = widgets()
        .with(STANDARD, "")
        .with("operation: \"export\" ", "");
    let requirement =
        "option (authz.v1.method).requirements = {access_class: EXECUTE target_field: \"name\"};";
    let expected = |rule| {
        [
            (
                rule,
                requirement,
                "Invalid authorization declaration: authorization does not match the RPC shape.",
            ),
            (
                rule,
                GET,
                "Invalid authorization declaration: a required RPC declaration is missing.",
            ),
        ]
    };
    assert_reports(invalid.lint(), &expected(VALID));
    assert_reports(invalid.breaking(&widgets()), &expected(STAYS_VALID));
}

#[test]
fn a_declaration_that_no_api_has_is_reported() {
    let policy = "option (authz.v1.method).handler_policy = \"ping\";";
    let stray = option(&widgets(), PING, policy);
    let message = "This authorization declaration has no effect, because its service has no service option for authorization.";
    assert_reports(stray.lint(), &[(VALID, policy, message)]);

    let source = r#"syntax = "proto3";
package guards.v1;
import "authz/v1/annotations.proto";
import "authz/v1/field_guards.proto";
message Gear {
  string owner = 1 [(authz.v1.field) = {access_class: ADMIN operation: "setOwner"}];
}
"#;
    let guard =
        "string owner = 1 [(authz.v1.field) = {access_class: ADMIN operation: \"setOwner\"}];";
    let message = "This field guard has no effect, because no service has a service option for authorization.";
    let guards = workspace(&[("api/guards/v1/guards.proto", source)]);
    assert_reports(guards.lint(), &[(VALID, guard, message)]);
}

const GEARS: &str = r#"syntax = "proto3";

package gears.v1;

import "authz/v1/annotations.proto";
import "google/api/resource.proto";

service GearService {
  option (authz.v1.service) = {required: true};

  rpc GetGear(GetGearRequest) returns (Gear) {
    option (authz.v1.method).standard = {};
  }
}

service TurnService {
  option (authz.v1.service) = {required: true};

  rpc TurnGear(GetGearRequest) returns (Gear) {
    option (authz.v1.method).requirements = {access_class: UPDATE operation: "turn" target_field: "name"};
  }
}

message Gear {
  option (google.api.resource) = {
    type: "gears.example/Gear"
    pattern: "gears/{gear}"
    plural: "gears"
    singular: "gear"
  };
  string name = 1;
}

message GetGearRequest {
  string name = 1 [(google.api.resource_reference).type = "gears.example/Gear"];
}
"#;

/// Two APIs, one of which has two services, with the second in `module`.
fn both(module: &str) -> Workspace {
    let path = format!("{module}/gears/v1/gears.proto");
    workspace(&[(PATH, WIDGETS), (&path, GEARS)])
}

#[test]
fn a_fault_is_reported_once_and_only_for_its_api() {
    let invalid = both("api").with(
        "\"turn\" target_field: \"name\"",
        "\"turn\" target_field: \"gear\"",
    );
    let requirement = "option (authz.v1.method).requirements = {access_class: UPDATE operation: \"turn\" target_field: \"gear\"};";
    let message = "Invalid authorization declaration: authorization does not match the RPC shape.";
    assert_reports(invalid.lint(), &[(VALID, requirement, message)]);
    // The other API is still compared.
    let invalid = option(&invalid, INSPECT, READ_ONLY);
    assert_reports(
        invalid.breaking(&both("api")),
        &[
            (
                EFFECT,
                INSPECT_POLICY,
                &changed("InspectWidget", "effect", "UNKNOWN", "READ_ONLY"),
            ),
            (
                LEVEL,
                READ_ONLY,
                &tightened("InspectWidget", "NO_SIDE_EFFECTS"),
            ),
            (STAYS_VALID, requirement, message),
        ],
    );
}

/// What is said of a change to an RPC of the widget service.
fn changed(rpc: &str, what: &str, from: &str, to: &str) -> String {
    format!("RPC \"widgets.v1.WidgetService/{rpc}\" changed its {what} from {from} to {to}.")
}

fn tightened(rpc: &str, to: &str) -> String {
    changed(rpc, "idempotency level", "IDEMPOTENCY_UNKNOWN", to)
}

fn removed(rpc: &str, what: &str) -> String {
    format!("RPC \"widgets.v1.WidgetService/{rpc}\" {what}.")
}

#[test]
fn an_imported_module_is_not_checked() {
    // The first module imports the second, which is invalid.
    let import = "import \"google/longrunning/operations.proto\";";
    let invalid = both("gears")
        .with(
            import,
            &format!("{import}\nimport \"gears/v1/gears.proto\";"),
        )
        .with("rpc Ping(GetWidgetRequest)", "rpc Ping(gears.v1.Gear)")
        .with(
            "\"turn\" target_field: \"name\"",
            "\"turn\" target_field: \"gear\"",
        );
    assert_reports(invalid.lint_module("api"), &[]);
    assert_eq!(invalid.lint_module("gears").len(), 1);
}

/// One API can have services in several modules. It is checked with each.
#[test]
fn a_fault_in_an_imported_part_of_an_api_has_its_own_place() {
    let end = GEARS.find("service TurnService").unwrap();
    let rest = GEARS.find("message Gear {").unwrap();
    let service = GEARS[end..rest].to_owned();
    let start = "syntax = \"proto3\";\npackage gears.v1;\nimport \"authz/v1/annotations.proto\";\nimport \"gears/v1/gears.proto\";\n";
    let split = workspace(&[
        ("api/gears/v1/gears.proto", &GEARS.replace(&service, "")),
        ("more/gears/v1/turns.proto", &format!("{start}{service}")),
    ]);
    assert_reports(split.lint(), &[]);
    let invalid = split.with(STANDARD, "");
    let missing = "Invalid authorization declaration: a required RPC declaration is missing.";
    let get = "rpc GetGear(GetGearRequest) returns (Gear) {";
    for module in ["api", "more", ""] {
        assert_reports(invalid.lint_module(module), &[(VALID, get, missing)]);
    }
}

#[test]
fn a_module_without_authorization_passes() {
    let plain = r#"syntax = "proto2";
package plain.v1;
message Note { required string text = 1 [default = "none"]; }
service NoteService {
  rpc GetNote(Note) returns (Note);
}
"#;
    let plain = bare(&[("api/plain/v1/plain.proto", plain)]);
    assert_reports(plain.lint(), &[]);
    assert_reports(plain.breaking(&plain), &[]);
    // An RPC keeps its level even there.
    let note = "rpc GetNote(Note) returns (Note)";
    let message = "RPC \"plain.v1.NoteService/GetNote\" changed its idempotency level from IDEMPOTENCY_UNKNOWN to IDEMPOTENT.";
    assert_reports(
        option(&plain, note, IDEMPOTENT).breaking(&plain),
        &[(LEVEL, IDEMPOTENT, message)],
    );
}

/// Buf shows a report as text, too.
#[test]
fn a_report_has_a_line_and_a_column() {
    let invalid = widgets().with(STANDARD, "").write();
    let output = buf().arg("lint").arg(&invalid).output().unwrap();
    let line = 1 + WIDGETS[..WIDGETS.find(GET).unwrap()].matches('\n').count();
    let text = String::from_utf8(output.stdout).unwrap();
    let missing = "Invalid authorization declaration: a required RPC declaration is missing.";
    assert_eq!(text.lines().count(), 1);
    assert!(
        text.contains(&format!("/{PATH}:{line}:3:{missing}")),
        "{text}"
    );
}

/// Validation rules are such an import. Its fields have presence, and nothing
/// in a request refers to them.
#[test]
fn an_api_can_import_options_written_in_proto2() {
    let rules = r#"syntax = "proto2";
package rules.v1;
import "google/protobuf/descriptor.proto";
extend google.protobuf.FieldOptions { optional Rule rule = 72001; }
message Rule {
  optional bool required = 1;
  optional Mode mode = 2;
  enum Mode { STRICT = 1; }
  extensions 1000 to max;
}
"#;
    let import = "import \"google/api/resource.proto\";";
    let reference = "(google.api.resource_reference).type = \"widgets.example/Widget\"";
    let mut api = widgets()
        .with(
            import,
            &format!("{import}\nimport \"rules/v1/rules.proto\";"),
        )
        .with(
            reference,
            &format!("{reference}, (rules.v1.rule).required = true"),
        );
    api.files
        .insert("rules/rules/v1/rules.proto".to_owned(), rules.to_owned());
    assert_reports(api.lint(), &[]);
    let missing = "Invalid authorization declaration: a required RPC declaration is missing.";
    assert_reports(api.with(STANDARD, "").lint(), &[(VALID, GET, missing)]);
}

/// The options under another name and other numbers.
fn private() -> Workspace {
    let mut private = widgets()
        .with("authz.v1", "private.options.v1")
        .with("authz/v1/", "private/options/v1/")
        .with("51001", "70001")
        .with("51002", "70002")
        .with("51003", "70003");
    private.files = private
        .files
        .into_iter()
        .map(|(path, source)| (path.replace("authz/v1/", "private/options/v1/"), source))
        .collect();
    private.options = "{option_package: private.options.v1}".to_owned();
    private
}

#[test]
fn options_of_another_package_are_found_by_name() {
    assert_reports(private().lint(), &[]);
    let invalid = private().with("option (private.options.v1.method).standard = {};", "");
    let missing = "Invalid authorization declaration: a required RPC declaration is missing.";
    assert_reports(invalid.lint(), &[(VALID, GET, missing)]);
    let changes = option(&private(), INSPECT, READ_ONLY).breaking(&private());
    assert_eq!(changes.len(), 2, "{changes:?}");
}

#[test]
fn an_unknown_plugin_option_is_refused() {
    for (options, message) in [
        (
            "{option_packages: private.v1}",
            "unknown option option_packages",
        ),
        (
            "{option_package: true}",
            "option_package must be the name of a package",
        ),
    ] {
        let mut widgets = widgets();
        widgets.options = options.to_owned();
        let output = buf().arg("lint").arg(widgets.write()).output().unwrap();
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(
            !output.status.success() && error.contains(message),
            "{error}"
        );
    }
}

#[test]
fn an_rpc_keeps_its_declaration() {
    let required = "    required: true\n";
    let optional = widgets().with(required, "");
    // Without `required`, this is a valid API.
    assert_reports(
        optional.with(STANDARD, "").breaking(&optional),
        &[(
            NO_DELETE,
            GET,
            &removed("GetWidget", "no longer declares its authorization"),
        )],
    );
    // A policy counts as a declaration, although clients learn nothing from it.
    assert_reports(
        optional.with(INSPECT_POLICY, "").breaking(&optional),
        &[(
            NO_DELETE,
            INSPECT,
            &removed("InspectWidget", "no longer declares its authorization"),
        )],
    );
    // Declaring one is an addition.
    assert_reports(optional.breaking(&optional.with(STANDARD, "")), &[]);
}

#[test]
fn an_rpc_is_not_deleted() {
    let start = WIDGETS.find(GET).unwrap();
    let end = WIDGETS.find(INSPECT).unwrap();
    let deleted = widgets().with(&WIDGETS[start..end], "");
    let gone = removed("GetWidget", "was deleted");
    assert_reports(deleted.breaking(&widgets()), &[(NO_DELETE, SERVICE, &gone)]);
    assert_reports(widgets().breaking(&deleted), &[]);
}

#[test]
fn an_api_does_not_lose_its_rpcs() {
    let start = WIDGETS.find(SERVICE).unwrap();
    let options = &WIDGETS[start + SERVICE.len()..WIDGETS.find(GET).unwrap()];
    let service = &WIDGETS[start..WIDGETS.find("service PlainService").unwrap()];
    let operation =
        "RPC \"google.longrunning.Operations/GetOperation\" is no longer served by this API.";
    let all = |what| ["GetWidget", "InspectWidget", "ExportWidget"].map(|rpc| removed(rpc, what));
    // The service stays, but nothing says any longer that it is an API.
    let [get, inspect, export] = all("no longer declares its authorization");
    assert_reports(
        widgets().with(options, "\n").breaking(&widgets()),
        &[
            (NO_DELETE, STANDARD, &get),
            (NO_DELETE, INSPECT_POLICY, &inspect),
            (NO_DELETE, EXECUTE, &export),
            (NO_DELETE, SERVICE, operation),
        ],
    );
    // The service is gone. Its file is still there.
    let [get, inspect, export] = all("was deleted");
    let first = "syntax = \"proto3\";";
    assert_reports(
        widgets().with(service, "").breaking(&widgets()),
        &[
            (NO_DELETE, first, &get),
            (NO_DELETE, first, &inspect),
            (NO_DELETE, first, &export),
            (NO_DELETE, first, operation),
        ],
    );
}

#[test]
fn an_import_can_be_added_but_not_withdrawn() {
    let served = r#"authz: {handler_policy: "operations"}"#;
    let withdrawn = widgets().with(served, "unimplemented: true");
    let message =
        "RPC \"google.longrunning.Operations/GetOperation\" is no longer served by this API.";
    assert_reports(
        withdrawn.breaking(&widgets()),
        &[(NO_DELETE, SERVICE, message)],
    );
    assert_reports(widgets().breaking(&withdrawn), &[]);
}

/// An API decides by itself how it serves the RPCs of another one.
#[test]
fn an_import_from_another_api_is_checked_with_the_importer() {
    let listed = "imported_methods: {method: \"google.longrunning.Operations/ListOperations\"";
    let turn = "gears.v1.TurnService/TurnGear";
    let entry = |what: &str| format!("imported_methods: {{method: \"{turn}\" {what}}}");
    let policy = "authz: {handler_policy: \"turn\"}";
    let import = "import \"google/longrunning/operations.proto\";";
    let gears = "import \"gears/v1/gears.proto\";";
    for module in ["api", "gears"] {
        let served = both(module)
            .with(import, &format!("{import}\n{gears}"))
            .with("rpc Ping(GetWidgetRequest)", "rpc Ping(gears.v1.Gear)")
            .with(listed, &format!("{}\n    {listed}", entry(policy)));
        assert_reports(served.lint(), &[]);
        let withdrawn = served.with(&entry(policy), &entry("unimplemented: true"));
        let message = format!("RPC \"{turn}\" is no longer served by this API.");
        assert_reports(
            withdrawn.breaking(&served),
            &[(NO_DELETE, SERVICE, &message)],
        );
        let read = served.with(
            &entry(policy),
            &entry(&format!("{policy} no_side_effects: true")),
        );
        let message = format!("RPC \"{turn}\" changed its effect from UNKNOWN to READ_ONLY.");
        assert_reports(read.breaking(&served), &[(EFFECT, SERVICE, &message)]);
        // The two APIs lose it, each in its own way.
        let start = GEARS.find("  rpc TurnGear").unwrap();
        let rest = GEARS.find("message Gear {").unwrap();
        let deleted = served
            .with(&GEARS[start..rest], "}\n")
            .with(&entry(policy), "");
        assert_reports(
            deleted.breaking(&served),
            &[
                (
                    NO_DELETE,
                    SERVICE,
                    &format!("RPC \"{turn}\" is no longer served by this API."),
                ),
                (
                    NO_DELETE,
                    "service TurnService {",
                    &format!("RPC \"{turn}\" was deleted."),
                ),
            ],
        );
    }
}

/// The level of an RPC can follow what its own API says about its effect,
/// although another API that imports it says less.
#[test]
fn an_importer_does_not_decide_the_level_of_an_rpc() {
    let imports = "option (authz.v1.service) = {
    required: true
    imported_methods: {method: \"widgets.v1.WidgetService/GetWidget\" authz: {handler_policy: \"get\"}}
    imported_methods: {method: \"widgets.v1.WidgetService/InspectWidget\" unimplemented: true}
    imported_methods: {method: \"widgets.v1.WidgetService/ExportWidget\" unimplemented: true}
  };

  rpc GetGear(";
    let import = "package gears.v1;\n";
    let before = both("api")
        .with(
            "option (authz.v1.service) = {required: true};\n\n  rpc GetGear(",
            imports,
        )
        .with(
            import,
            &format!("{import}\nimport \"widgets/v1/widgets.proto\";\n"),
        );
    assert_reports(before.lint(), &[]);
    let message = changed("GetWidget", "effect", "UNKNOWN", "READ_ONLY");
    assert_reports(
        option(&before, GET, READ_ONLY).breaking(&before),
        &[(EFFECT, "service GearService {", &message)],
    );
}

#[test]
fn an_rpc_keeps_its_effect() {
    // From requirements.
    let delete = EXECUTE.replace("EXECUTE", "DELETE");
    let destructive = widgets().with(EXECUTE, &delete);
    let message = changed("ExportWidget", "effect", "MUTATING", "DESTRUCTIVE");
    assert_reports(
        destructive.breaking(&widgets()),
        &[(EFFECT, &delete, &message)],
    );
    let message = changed("ExportWidget", "effect", "DESTRUCTIVE", "MUTATING");
    assert_reports(
        widgets().breaking(&destructive),
        &[(EFFECT, EXECUTE, &message)],
    );
    // From an import.
    let served = r#"authz: {handler_policy: "operations"}"#;
    let read = widgets().with(served, &format!("{served} no_side_effects: true"));
    let imported = |from: &str, to: &str| {
        format!(
            "RPC \"google.longrunning.Operations/GetOperation\" changed its effect from {from} to {to}."
        )
    };
    let message = imported("UNKNOWN", "READ_ONLY");
    assert_reports(read.breaking(&widgets()), &[(EFFECT, SERVICE, &message)]);
    let message = imported("READ_ONLY", "UNKNOWN");
    assert_reports(widgets().breaking(&read), &[(EFFECT, SERVICE, &message)]);
}

/// Every step between two levels, on RPCs whose effect stays as it is, whose
/// effect follows the level, and that declare nothing.
#[test]
fn an_rpc_promises_no_less_and_nothing_that_its_effect_denies() {
    const LEVELS: [(&str, &str); 3] = [
        ("IDEMPOTENCY_UNKNOWN", ""),
        ("IDEMPOTENT", IDEMPOTENT),
        ("NO_SIDE_EFFECTS", READ_ONLY),
    ];
    let level = |rpc, line| match line {
        "" => widgets(),
        line => option(&widgets(), rpc, line),
    };
    let allowed = [
        // READ_ONLY whatever the level is.
        (GET, "GetWidget", vec![(0, 1), (0, 2), (1, 2)]),
        // MUTATING whatever the level is.
        (EXPORT, "ExportWidget", vec![(0, 1)]),
        // READ_ONLY with NO_SIDE_EFFECTS, and otherwise UNKNOWN.
        (INSPECT, "InspectWidget", vec![(0, 1)]),
        (PING, "", vec![]),
    ];
    for (rpc, name, allowed) in allowed {
        let versions = LEVELS.map(|(_, line)| level(rpc, line));
        for (from, before) in versions.iter().enumerate() {
            for (to, after) in versions.iter().enumerate() {
                let found = after.breaking(before);
                let found: Vec<_> = found.iter().filter(|(rule, _, _)| rule == LEVEL).collect();
                if from == to || allowed.contains(&(from, to)) {
                    assert_eq!(found, Vec::<&Report>::new(), "{rpc}: {from} to {to}");
                    continue;
                }
                let line = match LEVELS[to].1 {
                    "" if rpc == PING => "rpc Ping(GetWidgetRequest) returns (Widget);",
                    "" => rpc,
                    line => line,
                };
                let (from, to) = (LEVELS[from].0, LEVELS[to].0);
                let message = match name {
                    "" => format!(
                        "RPC \"widgets.v1.PlainService/Ping\" changed its idempotency level from {from} to {to}."
                    ),
                    name => changed(name, "idempotency level", from, to),
                };
                let expected = (LEVEL.to_owned(), line.to_owned(), message);
                assert_eq!(found, [&expected], "{rpc}: {from} to {to}");
            }
        }
    }
}

#[test]
fn the_level_rule_can_replace_the_one_of_buf() {
    let tightened = |rules: &str| {
        let mut after = option(&widgets(), GET, IDEMPOTENT);
        after.breaking = rules.to_owned();
        after.breaking(&widgets())
    };
    let both = tightened("  use: [FILE, AUTHZ]\n");
    let rules: Vec<_> = both.iter().map(|(rule, _, _)| rule.as_str()).collect();
    assert_eq!(rules, ["RPC_SAME_IDEMPOTENCY_LEVEL"]);
    let ours = tightened("  use: [FILE, AUTHZ]\n  except: [RPC_SAME_IDEMPOTENCY_LEVEL]\n");
    assert_reports(ours, &[]);
}

#[test]
fn adopting_the_declarations_breaks_nothing() {
    let before = option(&widgets(), GET, READ_ONLY);
    let mut plain = before.clone();
    let source = plain.files.get_mut(PATH).unwrap();
    let mut kept = String::new();
    let mut skipping = false;
    for line in source.lines() {
        skipping |= line.contains("option (authz.v1.service)");
        if !skipping && !line.contains("authz") {
            kept.push_str(line);
            kept.push('\n');
        }
        skipping &= line != "  };";
    }
    *source = kept;
    assert_reports(before.breaking(&plain), &[]);
}
