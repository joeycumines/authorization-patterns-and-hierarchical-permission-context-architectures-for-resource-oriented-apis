//! The text that `buf-plugin-authz review` prints.

use crate::support::{PLUGIN, Workspace, workspace};
use std::fs;
use std::process::Command;

const GEARS: &str = r#"syntax = "proto3";

package gears.v1;

import "authz/v1/annotations.proto";
import "authz/v1/field_guards.proto";
import "google/api/resource.proto";
import "google/protobuf/field_mask.proto";

service GearService {
  option (authz.v1.service) = {required: true};

  rpc GetGear(GetGearRequest) returns (Gear) {
    option (authz.v1.method).standard = {};
  }

  rpc ListGears(ListGearsRequest) returns (ListGearsResponse) {
    option (authz.v1.method).standard = {wildcard_variables: "box"};
  }

  rpc UpdateGear(UpdateGearRequest) returns (Gear) {
    option (authz.v1.method).standard = {};
  }

  // More RPCs.

  rpc GetSelf(GetGearRequest) returns (Gear) {
    option (authz.v1.method).handler_policy = "self";
  }
}

message Gear {
  option (google.api.resource) = {
    type: "gears.example/Gear"
    pattern: "boxes/{box}/gears/{gear}"
    plural: "gears"
    singular: "gear"
  };
  string name = 1;
  string owner = 2 [(authz.v1.field) = {access_class: ADMIN operation: "setOwner"}];
}

message GetGearRequest {
  string name = 1 [(google.api.resource_reference).type = "gears.example/Gear"];
}

message ListGearsRequest {
  string parent = 1 [(google.api.resource_reference).child_type = "gears.example/Gear"];
  int32 page_size = 2;
  string page_token = 3;
}

message ListGearsResponse {
  repeated Gear gears = 1;
  string next_page_token = 2;
}

message UpdateGearRequest {
  Gear gear = 1;
  google.protobuf.FieldMask update_mask = 2;
}
"#;

const TURN: &str = r#"rpc TurnGear(GetGearRequest) returns (Gear) {
    option (authz.v1.method).requirements = {access_class: UPDATE operation: "update" target_field: "name"};
  }

  rpc PeekGear(GetGearRequest) returns (Gear) {
    option (authz.v1.method).requirements = {access_class: READ operation: "peek" target_field: "name"};
  }

  rpc CopyGear(GetGearRequest) returns (Gear) {
    option (authz.v1.method) = {
      requirements: {access_class: READ operation: "get" target_field: "name"}
      requirements: {access_class: EXECUTE operation: "copy" target_field: "name"}
    };
  }
"#;

const ROLES: &str = r#"{
  "viewer": [{"resource_type": "*", "class": "READ"}],
  "mechanic": [
    {"resource_type": "gears.example/Gear", "class": "UPDATE"},
    {"resource_type": "gears.example/Gear", "operation": "get"},
    {"resource_type": "gears.example/Gear", "class": "EXECUTE"}
  ]
}"#;

/// The images and the roles, as files.
fn save(images: &[&Workspace], roles: &str) -> Vec<String> {
    let mut paths = Vec::new();
    for image in images {
        let path = image.write().join("image.binpb");
        fs::write(&path, image.build()).unwrap();
        paths.push(path.to_str().unwrap().to_owned());
    }
    let path = paths[0].replace("image.binpb", "roles.json");
    fs::write(&path, roles).unwrap();
    paths.push(path);
    paths
}

/// What it prints, and why it fails if it does.
fn review(args: &[&str]) -> (String, String) {
    let output = Command::new(PLUGIN)
        .arg("review")
        .args(args)
        .output()
        .unwrap();
    assert_eq!(output.status.success(), output.stderr.is_empty());
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (text(output.stdout), text(output.stderr))
}

fn gears() -> Workspace {
    workspace(&[("api/gears/v1/gears.proto", GEARS)])
}

#[test]
fn a_first_release_is_shown_in_full() {
    let paths = save(&[&gears()], ROLES);
    let (text, error) = review(&["--roles", &paths[1], &paths[0]]);
    assert_eq!(error, "");
    let expected = "\
API gears.example: gears.v1.GearService

RPCs
  gears.v1.GearService/GetGear  READ_ONLY
    needs gears.get (READ on gears.example/Gear) at name
  gears.v1.GearService/ListGears  READ_ONLY
    needs gears.list (READ on gears.example/Gear) at parent
  gears.v1.GearService/UpdateGear  MUTATING
    needs gears.update (UPDATE on gears.example/Gear) at gear.name
  gears.v1.GearService/GetSelf  UNKNOWN
    is decided by policy self

The server provides
  gears.v1.GearService/ListGears: results for every box at once
  gears.v1.GearService/UpdateGear: writes of owner need gears.setOwner
  gears.v1.GearService/GetSelf: policy self

Role mechanic
  UPDATE on gears.example/Gear
    + gears.update
    + gears.v1.GearService/UpdateGear
  get on gears.example/Gear
    + gears.get
    + gears.v1.GearService/GetGear
  EXECUTE on gears.example/Gear
    selects nothing

Role viewer
  READ on *
    + gears.get
    + gears.list
    + gears.v1.GearService/GetGear
    + gears.v1.GearService/ListGears
";
    assert_eq!(text, expected);
}

/// The part from the changes on.
fn changes(before: &Workspace, after: &Workspace, roles: &str) -> (String, String) {
    let paths = save(&[before, after], roles);
    let (text, error) = review(&["--against", &paths[0], "--roles", &paths[2], &paths[1]]);
    let start = text.find("Changes\n").unwrap();
    (text[start..].to_owned(), error)
}

#[test]
fn a_new_rpc_shows_which_roles_can_call_it() {
    let after = gears().with("// More RPCs.\n", TURN);
    let (text, error) = changes(&gears(), &after, ROLES);
    assert_eq!(error, "");
    // TurnGear needs no new key, and CopyGear needs two selectors.
    let expected = "\
Changes
  + gears.v1.GearService/TurnGear
  + gears.v1.GearService/PeekGear
  + gears.v1.GearService/CopyGear
  + gears.peek
  + gears.copy

Role mechanic
  UPDATE on gears.example/Gear
    + gears.v1.GearService/TurnGear
  get on gears.example/Gear
    selects the same as before
  EXECUTE on gears.example/Gear
    + gears.copy
  together
    + gears.v1.GearService/CopyGear

Role viewer
  READ on *
    + gears.peek
    + gears.v1.GearService/PeekGear
";
    assert_eq!(text, expected);
}

#[test]
fn what_a_release_edits_or_removes_is_shown() {
    let before = gears().with("// More RPCs.\n", TURN);
    let peek = &TURN[TURN.find("rpc PeekGear").unwrap()..TURN.find("rpc CopyGear").unwrap()];
    let copy = "access_class: EXECUTE operation: \"copy\"";
    let after = before
        .with(peek, "")
        .with(copy, "access_class: DELETE operation: \"copy\"")
        .with("handler_policy = \"self\"", "handler_policy = \"whoami\"");
    let roles = r#"{"r": [
        {"resource_type": "gears.example/Gear", "operation": "peek"},
        {"resource_type": "gears.example/Gear", "class": "DELETE"}
    ]}"#;
    let (text, error) = changes(&before, &after, roles);
    let expected = "\
Changes
  - gears.v1.GearService/PeekGear
  ~ gears.v1.GearService/GetSelf: disposition
  - gears.peek
  ~ gears.copy: class
  ~ gears.v1.GearService/CopyGear: effect MUTATING to DESTRUCTIVE

Role r
  peek on gears.example/Gear
    - gears.peek
    - gears.v1.GearService/PeekGear
    is no longer valid: ";
    assert_eq!(&text[..expected.len()], expected);
    assert!(
        text.ends_with("  DELETE on gears.example/Gear\n    + gears.copy\n"),
        "{text}"
    );
    assert_eq!(
        error,
        "buf-plugin-authz: a role has a selector that is not valid\n"
    );
    let (text, _) = changes(&gears(), &gears(), "{}");
    assert_eq!(text, "Changes\n  none\n");
}

#[test]
fn each_api_shows_its_part_of_a_role() {
    let mut both = gears();
    both.files
        .insert("api/cogs/v1/cogs.proto".to_owned(), cogs());
    let roles = r#"{"r": [
        {"resource_type": "gears.example/Gear", "operation": "get"},
        {"resource_type": "cogs.example/Cog", "operation": "get"},
        {"resource_type": "cogs.example/Gear", "operation": "get"}
    ]}"#;
    let paths = save(&[&both], roles);
    let (text, error) = review(&["--roles", &paths[1], &paths[0]]);
    let roles: Vec<_> = text.split("Role r\n").skip(1).collect();
    assert_eq!(roles.len(), 3);
    assert!(roles[0].starts_with("  get on cogs.example/Cog\n    + cogs.get\n"));
    assert!(roles[1].starts_with("  get on gears.example/Gear\n    + gears.get\n"));
    assert_eq!(
        roles[2],
        "  get on cogs.example/Gear\n    is not valid in any API\n"
    );
    assert_eq!(
        error,
        "buf-plugin-authz: a role has a selector that is not valid\n"
    );
}

/// The same API about cogs.
fn cogs() -> String {
    GEARS
        .replace("gears", "cogs")
        .replace("Gear", "Cog")
        .replace("gear", "cog")
}

/// A role loses what it had in an API that is gone, whether or not its
/// selectors are of use elsewhere.
#[test]
fn an_api_that_is_gone_shows_what_it_took_along() {
    let mut both = gears();
    let file = "api/cogs/v1/cogs.proto";
    both.files.insert(file.to_owned(), cogs());
    let roles = r#"{"r": [
        {"resource_type": "*", "class": "READ"},
        {"resource_type": "cogs.example/Cog", "operation": "update"}
    ]}"#;
    let paths = save(&[&both, &gears()], roles);
    let (text, error) = review(&["--against", &paths[0], "--roles", &paths[2], &paths[1]]);
    let expected = "
API cogs.example: cogs.v1.CogService

Removed
  - cogs.v1.CogService/GetCog
  - cogs.v1.CogService/ListCogs
  - cogs.v1.CogService/UpdateCog
  - cogs.v1.CogService/GetSelf
  - cogs.get
  - cogs.list
  - cogs.update
  - cogs.setOwner
  - cogs.example/Cog

Role r
  READ on *
    - cogs.get
    - cogs.list
    - cogs.v1.CogService/GetCog
    - cogs.v1.CogService/ListCogs
  update on cogs.example/Cog
    - cogs.update
    - cogs.v1.CogService/UpdateCog
    is no longer valid in any API
";
    let start = text.find("\nAPI cogs.example").unwrap();
    assert_eq!(&text[start..], expected);
    assert!(text[..start].ends_with("Role r\n  READ on *\n    selects the same as before\n"));
    assert_eq!(
        error,
        "buf-plugin-authz: a role has a selector that is not valid\n"
    );
    let (_, error) = review(&["--against", &paths[0], &paths[1]]);
    assert_eq!(error, "");
}

/// A role was granted in each API separately, so each counts.
#[test]
fn an_api_made_of_two_is_compared_with_both() {
    let [mut two, mut one] = [gears(), gears()];
    let file = "api/cogs/v1/cogs.proto".to_owned();
    two.files.insert(file.clone(), cogs());
    // The name of the API is that of its types.
    let joined = cogs().replace("cogs.example/", "gears.example/");
    one.files.insert(file, joined);
    let roles = r#"{"r": [
        {"resource_type": "*", "class": "READ"},
        {"resource_type": "gears.example/Gear", "operation": "update"}
    ]}"#;
    let review = |before: &Workspace, after: &Workspace| {
        let paths = save(&[before, after], roles);
        let (text, error) = review(&["--against", &paths[0], "--roles", &paths[2], &paths[1]]);
        assert_eq!(error, "");
        text
    };
    let text = review(&two, &one);
    let parts: Vec<_> = text.split("\nChanges from ").skip(1).collect();
    assert_eq!(parts.len(), 2);
    for (part, api, new, old) in [
        (
            parts[0],
            "API cogs.example: cogs.v1.CogService\n",
            "gears",
            "cogs",
        ),
        (
            parts[1],
            "API gears.example: gears.v1.GearService\n",
            "cogs",
            "gears",
        ),
    ] {
        assert!(part.starts_with(api), "{part}");
        assert!(part.contains(&format!("\n  + {new}.get\n")), "{part}");
        assert!(part.contains(&format!("\n    + {new}.get\n")), "{part}");
        assert!(!part.contains(&format!("+ {old}.get\n")), "{part}");
    }
    assert!(parts[0].contains("\n    + gears.update\n"), "{text}");
    let same = "  update on gears.example/Gear\n    selects the same as before\n";
    assert!(parts[1].ends_with(same), "{text}");

    // Apart again, each loses what is now the other's.
    let text = review(&one, &two);
    let parts: Vec<_> = text.split("\nChanges\n").skip(1).collect();
    assert_eq!(parts.len(), 2);
    for (part, kept, lost) in [(parts[0], "cogs", "gears"), (parts[1], "gears", "cogs")] {
        assert!(part.contains(&format!("\n  - {lost}.get\n")), "{part}");
        assert!(part.contains(&format!("\n    - {lost}.get\n")), "{part}");
        assert!(!part.contains(&format!("- {kept}.get\n")), "{part}");
    }
    let elsewhere = "    - gears.update\n    - gears.v1.GearService/UpdateGear\n    is valid only in another API\n";
    assert!(parts[0].contains(elsewhere), "{text}");
}

/// The parent of a batch can accept a wildcard too.
#[test]
fn a_batch_of_every_parent_is_a_duty_of_the_server() {
    let batch = r#"rpc BatchGetGears(BatchGetGearsRequest) returns (BatchGetGearsResponse) {
    option (authz.v1.method).standard = {wildcard_variables: "box"};
  }
"#;
    let messages = r#"message BatchGetGearsRequest {
  string parent = 1 [(google.api.resource_reference).child_type = "gears.example/Gear"];
  repeated string names = 2 [(google.api.resource_reference).type = "gears.example/Gear"];
}

message BatchGetGearsResponse {
  repeated Gear gears = 1;
}

message GetGearRequest {"#;
    let api = gears()
        .with("// More RPCs.\n", batch)
        .with("message GetGearRequest {", messages);
    let paths = save(&[&api], "{}");
    let (text, error) = review(&[&paths[0]]);
    assert_eq!(error, "");
    let duty = "\n  gears.v1.GearService/BatchGetGears: results for every box at once\n";
    assert!(text.contains(duty), "{text}");
}

#[test]
fn what_cannot_be_reviewed_says_why() {
    let invalid = gears().with("operation: \"setOwner\"", "");
    let paths = save(&[&invalid], r#"{"r": [{"resource_type": "*"}]}"#);
    let (text, error) = review(&[&paths[0]]);
    assert_eq!(text, "");
    let line = 1 + GEARS[..GEARS.find("string owner").unwrap()]
        .matches('\n')
        .count();
    let place = format!("gears/v1/gears.proto:{line}: Invalid authorization declaration: ");
    assert!(error.contains(&place), "{error}");

    let valid = save(&[&gears()], "{}");
    let (_, error) = review(&["--roles", &paths[1], &valid[0]]);
    assert!(
        error.ends_with("roles.json: r: not a list of selectors\n"),
        "{error}"
    );
    for args in [
        &[][..],
        &["--against"],
        &["--what", "image"],
        &["one", "two"],
    ] {
        let (_, error) = review(args);
        assert!(error.contains("usage: buf-plugin-authz review"), "{error}");
    }
    let (_, error) = review(&["/nowhere"]);
    assert!(error.contains("/nowhere: "), "{error}");
}
