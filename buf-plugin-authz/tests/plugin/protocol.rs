//! The protocol itself, for what Buf does not show or never sends.

use crate::support::{PLUGIN, Workspace, bare};
use prost::Message;
use prost_types::{Any, FileDescriptorProto, FileDescriptorSet};
use std::io::Write;
use std::process::{Command, Stdio};

/// `buf.plugin.descriptor.v1.FileDescriptor`.
#[derive(Clone, PartialEq, Message)]
struct File {
    #[prost(message, optional, tag = "1")]
    descriptor: Option<FileDescriptorProto>,
    #[prost(bool, tag = "2")]
    is_import: bool,
}

#[derive(Clone, PartialEq, Message)]
struct CheckRequest {
    #[prost(message, repeated, tag = "1")]
    files: Vec<File>,
    #[prost(message, repeated, tag = "2")]
    against: Vec<File>,
    #[prost(string, repeated, tag = "4")]
    rule_ids: Vec<String>,
}

#[derive(Clone, PartialEq, Message)]
struct CheckResponse {
    #[prost(message, repeated, tag = "1")]
    annotations: Vec<Annotation>,
}

#[derive(Clone, PartialEq, Message)]
struct Annotation {
    #[prost(string, tag = "1")]
    rule_id: String,
    #[prost(string, tag = "2")]
    message: String,
    #[prost(message, optional, tag = "3")]
    location: Option<Location>,
    #[prost(message, optional, tag = "4")]
    against: Option<Location>,
}

#[derive(Clone, PartialEq, Message)]
struct Location {
    #[prost(string, tag = "1")]
    file: String,
    #[prost(int32, repeated, tag = "2")]
    path: Vec<i32>,
}

/// `pluginrpc.v1.Response`. A request has only the first field.
#[derive(Clone, PartialEq, Message)]
struct Envelope {
    #[prost(message, optional, tag = "1")]
    value: Option<Any>,
    #[prost(message, optional, tag = "2")]
    error: Option<Failure>,
}

#[derive(Clone, PartialEq, Message)]
struct Failure {
    #[prost(int32, tag = "1")]
    code: i32,
    #[prost(string, tag = "2")]
    message: String,
}

fn run(args: &[&str], input: &[u8]) -> (bool, Vec<u8>) {
    let mut plugin = Command::new(PLUGIN)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    // It may answer without reading.
    let _ = plugin.stdin.take().unwrap().write_all(input);
    let output = plugin.wait_with_output().unwrap();
    (output.status.success(), output.stdout)
}

fn call(method: &str, request: Vec<u8>) -> Envelope {
    let path = format!("/buf.plugin.check.v1.CheckService/{method}");
    let request = Envelope {
        value: Some(Any {
            type_url: format!("type.googleapis.com/buf.plugin.check.v1.{method}Request"),
            value: request,
        }),
        error: None,
    };
    let (ok, output) = run(&[&path, "--format", "binary"], &request.encode_to_vec());
    assert!(ok);
    Envelope::decode(&output[..]).unwrap()
}

fn check(files: Vec<File>, against: Vec<File>, rule_ids: &[&str]) -> Vec<Annotation> {
    let request = CheckRequest {
        files,
        against,
        rule_ids: rule_ids.iter().map(|id| id.to_string()).collect(),
    };
    let response = call("Check", request.encode_to_vec());
    assert_eq!(response.error, None);
    let value = response.value.unwrap();
    assert_eq!(
        value.type_url,
        "type.googleapis.com/buf.plugin.check.v1.CheckResponse"
    );
    CheckResponse::decode(&value.value[..]).unwrap().annotations
}

const NOTES: &str = r#"syntax = "proto3";
package notes.v1;
message Note {}
service EarlierService {
  rpc GetNote(Note) returns (Note);
}
service NoteService {
  rpc ListNotes(Note) returns (Note);
  rpc GetNote(Note) returns (Note) {
    option idempotency_level = NO_SIDE_EFFECTS;
  }
}
"#;

/// The files of an API without authorization. Decoding them here would drop the
/// options that declare it.
fn files(workspace: &Workspace) -> Vec<File> {
    let set = FileDescriptorSet::decode(&workspace.build()[..]).unwrap();
    let files = set.file.into_iter().map(|descriptor| File {
        descriptor: Some(descriptor),
        is_import: false,
    });
    files.collect()
}

fn notes() -> Workspace {
    bare(&[("api/notes/v1/notes.proto", NOTES)])
}

#[test]
fn it_introduces_itself() {
    assert_eq!(run(&["--protocol"], b""), (true, b"1\n".to_vec()));
    let (ok, spec) = run(&["--spec", "--format", "binary"], b"");
    assert!(ok);
    let spec = String::from_utf8_lossy(&spec);
    for method in ["Check", "ListRules", "ListCategories"] {
        let path = format!("/buf.plugin.check.v1.CheckService/{method}");
        assert!(spec.contains(&path), "{method}");
    }
}

#[test]
fn a_call_that_it_does_not_understand_is_refused() {
    let unknown = call("Fix", Vec::new());
    assert_eq!((unknown.value, unknown.error.unwrap().code), (None, 12));
    let malformed = call("Check", vec![0xff]);
    assert_eq!((malformed.value, malformed.error.unwrap().code), (None, 3));
    let path = "/buf.plugin.check.v1.CheckService/Check";
    assert!(!run(&[path, "--format", "json"], b"{}").0);
    assert!(!run(&[], b"").0);
}

#[test]
fn a_change_has_a_place_in_both_images() {
    let level = "\n    option idempotency_level = NO_SIDE_EFFECTS;\n  ";
    let moved = notes().with(level, "").with(
        "service EarlierService {\n  rpc GetNote(Note) returns (Note);\n}\n",
        "",
    );
    let found = check(files(&moved), files(&notes()), &[]);
    let place = |path: &[i32]| {
        Some(Location {
            file: "notes/v1/notes.proto".to_owned(),
            path: path.to_vec(),
        })
    };
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].rule_id, "AUTHZ_RPC_SAME_IDEMPOTENCY_LEVEL");
    // The RPC, which no longer has the option, and the option that it had.
    assert_eq!(found[0].location, place(&[6, 0, 2, 1]));
    assert_eq!(found[0].against, place(&[6, 1, 2, 1, 4, 34]));
}

#[test]
fn only_the_rules_asked_for_are_run() {
    let changed = notes().with("NO_SIDE_EFFECTS", "IDEMPOTENT");
    let (now, before) = (files(&changed), files(&notes()));
    let run = |rules: &[&str]| check(now.clone(), before.clone(), rules).len();
    assert_eq!(run(&["AUTHZ_RPC_SAME_IDEMPOTENCY_LEVEL"]), 1);
    assert_eq!(run(&["AUTHZ_RPC_SAME_EFFECT", "AUTHZ_VALID"]), 0);
}

#[test]
fn a_first_image_has_nothing_to_be_compared_with() {
    assert_eq!(check(files(&notes()), Vec::new(), &[]), []);
}
