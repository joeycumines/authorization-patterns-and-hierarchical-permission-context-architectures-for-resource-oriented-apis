//! What a policy in the service's own code reads of a request, and what its
//! refusal says (§4.2, §4.3).

use crate::support::*;
use authz::policy::{ErrorPolicy, Policy};
use authz::server::{
    Code, Evidence, Handlers, Pin, Point, PolicyOutcome, ReportSpelling, Server, Status, Step,
};
use authz::{context::Projection, store::Store};

const READ: &str = "etag.v1.WidgetService/ReadAuthor";
const GET: &str = "etag.v1.WidgetService/GetWidget";
/// No resource name can hold a percent sign, but the ID of an author does.
const AUTHOR: &str = "companies/A/authors/jane%20doe";

/// `GetWidget` is standard. `ReadAuthor` is left to a handler, and has a text,
/// a number, messages and bytes.
fn descriptors() -> Vec<u8> {
    use desc::*;
    let either = |name: &str, number: u64| field_def(name, number, 9, &[num(9, 0)]);
    let part = message_def(
        "Part",
        &[
            field_def("name", 1, 9, &[]),
            either("code", 2),
            either("label", 3),
        ],
        &[rec(8, &str_field(1, "kind"))],
    );
    let request = message_def(
        "ReadAuthorRequest",
        &[
            field_def("name", 1, 9, &[]),
            field_def("limit", 2, 5, &[]),
            repeated_field_def("parts", 3, 11, &[str_field(6, ".etag.v1.Part")]),
            repeated_field_def("tags", 4, 9, &[]),
            field_def("blob", 5, 12, &[]),
        ],
        &[],
    );
    let get = message_def("GetWidgetRequest", &[name_request_field()], &[]);
    let rpc = |name: &str, authz: Vec<u8>, output: &str| {
        let input = format!(".etag.v1.{name}Request");
        rpc_def(name, &input, output, &[rec(4, &method_options(authz))], &[])
    };
    let service = service_def(
        "WidgetService",
        &[rec(3, &service_options(DOMAIN, true))],
        &[
            rpc("GetWidget", standard(&[]), ".etag.v1.Widget"),
            rpc("ReadAuthor", handler_policy("author"), ".etag.v1.Part"),
        ],
    );
    let mut parts: Vec<_> = [widget_message(), part, request, get]
        .iter()
        .map(|message| rec(4, message))
        .collect();
    parts.push(rec(6, &service));
    let deps = ["authz/v1/annotations.proto", "google/api/resource.proto"];
    let mut files = base_files();
    files.push(proto3_file("api.proto", "etag.v1", &deps, &parts));
    file_set(&files)
}

fn server() -> Server {
    let mut policy = Policy::new();
    let grant = permit(nm("companies/B"), vec![read_selector()]);
    policy.assign_subject("alice", grant);
    let mut handlers = Handlers::none();
    handlers.policies.push(text("author"));
    Store::new(
        catalog(&descriptors(), "etag.v1.WidgetService"),
        policy,
        Projection::Direct,
    )
    .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
    .unwrap()
}

fn author(name: &str) -> Vec<u8> {
    bytes_field(1, name.as_bytes())
}

/// What a caller learns when the policy decides so.
fn answer(pin: &Pin<'_>, outcome: PolicyOutcome) -> Result<(), Status> {
    let body = author(AUTHOR);
    let Step::Pending(pending) = pin.authorize(call(READ, body).as_call())? else {
        panic!("the policy has not decided")
    };
    let step = pending.resume(Evidence::Policy {
        name: "author".into(),
        revision: "r1".into(),
        outcome,
    })?;
    step.require_ready().map(|_| ())
}

fn spelling(pin: &Pin<'_>, name: &str) -> ReportSpelling {
    let request = call(READ, author(name));
    let named = pin.named_call(request.as_call()).map_err(|_| ()).unwrap();
    named.texts("name").unwrap().remove(0)
}

#[test]
fn a_named_policy_reads_texts_as_the_caller_wrote_them() {
    let server = server();
    let pin = server.pin(&caller(), "r1").unwrap();
    let read = |request: &authz::request::EncodedCall, path: &str| -> Vec<String> {
        let named = pin.named_call(request.as_call()).map_err(|_| ()).unwrap();
        let texts = named.texts(path).unwrap();
        texts.iter().map(|text| text.as_str().into()).collect()
    };
    let part = |fields: &[Vec<u8>]| message_field(3, &concat(fields));
    let body = concat(&[
        author(AUTHOR),
        part(&[author(""), bytes_field(2, b"")]),
        part(&[author("x"), bytes_field(3, b"b")]),
        part(&[]),
        bytes_field(4, b"b"),
        bytes_field(4, b""),
    ]);
    let json = format!(
        r#"{{"name":"{AUTHOR}","parts":[{{"name":"","code":""}},{{"name":"x","label":"b"}},{{}}],"tags":["b",""]}}"#
    );
    for request in [call(READ, body), json_call(READ, &json)] {
        assert_eq!(read(&request, "name"), [AUTHOR]);
        assert_eq!(read(&request, "tags[]"), ["b", ""]);
        // One for each part, so a policy sees that one has no name.
        assert_eq!(read(&request, "parts[].name"), ["", "x", ""]);
        // A field in a oneof is in the request or not.
        assert_eq!(read(&request, "parts[].code"), [""]);
        assert_eq!(read(&request, "parts[].label"), ["b"]);
    }
    // Both encodings can write a text that is empty, or leave it out.
    let empty = [
        call(READ, Vec::new()),
        call(READ, author("")),
        json_call(READ, "{}"),
        json_call(READ, r#"{"name":null}"#),
        json_call(READ, r#"{"name":""}"#),
    ];
    for request in &empty {
        assert_eq!(read(request, "name"), [""]);
        assert!(read(request, "tags[]").is_empty());
        assert!(read(request, "parts[].name").is_empty());
    }
}

#[test]
fn a_path_that_is_not_to_a_text_is_a_fault_of_the_host() {
    let server = server();
    let pin = server.pin(&caller(), "r1").unwrap();
    let request = call(READ, author(AUTHOR));
    let named = pin.named_call(request.as_call()).map_err(|_| ()).unwrap();
    for path in [
        "",
        "Name",
        "limit",
        "blob",
        "parts",
        "parts[]",
        "parts.name",
        "tags",
        "name[]",
        "name.name",
        "parts[].missing",
    ] {
        let code = named.texts(path).err().map(|status| status.code());
        assert_eq!(code, Some(Code::ServerFault), "{path:?}");
    }
}

#[test]
fn only_a_call_that_waits_for_a_policy_can_be_read() {
    let server = server();
    let pin = server.pin(&caller(), "r1").unwrap();
    let read = |request: authz::request::EncodedCall| {
        let status = pin.named_call(request.as_call()).err().expect("a refusal");
        (
            status.code(),
            text(status.permission()),
            text(status.message()),
        )
    };
    // The interceptor decides this one, from requirements.
    assert_eq!(read(call(GET, author(CHILD))).0, Code::ServerFault);
    // A body that cannot be read, or a method that is not there, says no more
    // than any refusal by the policy.
    let plain = answer(
        &pin,
        PolicyOutcome::Denied {
            permission: None,
            resource: None,
        },
    )
    .err()
    .unwrap();
    let plain = (plain.code(), text(""), text(plain.message()));
    assert_eq!(plain.0, Code::PermissionDenied);
    assert_eq!(read(call(READ, vec![0x0a, 9])), plain);
    assert_eq!(read(json_call(READ, "{")), plain);
    assert_eq!(read(call("etag.v1.WidgetService/None", Vec::new())), plain);
}

#[test]
fn a_refusal_names_what_the_caller_wrote_and_the_key_that_was_checked() {
    let server = server();
    let pin = server.pin(&caller(), "r1").unwrap();
    let refused = |permission: Option<Status>, resource: Option<ReportSpelling>| {
        let outcome = PolicyOutcome::Denied {
            permission,
            resource,
        };
        let status = answer(&pin, outcome).expect_err("a refusal");
        let shown = (text(status.permission()), text(status.resource()));
        (status.code(), shown, text(status.message()))
    };
    let point = || match pin.check("widgets.get", Some(&nm(CHILD))) {
        Point::Denied(status) => status,
        _ => panic!("alice reads another company"),
    };
    let denied = Code::PermissionDenied;
    let none = text("");

    let (code, shown, message) = refused(None, None);
    assert_eq!((code, shown), (denied, (none.clone(), none.clone())));
    assert_eq!(
        message,
        "Permission denied (or the resource might not exist)."
    );

    let (code, shown, message) = refused(None, Some(spelling(&pin, AUTHOR)));
    assert_eq!((code, shown), (denied, (none.clone(), text(AUTHOR))));
    let expected = format!("Permission denied on resource '{AUTHOR}' (or it might not exist).");
    assert_eq!(message, expected);

    // The row that the policy checked stays out of the refusal.
    let (code, shown, message) = refused(Some(point()), None);
    assert_eq!((code, shown), (denied, (text("widgets.get"), none)));
    assert!(!message.contains(CHILD), "{message}");

    let (code, shown, message) = refused(Some(point()), Some(spelling(&pin, AUTHOR)));
    assert_eq!((code, shown), (denied, (text("widgets.get"), text(AUTHOR))));
    assert!(
        message.contains(AUTHOR) && !message.contains(CHILD),
        "{message}"
    );
}

#[test]
fn a_refusal_rests_on_nothing_but_a_denial_of_one_key_by_this_api() {
    let server = server();
    let pin = server.pin(&caller(), "r1").unwrap();
    let keyless = answer(
        &pin,
        PolicyOutcome::Denied {
            permission: None,
            resource: None,
        },
    );
    for status in [
        Status::not_found(DOMAIN),
        Status::invalid_argument(DOMAIN),
        keyless.err().unwrap(),
        // The same key of another API.
        {
            let other = get_catalog();
            let store = Store::new(other, Policy::new(), Projection::Direct);
            let register = |store| {
                Server::register(store, Handlers::none(), ErrorPolicy::FailClosed)
                    .map(|server| server.with_error_domain("other.example"))
            };
            let other = store.and_then(register).unwrap();
            let pin = other.pin(&caller(), "r1").unwrap();
            match pin.check("widgets.get", Some(&nm(CHILD))) {
                Point::Denied(status) => status,
                _ => panic!("no one has a grant"),
            }
        },
    ] {
        let outcome = PolicyOutcome::Denied {
            permission: Some(status),
            resource: Some(spelling(&pin, AUTHOR)),
        };
        let status = answer(&pin, outcome).err().unwrap();
        assert_eq!(status.code(), Code::ServerFault);
        assert_eq!(status.resource(), "");
    }
    assert!(answer(&pin, PolicyOutcome::Allowed).is_ok());
}
