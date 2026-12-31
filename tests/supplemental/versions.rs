//! When the descriptor ETag changes (§4.2 rule 12).

use crate::support::{desc::*, *};
use authz::Name;
use authz::descriptor::Catalog;
use authz::server::{Code, descriptor_etag};

const GET: &str = "etag.v1.WidgetService/GetWidget";

fn api(bytes: &[u8]) -> Catalog {
    match Catalog::interpret(bytes, "etag.v1.WidgetService") {
        Ok(catalog) => catalog,
        Err(error) => panic!("{error}"),
    }
}

fn tag(bytes: &[u8]) -> String {
    descriptor_etag(&api(bytes))
}

/// A Get whose request has a message declared elsewhere, in this file.
fn get_with(kinds: Vec<u8>) -> Vec<u8> {
    build_service(
        "GetWidget",
        standard(&[]),
        &[
            name_request_field(),
            field_def("extra", 2, 11, &[str_field(6, ".kinds.Extra")]),
        ],
        "Widget",
        &[],
        &[],
        vec![kinds],
        &["kinds.proto"],
    )
}

/// A file of Edition 2023, in which features decide how a value is read.
fn kinds(messages: &[Vec<u8>]) -> Vec<u8> {
    kinds_in(&edition_2023(), messages)
}

fn edition_2023() -> Vec<u8> {
    msg(&[str_field(12, "editions"), num(14, 1000)])
}

fn kinds_in(revision: &[u8], messages: &[Vec<u8>]) -> Vec<u8> {
    let mut parts = vec![
        str_field(1, "kinds.proto"),
        str_field(2, "kinds"),
        revision.to_vec(),
    ];
    parts.extend(messages.iter().map(|message| rec(4, message)));
    msg(&parts)
}

fn features(number: u32, feature: u32, value: u64) -> Vec<u8> {
    rec(number, &rec(21, &msg(&[num(feature, value)])))
}

fn view(values: &[(&str, u64)], options: &[Vec<u8>]) -> Vec<u8> {
    let mut parts = vec![str_field(1, "View")];
    for (name, number) in values {
        parts.push(rec(2, &msg(&[str_field(1, name), num(2, *number)])));
    }
    parts.extend(options.iter().cloned());
    rec(4, &msg(&parts))
}

/// The parts of `kinds.Extra`, each of which one edit replaces.
#[derive(Clone)]
struct Extra {
    text: Vec<u8>,
    count: Vec<u8>,
    view: Vec<u8>,
    first: Vec<u8>,
    second: Vec<u8>,
    part: Vec<u8>,
    values: Vec<u8>,
    messages: Vec<Vec<u8>>,
}

fn base() -> Extra {
    let labels = |name: &str| message_def(name, &[field_def("label", 1, 9, &[])], &[]);
    Extra {
        text: field_def("text", 1, 9, &[]),
        count: field_def("count", 2, 5, &[]),
        view: field_def("view", 3, 14, &[str_field(6, ".kinds.Extra.View")]),
        first: field_def("first", 4, 8, &[int_field(9, 0)]),
        second: field_def("second", 5, 8, &[]),
        part: field_def("part", 6, 11, &[str_field(6, ".kinds.Part")]),
        values: view(&[("NONE", 0), ("FULL", 1)], &[]),
        messages: vec![labels("Part"), labels("Piece")],
    }
}

impl Extra {
    fn file(&self) -> Vec<u8> {
        self.file_in(&edition_2023())
    }

    fn file_in(&self, revision: &[u8]) -> Vec<u8> {
        let fields = [
            self.text.clone(),
            self.count.clone(),
            self.view.clone(),
            self.first.clone(),
            self.second.clone(),
            self.part.clone(),
        ];
        let choice = rec(8, &msg(&[str_field(1, "choice")]));
        let mut messages = vec![message_def(
            "Extra",
            &fields,
            &[self.values.clone(), choice],
        )];
        messages.extend(self.messages.iter().cloned());
        kinds_in(revision, &messages)
    }
}

/// A proto2 or proto3 file is read like an edition whose features have the
/// defaults that descriptor.proto gives the older syntax.
#[test]
fn an_older_syntax_only_sets_other_defaults() {
    let read_as = |revision: &[u8]| tag(&get_with(base().file_in(revision)));
    let edition = |settings: &[(u32, u64)]| {
        let settings: Vec<_> = settings
            .iter()
            .map(|(tag, value)| num(*tag, *value))
            .collect();
        read_as(&msg(&[
            edition_2023(),
            rec(8, &msg(&[rec(50, &msg(&settings))])),
        ]))
    };
    // Explicit presence, closed enums and texts that need not be UTF-8.
    let proto2 = edition(&[(1, 1), (2, 2), (4, 3)]);
    assert_eq!(read_as(&str_field(12, "proto2")), proto2);
    assert_eq!(read_as(&[]), proto2);
    // Implicit presence, open enums and UTF-8.
    let proto3 = edition(&[(1, 2), (2, 1), (4, 2)]);
    assert_eq!(read_as(&str_field(12, "proto3")), proto3);
    assert_ne!(proto2, proto3);
}

/// Everything that decides how a request is decoded, down to nested messages.
#[test]
fn an_edit_to_how_a_request_is_read_changes_the_tag() {
    let mut tags = vec![("the base", tag(&get_with(base().file())))];
    let mut edited = |what: &'static str, edit: fn(&mut Extra)| {
        let mut extra = base();
        edit(&mut extra);
        tags.push((what, tag(&get_with(extra.file()))));
    };
    edited("a name in protobuf", |e| {
        e.text = field_def("body", 1, 9, &[str_field(10, "text")]);
    });
    edited("a name in JSON", |e| {
        e.text = field_def("text", 1, 9, &[str_field(10, "body")]);
    });
    edited("a number", |e| e.text = field_def("text", 9, 9, &[]));
    edited("a type", |e| e.count = field_def("count", 2, 3, &[]));
    edited("a list", |e| {
        e.count = repeated_field_def("count", 2, 5, &[]);
    });
    edited("presence", |e| {
        e.count = field_def("count", 2, 5, &[features(8, 1, 2)]);
    });
    edited("checking of UTF-8", |e| {
        e.text = field_def("text", 1, 9, &[features(8, 4, 3)]);
    });
    edited("a group", |e| {
        let options = [str_field(6, ".kinds.Part"), features(8, 5, 2)];
        e.part = field_def("part", 6, 11, &options);
    });
    edited("a oneof", |e| {
        e.second = field_def("second", 5, 8, &[int_field(9, 0)]);
    });
    edited("a message type", |e| {
        e.part = field_def("part", 6, 11, &[str_field(6, ".kinds.Piece")]);
    });
    edited("a nested message", |e| {
        e.messages[0] = message_def("Part", &[field_def("label", 1, 12, &[])], &[]);
    });
    edited("the name of a value", |e| {
        e.values = view(&[("NONE", 0), ("WHOLE", 1)], &[]);
    });
    edited("the number of a value", |e| {
        e.values = view(&[("NONE", 0), ("FULL", 2)], &[]);
    });
    edited("one more value", |e| {
        e.values = view(&[("NONE", 0), ("FULL", 1), ("SOME", 2)], &[]);
    });
    edited("a closed enum", |e| {
        let closed = rec(3, &rec(7, &msg(&[num(2, 2)])));
        e.values = view(&[("NONE", 0), ("FULL", 1)], &[closed]);
    });
    for (at, (what, tag)) in tags.iter().enumerate() {
        for (other, same) in &tags[..at] {
            assert_ne!(tag, same, "{what} and {other}");
        }
    }
}

#[test]
fn a_map_is_read_differently_from_the_list_of_its_entries() {
    let with = |options: &[Vec<u8>]| {
        let entry = message_def(
            "LabelsEntry",
            &[field_def("key", 1, 9, &[]), field_def("value", 2, 9, &[])],
            options,
        );
        let labels =
            repeated_field_def("labels", 1, 11, &[str_field(6, ".kinds.Extra.LabelsEntry")]);
        kinds(&[message_def("Extra", &[labels], &[rec(3, &entry)])])
    };
    assert_ne!(
        tag(&get_with(with(&[rec(7, &num(7, 1))]))),
        tag(&get_with(with(&[])))
    );
}

/// A type that no request can hold, and the order of what is listed.
#[test]
fn what_no_request_can_notice_leaves_the_tag() {
    let mut extra = base();
    let usual = tag(&get_with(extra.file()));
    extra.messages.reverse();
    extra.messages.push(message_def("Unused", &[], &[]));
    assert_eq!(tag(&get_with(extra.file())), usual);

    let request = |name: &str| rec(4, &message_def(name, &[name_request_field()], &[]));
    let service = |name: &str, rpc: &str, input: &str, needs: Vec<u8>| {
        let input = format!(".etag.v1.{input}");
        let options = [rec(4, &method_options(needs))];
        let rpc = rpc_def(rpc, &input, ".etag.v1.Widget", &options, &[]);
        let options = [rec(3, &service_options(DOMAIN, true))];
        rec(6, &service_def(name, &options, &[rpc]))
    };
    let file = |name: &str, parts: &[Vec<u8>]| {
        let imports = [
            "authz/v1/annotations.proto",
            "google/api/resource.proto",
            "widget.proto",
        ];
        proto3_file(name, "etag.v1", &imports, parts)
    };
    let widget = proto3_file(
        "widget.proto",
        "etag.v1",
        &["google/api/resource.proto"],
        &[rec(4, &widget_message())],
    );
    let first = file(
        "one.proto",
        &[
            request("GetWidgetRequest"),
            service(
                "WidgetService",
                "GetWidget",
                "GetWidgetRequest",
                standard(&[]),
            ),
        ],
    );
    let share = |class: u64, operation: &str| {
        let needs = requirements(&[requirement(class, operation, Some("name"), Some(TYPE), &[])]);
        file(
            "two.proto",
            &[
                request("ShareWidgetRequest"),
                service("ShareService", "ShareWidget", "ShareWidgetRequest", needs),
            ],
        )
    };
    let set = |files: &[Vec<u8>]| {
        let mut all = base_files();
        all.extend(files.iter().cloned());
        file_set(&all)
    };
    let second = share(3, "share");
    let one = set(&[widget.clone(), first.clone(), second.clone()]);
    let two = set(&[second, first.clone(), widget.clone()]);
    assert_eq!(tag(&one), tag(&two));
    // Either service is an entry point to the same API.
    let other = Catalog::interpret(&one, "etag.v1.ShareService").unwrap();
    assert_eq!(descriptor_etag(&other), tag(&one));
    // An edit to the sibling is an edit to that API.
    for edited in [share(5, "share"), share(3, "lend")] {
        assert_ne!(
            tag(&set(&[widget.clone(), first.clone(), edited])),
            tag(&one)
        );
    }
}

/// In ProtoJSON an `Any` names its type, which the server must know.
#[test]
fn an_any_can_hold_every_message_there_is() {
    let with = |messages: &[&str]| {
        let any = proto3_file(
            "any.proto",
            "google.protobuf",
            &[],
            &[rec(
                4,
                &message_def(
                    "Any",
                    &[
                        field_def("type_url", 1, 9, &[]),
                        field_def("value", 2, 12, &[]),
                    ],
                    &[],
                ),
            )],
        );
        let messages: Vec<_> = messages
            .iter()
            .map(|name| message_def(name, &[], &[]))
            .collect();
        build_service(
            "GetWidget",
            standard(&[]),
            &[
                name_request_field(),
                field_def("extra", 2, 11, &[str_field(6, ".google.protobuf.Any")]),
            ],
            "Widget",
            &[],
            &[],
            vec![any, kinds(&messages)],
            &["any.proto"],
        )
    };
    let body = format!(r#"{{"name":"{CHILD}","extra":{{"@type":"a/kinds.Late"}}}}"#);
    let answer = |bytes: &[u8]| {
        let server = server_with(api(bytes), viewer_policy(Name::root()));
        let pin = server.pin(&caller(), "r1").unwrap();
        let step = pin.authorize(json_call(GET, &body).as_call());
        step.err().map(|status| status.code())
    };
    let (early, late) = (with(&["Early"]), with(&["Early", "Late"]));
    assert_eq!(answer(&early), Some(Code::PermissionDenied));
    assert_eq!(answer(&late), None);
    assert_ne!(tag(&early), tag(&late));
    assert_eq!(tag(&with(&["Late", "Early"])), tag(&late));
}

#[test]
fn a_tag_fits_a_header_for_an_api_of_any_size() {
    for catalog in [
        get_catalog(),
        widgets_catalog(),
        edition_catalog(),
        suite_catalog(),
    ] {
        let tag = descriptor_etag(&catalog);
        let bytes = tag.as_bytes();
        assert_eq!(bytes.len(), 66);
        assert_eq!((bytes[0], bytes[65]), (b'"', b'"'));
        for byte in &bytes[1..65] {
            assert!(matches!(byte, b'0'..=b'9' | b'a'..=b'f'));
        }
    }
}
