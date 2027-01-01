//! §4.2 rule 3: `standard` is valid only on a method with the request and
//! response of its AIP. The shapes here are written from AIP-131 to AIP-135
//! and AIP-231 to AIP-235, and then broken one field at a time.

use crate::support::{desc::*, *};
use authz::descriptor::Catalog;

const BOOL: u64 = 8;
const NUMBER: u64 = 5;
const MESSAGE: u64 = 11;
const TEXT: u64 = 9;

#[derive(Clone)]
struct Part {
    name: &'static str,
    kind: u64,
    /// The message type of a `MESSAGE`.
    message: &'static str,
    repeated: bool,
    /// The AIP's shape is incomplete without it.
    needed: bool,
    reference: Option<fn(&str) -> Vec<u8>>,
}

fn part(name: &'static str, kind: u64) -> Part {
    Part {
        name,
        kind,
        message: "",
        repeated: false,
        needed: true,
        reference: None,
    }
}

impl Part {
    fn of(self, message: &'static str) -> Self {
        Self { message, ..self }
    }
    fn repeated(self) -> Self {
        Self {
            repeated: true,
            ..self
        }
    }
    fn optional(self) -> Self {
        Self {
            needed: false,
            ..self
        }
    }
    fn refers(self, reference: fn(&str) -> Vec<u8>) -> Self {
        Self {
            reference: Some(reference),
            ..self
        }
    }

    fn descriptor(&self, number: usize) -> Vec<u8> {
        let mut options = Vec::new();
        if !self.message.is_empty() {
            options.push(str_field(6, self.message));
        }
        if let Some(reference) = self.reference {
            options.push(rec(8, &reference(TYPE)));
        }
        let field = if self.repeated {
            repeated_field_def
        } else {
            field_def
        };
        field(self.name, number as u64, self.kind, &options)
    }
}

/// One standard method: its request, the request of one item if it is a batch,
/// and its response.
#[derive(Clone)]
struct Shape {
    rpc: &'static str,
    request: Vec<Part>,
    item: Option<(&'static str, Vec<Part>)>,
    output: &'static str,
    response: Vec<Part>,
}

fn name() -> Part {
    part("name", TEXT).refers(resource_reference)
}

fn parent() -> Part {
    part("parent", TEXT).refers(child_reference)
}

fn widget() -> Part {
    part("widget", MESSAGE).of(".etag.v1.Widget")
}

fn mask() -> Part {
    part("update_mask", MESSAGE).of(".google.protobuf.FieldMask")
}

fn widgets() -> Part {
    part("widgets", MESSAGE).of(".etag.v1.Widget").repeated()
}

fn requests(message: &'static str) -> Part {
    part("requests", MESSAGE).of(message).repeated()
}

fn allow_missing() -> Part {
    part("allow_missing", BOOL).optional()
}

const WIDGET: &str = ".etag.v1.Widget";
const EMPTY: &str = ".google.protobuf.Empty";
/// Stands for the message named after the RPC.
const RESPONSE: &str = "Response";

fn shapes() -> Vec<Shape> {
    let single = |rpc, request, output, response| Shape {
        rpc,
        request,
        item: None,
        output,
        response,
    };
    let batch = |rpc, list: Part, item, output, response| {
        let mut request = vec![parent().optional(), list];
        if rpc == "BatchUpdateWidgets" {
            request.extend([mask().optional(), allow_missing()]);
        }
        Shape {
            rpc,
            request,
            item,
            output,
            response,
        }
    };
    let names = || part("names", TEXT).refers(resource_reference).repeated();
    let page = || {
        let token = part("next_page_token", TEXT).optional();
        vec![widgets(), token]
    };
    let update = || vec![widget(), mask().optional(), allow_missing()];
    let create = || vec![parent().optional(), widget()];
    let get = ".etag.v1.GetWidgetRequest";
    let delete = ".etag.v1.DeleteWidgetRequest";
    vec![
        single("GetWidget", vec![name()], WIDGET, vec![]),
        single("ListWidgets", vec![parent()], RESPONSE, page()),
        single("CreateWidget", vec![parent(), widget()], WIDGET, vec![]),
        single("UpdateWidget", update(), WIDGET, vec![]),
        single("DeleteWidget", vec![name(), allow_missing()], EMPTY, vec![]),
        batch("BatchGetWidgets", names(), None, RESPONSE, vec![widgets()]),
        batch(
            "BatchGetWidgets",
            requests(get),
            Some(("GetWidgetRequest", vec![name()])),
            RESPONSE,
            vec![widgets()],
        ),
        Shape {
            rpc: "BatchDeleteWidgets",
            request: vec![parent().optional(), names(), allow_missing()],
            item: None,
            output: EMPTY,
            response: vec![],
        },
        batch(
            "BatchDeleteWidgets",
            requests(delete),
            Some(("DeleteWidgetRequest", vec![name(), allow_missing()])),
            EMPTY,
            vec![],
        ),
        batch(
            "BatchCreateWidgets",
            requests(".etag.v1.CreateWidgetRequest"),
            Some(("CreateWidgetRequest", create())),
            RESPONSE,
            vec![widgets()],
        ),
        batch(
            "BatchUpdateWidgets",
            requests(".etag.v1.UpdateWidgetRequest"),
            Some(("UpdateWidgetRequest", update())),
            RESPONSE,
            vec![widgets()],
        ),
    ]
}

fn accepted(shape: &Shape) -> bool {
    let fields = |parts: &[Part]| {
        let numbered = parts.iter().enumerate();
        let fields: Vec<_> = numbered.map(|(i, part)| part.descriptor(i + 1)).collect();
        fields
    };
    let request = format!("{}Request", shape.rpc);
    let response = format!("{}Response", shape.rpc);
    let output = if shape.output == RESPONSE {
        format!(".etag.v1.{response}")
    } else {
        shape.output.to_string()
    };
    let mut messages = vec![
        widget_message(),
        message_def(&request, &fields(&shape.request), &[]),
        message_def(&response, &fields(&shape.response), &[]),
    ];
    if let Some((name, parts)) = &shape.item {
        messages.push(message_def(name, &fields(parts), &[]));
    }
    let method = rpc_def(
        shape.rpc,
        &format!(".etag.v1.{request}"),
        &output,
        &[rec(4, &method_options(standard(&[])))],
        &[],
    );
    let options = rec(3, &service_options(DOMAIN, true));
    let mut parts: Vec<_> = messages.iter().map(|message| rec(4, message)).collect();
    parts.push(rec(6, &service_def("WidgetService", &[options], &[method])));
    let mask = message_def("FieldMask", &[repeated_field_def("paths", 1, 9, &[])], &[]);
    let mut files = base_files();
    for (path, message) in [
        (
            "google/protobuf/empty.proto",
            message_def("Empty", &[], &[]),
        ),
        ("google/protobuf/field_mask.proto", mask),
    ] {
        files.push(proto3_file(
            path,
            "google.protobuf",
            &[],
            &[rec(4, &message)],
        ));
    }
    let deps = [
        "authz/v1/annotations.proto",
        "google/api/resource.proto",
        "google/protobuf/empty.proto",
        "google/protobuf/field_mask.proto",
    ];
    files.push(proto3_file("api.proto", "etag.v1", &deps, &parts));
    Catalog::interpret(&file_set(&files), "etag.v1.WidgetService").is_ok()
}

/// Every way to break one field, and whether the shape is whole without it.
fn broken(parts: &[Part]) -> Vec<(String, Vec<Part>, bool)> {
    let mut out = Vec::new();
    for (index, part) in parts.iter().enumerate() {
        let mut without = parts.to_vec();
        without.remove(index);
        out.push((format!("no {}", part.name), without, !part.needed));
        let wrong = Part {
            kind: NUMBER,
            message: "",
            reference: None,
            ..part.clone()
        };
        let count = Part {
            repeated: !part.repeated,
            ..part.clone()
        };
        for (what, changed) in [("a number for", wrong), ("another count of", count)] {
            let mut with = parts.to_vec();
            with[index] = changed;
            out.push((format!("{what} {}", part.name), with, false));
        }
    }
    out
}

#[test]
fn a_standard_method_has_the_shape_of_its_aip() {
    for shape in shapes() {
        assert!(accepted(&shape), "{}", shape.rpc);
        for (what, request, whole) in broken(&shape.request) {
            let changed = Shape {
                request,
                ..shape.clone()
            };
            assert_eq!(accepted(&changed), whole, "{}: {what}", shape.rpc);
        }
        if let Some((name, parts)) = &shape.item {
            for (what, parts, whole) in broken(parts) {
                // A batch can declare a mask or `allow_missing` for all of its
                // items only if each of them has the field too.
                let mut shared = shape.request.iter().map(|part| part.name);
                let hoisted =
                    what != "no parent" && shared.any(|name| what == format!("no {name}"));
                let changed = Shape {
                    item: Some((name, parts)),
                    ..shape.clone()
                };
                let whole = whole && !hoisted;
                assert_eq!(accepted(&changed), whole, "{} item: {what}", shape.rpc);
            }
        }
        for (what, response, whole) in broken(&shape.response) {
            // Only the list of resources is part of the shape (§4.2).
            if what.ends_with("next_page_token") {
                continue;
            }
            let changed = Shape {
                response,
                ..shape.clone()
            };
            assert_eq!(accepted(&changed), whole, "{}: {what}", shape.rpc);
        }
        // Each method answers with its own kind of response.
        let other = if shape.output == WIDGET {
            EMPTY
        } else {
            WIDGET
        };
        let deletes = shape.rpc == "DeleteWidget";
        let changed = Shape {
            output: other,
            ..shape.clone()
        };
        assert_eq!(accepted(&changed), deletes, "{} answers {other}", shape.rpc);
    }
}
