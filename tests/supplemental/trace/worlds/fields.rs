//! A service whose resource has fields of any type, and values for them that
//! are written in both encodings.

use super::api::{Api, ENCODINGS, Leaf, Request, Tree, Wire, wire};
use super::requests::{body, compared, route};
use super::schema::{Message, SERVICE, define, field, message};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::val::{Val, con, fixture};
use std::fmt::{self, Display};

/// It imports every type that JSON has a form of its own for.
const IMPORTS: &str = "wellknown.pb";
const FILES: &[&str] = &[
    "authz/v1/annotations.proto",
    "authz/v1/field_guards.proto",
    "google/api/resource.proto",
    "google/protobuf/any.proto",
    "google/protobuf/duration.proto",
    "google/protobuf/empty.proto",
    "google/protobuf/field_mask.proto",
    "google/protobuf/struct.proto",
    "google/protobuf/timestamp.proto",
    "google/protobuf/wrappers.proto",
];

/// The types of `FieldDescriptorProto` that hold one number or text.
const SCALARS: &[(u64, &str)] = &[
    (1, "Double"),
    (2, "Float"),
    (3, "Int64"),
    (4, "Uint64"),
    (5, "Int32"),
    (6, "Fixed64"),
    (7, "Fixed32"),
    (8, "Bool"),
    (9, "String"),
    (12, "Bytes"),
    (13, "Uint32"),
    (15, "Sfixed32"),
    (16, "Sfixed64"),
    (17, "Sint32"),
    (18, "Sint64"),
];
const MESSAGE: u64 = 11;
const ENUM: u64 = 14;
const TEXTS: &[u64] = &[9, 12];

/// The wrapper messages and the scalar in each.
const WRAPPERS: &[(&str, u64)] = &[
    ("DoubleValue", 1),
    ("FloatValue", 2),
    ("Int64Value", 3),
    ("UInt64Value", 4),
    ("Int32Value", 5),
    ("UInt32Value", 13),
    ("BoolValue", 8),
    ("StringValue", 9),
    ("BytesValue", 12),
];
const KNOWN: &[&str] = &[
    "Any",
    "Duration",
    "Empty",
    "FieldMask",
    "ListValue",
    "Struct",
    "Timestamp",
    "Value",
];

#[derive(Clone, Copy)]
enum Type {
    Scalar(u64, &'static str),
    /// Whether it takes only the numbers it lists.
    Enum(bool),
    /// `google.protobuf.NullValue`
    Null,
    Child,
    Wrapper(&'static str, u64),
    Known(&'static str),
}

#[derive(Clone, Copy, PartialEq)]
enum Shape {
    /// Present only with a value other than the default.
    Implicit,
    Explicit,
    Oneof,
    Packed,
    Repeated,
    /// The type of its keys.
    Map(u64),
    Group,
}

struct Field {
    number: u32,
    kind: Type,
    shape: Shape,
    guard: Option<bool>,
}

impl Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Scalar(_, name) | Self::Wrapper(name, _) | Self::Known(name) => name,
            Self::Enum(true) => "Closed",
            Self::Enum(false) => "Open",
            Self::Null => "Null",
            Self::Child => "Child",
        })
    }
}

impl Type {
    fn new(choices: &mut Choices<'_>) -> Self {
        match choices.below(5) {
            0 | 1 => {
                let (number, name) = choices.pick(SCALARS);
                Self::Scalar(number, name)
            }
            2 => choices.pick(&[
                Self::Enum(false),
                Self::Enum(true),
                Self::Null,
                Self::Child,
                Self::Child,
            ]),
            3 => {
                let (name, inner) = choices.pick(WRAPPERS);
                Self::Wrapper(name, inner)
            }
            _ => Self::Known(choices.pick(KNOWN)),
        }
    }

    fn is_message(self) -> bool {
        matches!(self, Self::Child | Self::Wrapper(..) | Self::Known(_))
    }

    /// The number of the type and the name of a message or an enum.
    fn declared(self) -> (u64, String) {
        match self {
            Self::Scalar(number, _) => (number, String::new()),
            Self::Enum(true) => (ENUM, ".gen.v1.Closed".into()),
            Self::Enum(false) => (ENUM, ".gen.v1.Open".into()),
            Self::Null => (ENUM, ".google.protobuf.NullValue".into()),
            Self::Child => (MESSAGE, ".gen.v1.Child".into()),
            Self::Wrapper(name, _) | Self::Known(name) => {
                (MESSAGE, format!(".google.protobuf.{name}"))
            }
        }
    }
}

impl Shape {
    fn new(choices: &mut Choices<'_>, kind: Type) -> Self {
        // A number of a list can share one length with the others.
        let packs = match kind {
            Type::Scalar(number, _) => !TEXTS.contains(&number),
            other => !other.is_message(),
        };
        match choices.below(8) {
            0 | 1 if kind.is_message() => Self::Explicit,
            0 | 1 => Self::Implicit,
            2 if matches!(kind, Type::Child) => Self::Group,
            2 => Self::Explicit,
            3 => Self::Oneof,
            4 if packs => Self::Packed,
            4 | 5 => Self::Repeated,
            _ => Self::Map(choices.pick(&[9, 8, 3, 4, 5, 6, 7, 13, 15, 16, 17, 18])),
        }
    }
}

impl Field {
    /// A letter follows the underscore, or a mask could not name it in JSON.
    fn name(&self) -> String {
        format!("f_{}", self.letter())
    }

    fn letter(&self) -> char {
        char::from(b'a' + self.number as u8)
    }

    /// Its declaration, and that of the entries of a map.
    fn declare(&self) -> (super::schema::FieldOf, Option<Message>) {
        let name = self.name();
        let (kind, of) = self.kind.declared();
        let several = matches!(self.shape, Shape::Packed | Shape::Repeated | Shape::Map(_));
        let mut entry = None;
        let mut made = if let Shape::Map(keys) = self.shape {
            let entries = format!("F{}Entry", self.letter().to_uppercase());
            let fields = vec![
                field("key", 1, keys, false, ""),
                field("value", 2, kind, false, &of),
            ];
            entry = Some(define(&entries, fields).message(7, &message().number(7, 1)));
            let of = format!(".gen.v1.Widget.{entries}");
            field(&name, self.number, MESSAGE, true, &of)
        } else {
            field(&name, self.number, kind, several, &of)
        };
        // Presence, the form of a list, and that of a message.
        made = match self.shape {
            Shape::Implicit => made.feature(1, 2),
            Shape::Repeated if !self.kind.is_message() => made.feature(3, 2),
            Shape::Group => made.feature(5, 2),
            Shape::Oneof => made.member(),
            _ => made,
        };
        if let Some(explicit) = self.guard {
            made = made.guard(1, &format!("setF{}", self.letter()), explicit);
        }
        (made, entry)
    }

    fn value(&self, choices: &mut Choices<'_>) -> Tree {
        let mut texts = Vec::new();
        let is_plain = !self.kind.is_message() && !matches!(self.shape, Shape::Map(_));
        let mut one = |choices: &mut Choices<'_>| {
            let one = one(choices, self.kind);
            texts.push(match &one.wire {
                Wire::Bytes(text) if matches!(self.kind, Type::Scalar(9, _)) => {
                    String::from_utf8_lossy(text).into_owned()
                }
                _ => one.json.trim_matches('"').to_owned(),
            });
            one
        };
        let (wires, json) = match self.shape {
            Shape::Implicit | Shape::Explicit | Shape::Oneof => {
                let one = one(choices);
                (vec![one.wire], one.json)
            }
            Shape::Group => {
                let one = one(choices);
                let Wire::Bytes(body) = one.wire else {
                    unreachable!("a group is a message")
                };
                (vec![Wire::Group(body)], one.json)
            }
            Shape::Packed | Shape::Repeated => {
                let items = choices.list(3, one);
                let json: Vec<_> = items.iter().map(|one| one.json.as_str()).collect();
                let json = format!("[{}]", json.join(","));
                let mut wires: Vec<Wire> = items.into_iter().map(|one| one.wire).collect();
                // A reader takes either form, whatever is declared.
                if self.shape == Shape::Packed && !wires.is_empty() && !choices.rarely(4) {
                    let mut packed = Vec::new();
                    wires.iter().for_each(|wire| wire.put(&mut packed));
                    wires = vec![Wire::Bytes(packed)];
                }
                (wires, json)
            }
            Shape::Map(keys) => {
                let mut wires = Vec::new();
                let mut members: Vec<(String, String)> = Vec::new();
                for _ in 0..choices.below(4) {
                    let (key, value) = (scalar(choices, keys), one(choices));
                    let name = key_text(keys, &key);
                    if members.iter().any(|(known, _)| *known == name) {
                        continue;
                    }
                    let mut body = Vec::new();
                    key.wire.put_field(1, &mut body);
                    value.wire.put_field(2, &mut body);
                    wires.push(Wire::Bytes(body));
                    members.push((name, value.json));
                }
                let json: Vec<_> = members
                    .iter()
                    .map(|(name, value)| format!("\"{name}\":{value}"))
                    .collect();
                (wires, format!("{{{}}}", json.join(",")))
            }
        };
        let is_null = matches!(self.kind, Type::Null);
        Tree::Leaf(Leaf {
            wires,
            json,
            texts: (is_plain && !is_null).then_some(texts),
        })
    }
}

/// A key as a member name: the shortest form of a number.
fn key_text(kind: u64, key: &One) -> String {
    match key.wire {
        Wire::Number(value) if kind == 8 => (value != 0).to_string(),
        Wire::Number(value) => match kind {
            17 | 18 => ((value >> 1) as i64 ^ -((value & 1) as i64)).to_string(),
            3 | 5 => (value as i64).to_string(),
            _ => value.to_string(),
        },
        Wire::Fixed64(value) if kind == 16 => (value as i64).to_string(),
        Wire::Fixed64(value) => value.to_string(),
        Wire::Fixed32(value) if kind == 15 => (value as i32).to_string(),
        Wire::Fixed32(value) => value.to_string(),
        Wire::Bytes(_) | Wire::Group(_) => key.json.trim_matches('"').to_owned(),
    }
}

/// A single value: what follows its tag, and one of its JSON forms.
struct One {
    wire: Wire,
    json: String,
}

fn one(choices: &mut Choices<'_>, kind: Type) -> One {
    match kind {
        Type::Scalar(number, _) => scalar(choices, number),
        Type::Enum(is_closed) => {
            let (number, json) = choices.pick(&[
                (0, "\"ZERO\""),
                (1, "\"ONE\""),
                (1, "1"),
                (0, "0"),
                (u64::MAX, "-1"),
                (7, "7"),
            ]);
            // A closed one has no value for another number.
            let (number, json) = if is_closed && json.len() < 3 && number > 1 {
                (1, "1.0")
            } else {
                (number, json)
            };
            let name = if is_closed { "CLOSED_" } else { "OPEN_" };
            One {
                wire: Wire::Number(number),
                json: json.replacen("\"", &format!("\"{name}"), usize::from(json.len() > 3)),
            }
        }
        Type::Null => One {
            wire: Wire::Number(0),
            json: "null".into(),
        },
        Type::Child => {
            let mut body = Vec::new();
            let mut json = String::new();
            if !choices.rarely(3) {
                wire::put_bytes(1, b"x", &mut body);
                json = "\"label\":\"x\"".into();
            }
            One {
                wire: Wire::Bytes(body),
                json: format!("{{{json}}}"),
            }
        }
        Type::Wrapper(_, inner) => {
            let one = scalar(choices, inner);
            let mut body = Vec::new();
            one.wire.put_field(1, &mut body);
            One {
                wire: Wire::Bytes(body),
                json: one.json,
            }
        }
        Type::Known(name) => known(choices, name),
    }
}

/// Floating-point numbers with several of their spellings.
const FLOATS: &[(f64, &str)] = &[
    (0.0, "0"),
    (0.0, "\"0\""),
    (0.0, "0e5"),
    (-0.0, "-0"),
    (-0.0, "-0.0"),
    (1.5, "1.5"),
    (1.5, "\"1.5\""),
    (1.5, "15E-1"),
    (-2.0, "-2"),
    (1e30, "1e30"),
    (1e30, "1E+30"),
    (f64::NAN, "\"NaN\""),
    (f64::INFINITY, "\"Infinity\""),
    (f64::NEG_INFINITY, "\"-Infinity\""),
];
const STRINGS: &[(&str, &str)] = &[
    ("", "\"\""),
    ("x", "\"x\""),
    ("A", "\"\\u0041\""),
    ("a/b", "\"a\\/b\""),
    ("\n\"\\", "\"\\n\\\"\\\\\""),
    ("\u{e9}", "\"\u{e9}\""),
    ("\u{1f600}", "\"\\ud83d\\ude00\""),
];
const BYTES: &[(&[u8], &str)] = &[
    (b"", "\"\""),
    (b"\x01", "\"AQ==\""),
    (b"\x01", "\"AQ\""),
    (b"ab", "\"YWI=\""),
    (b"abc", "\"YWJj\""),
    (b"abc\xff", "\"YWJj_w\""),
    (b"\xfb\xff", "\"+/8=\""),
    (b"\xfb\xff", "\"-_8\""),
    (b"\xfb\xef\xbe", "\"++++\""),
];

fn scalar(choices: &mut Choices<'_>, kind: u64) -> One {
    let (wire, json) = match kind {
        1 | 2 => {
            let (value, json) = choices.pick(FLOATS);
            let wire = if kind == 1 {
                Wire::Fixed64(value.to_bits())
            } else {
                Wire::Fixed32((value as f32).to_bits())
            };
            (wire, json.to_owned())
        }
        8 => {
            let value = !choices.rarely(3);
            (Wire::Number(value.into()), value.to_string())
        }
        9 => {
            let (value, json) = choices.pick(STRINGS);
            (Wire::Bytes(value.into()), json.to_owned())
        }
        12 => {
            let (value, json) = choices.pick(BYTES);
            (Wire::Bytes(value.into()), json.to_owned())
        }
        _ => return integer(choices, kind),
    };
    One { wire, json }
}

fn integer(choices: &mut Choices<'_>, kind: u64) -> One {
    let limits = match kind {
        3 | 16 | 18 => [i64::MIN.into(), i64::MAX.into()],
        4 | 6 => [0, i128::from(u64::MAX)],
        5 | 15 | 17 => [i32::MIN.into(), i32::MAX.into()],
        _ => [0, i128::from(u32::MAX)],
    };
    let value = match choices.below(6) {
        0 => 0,
        1 => limits[0],
        2 => limits[1],
        3 => limits[0].max(-1),
        _ => 10,
    };
    let wire = match kind {
        6 | 16 => Wire::Fixed64(value as u64),
        7 | 15 => Wire::Fixed32(value as u32),
        17 | 18 => Wire::Number(((value << 1) ^ (value >> 127)) as u64),
        _ => Wire::Number(value as u64),
    };
    // ProtoJSON takes any spelling of a whole number, quoted or not.
    let json = match choices.below(5) {
        0 => format!("{value}.0"),
        1 => format!("{value}e0"),
        2 if value != 0 => format!("{value}00e-2"),
        2 => "0E+9".into(),
        _ => value.to_string(),
    };
    let json = if choices.rarely(2) {
        format!("\"{json}\"")
    } else {
        json
    };
    One { wire, json }
}

const TIMES: &[(i64, i64, &str)] = &[
    (0, 0, "1970-01-01T00:00:00Z"),
    (0, 0, "1970-01-01T01:00:00+01:00"),
    (1, 500_000_000, "1970-01-01T00:00:01.5Z"),
    (1, 500_000_000, "1969-12-31T23:30:01.500-00:30"),
    (
        253_402_300_799,
        999_999_999,
        "9999-12-31T23:59:59.999999999Z",
    ),
    (-62_135_596_800, 0, "0001-01-01T00:00:00Z"),
    (951_782_400, 0, "2000-02-29T00:00:00.000000Z"),
];
const DURATIONS: &[(i64, i64, &str)] = &[
    (0, 0, "0s"),
    (1, 0, "1s"),
    (1, 500_000_000, "1.5s"),
    (-1, -500_000_000, "-1.500s"),
    (0, -1, "-0.000000001s"),
    (315_576_000_000, 0, "315576000000s"),
];
/// What an `Any` can hold.
const CONTENTS: &[(&str, &[u8], &str)] = &[
    ("Empty", b"", ""),
    ("Duration", b"\x08\x01", ",\"value\":\"1s\""),
    ("BoolValue", b"\x08\x01", ",\"value\":true"),
];

fn known(choices: &mut Choices<'_>, name: &str) -> One {
    let mut body = Vec::new();
    let json = match name {
        "Any" => {
            if choices.rarely(4) {
                "{}".into()
            } else {
                let (inner, value, json) = choices.pick(CONTENTS);
                let url = format!("type.googleapis.com/google.protobuf.{inner}");
                wire::put_bytes(1, url.as_bytes(), &mut body);
                if !value.is_empty() {
                    wire::put_bytes(2, value, &mut body);
                }
                format!("{{\"@type\":\"{url}\"{json}}}")
            }
        }
        "Duration" | "Timestamp" => {
            let table = if name == "Duration" { DURATIONS } else { TIMES };
            let (seconds, nanos, json) = choices.pick(table);
            for (number, value) in [(1, seconds), (2, nanos)] {
                if value != 0 {
                    wire::put_number(number, value as u64, &mut body);
                }
            }
            format!("\"{json}\"")
        }
        "Empty" => "{}".into(),
        "FieldMask" => {
            let paths = choices.list(2, |choices| {
                choices.pick(&[("name", "name"), ("f_c", "fC"), ("a_b.c", "aB.c")])
            });
            for (path, _) in &paths {
                wire::put_bytes(1, path.as_bytes(), &mut body);
            }
            let paths: Vec<_> = paths.iter().map(|(_, json)| *json).collect();
            format!("\"{}\"", paths.join(","))
        }
        _ => {
            let json;
            (body, json) = free(choices, name, 2);
            json
        }
    };
    One {
        wire: Wire::Bytes(body),
        json,
    }
}

/// A `Struct`, a `ListValue` or a `Value`, which hold any JSON.
fn free(choices: &mut Choices<'_>, name: &str, depth: usize) -> (Vec<u8>, String) {
    let mut body = Vec::new();
    let json = match name {
        "Struct" | "ListValue" => {
            let count = if depth == 0 { 0 } else { choices.below(3) };
            let mut parts = Vec::new();
            for (key, _) in ["a", "b"].iter().zip(0..count) {
                let (value, json) = free(choices, "Value", depth - 1);
                if name == "Struct" {
                    let mut entry = Vec::new();
                    wire::put_bytes(1, key.as_bytes(), &mut entry);
                    wire::put_bytes(2, &value, &mut entry);
                    wire::put_bytes(1, &entry, &mut body);
                    parts.push(format!("\"{key}\":{json}"));
                } else {
                    wire::put_bytes(1, &value, &mut body);
                    parts.push(json);
                }
            }
            let parts = parts.join(",");
            if name == "Struct" {
                format!("{{{parts}}}")
            } else {
                format!("[{parts}]")
            }
        }
        _ => match choices.below(6) {
            0 => {
                wire::put_number(1, 0, &mut body);
                "null".into()
            }
            1 => {
                let value = choices.pick(&[0.0, 1.5]);
                Wire::Fixed64(f64::to_bits(value)).put_field(2, &mut body);
                value.to_string()
            }
            2 => {
                let value = choices.pick(&["", "x"]);
                wire::put_bytes(3, value.as_bytes(), &mut body);
                format!("\"{value}\"")
            }
            3 => {
                let value = !choices.rarely(2);
                wire::put_number(4, value.into(), &mut body);
                value.to_string()
            }
            form => {
                let (number, name) = [(5, "Struct"), (6, "ListValue")][form - 4];
                let (value, json) = free(choices, name, depth);
                wire::put_bytes(number, &value, &mut body);
                json
            }
        },
    };
    (body, json)
}

/// The resource that both of the service's methods write.
struct Widget {
    fields: Vec<Field>,
}

impl Widget {
    fn new(choices: &mut Choices<'_>) -> Self {
        let count = 1 + choices.below(4) as u32;
        let fields = (2..2 + count).map(|number| {
            let kind = Type::new(choices);
            Field {
                number,
                kind,
                shape: Shape::new(choices, kind),
                guard: choices.rarely(3).then(|| choices.rarely(3)),
            }
        });
        Self {
            fields: fields.collect(),
        }
    }

    /// The file that declares it, its writers and the types they use.
    fn file(&self) -> Vec<u8> {
        let declared: Vec<_> = self.fields.iter().map(Field::declare).collect();
        let mut fields = vec![field("name", 1, 9, false, "")];
        let mut entries = Vec::new();
        for (field, entry) in declared {
            fields.push(field);
            entries.extend(entry);
        }
        let resource = message()
            .text(1, "gen.example/Widget")
            .text(2, "teams/{team}/widgets/{widget}")
            .text(5, "widgets")
            .text(6, "widget");
        let mut widget = define("Widget", fields)
            .each(3, &entries)
            .message(7, &message().message(1053, &resource));
        if self.fields.iter().any(|field| field.shape == Shape::Oneof) {
            widget = widget.message(8, &message().text(1, "choice"));
        }
        let body = |number| field("widget", number, MESSAGE, false, ".gen.v1.Widget");
        let mask = field(
            "update_mask",
            2,
            MESSAGE,
            false,
            ".google.protobuf.FieldMask",
        );
        let parent = field("parent", 1, 9, false, "").refers("Widget", true);
        let messages = [
            widget,
            define("Child", vec![field("label", 1, 9, false, "")]),
            define("CreateWidgetRequest", vec![parent, body(2)]),
            define("UpdateWidgetRequest", vec![body(1), mask]),
        ];
        let values = |name: &str| {
            [("ZERO", 0), ("ONE", 1)].map(|(value, number)| {
                message()
                    .text(1, &format!("{name}_{value}"))
                    .number(2, number)
            })
        };
        let closed = message().message(7, &message().number(2, 2));
        let enums = [
            message().text(1, "Open").each(2, &values("OPEN")),
            message()
                .text(1, "Closed")
                .each(2, &values("CLOSED"))
                .message(3, &closed),
        ];
        let standard = message().message(51001, &message().message(1, &message()));
        let methods = ["Create", "Update"].map(|verb| {
            message()
                .text(1, &format!("{verb}Widget"))
                .text(2, &format!(".gen.v1.{verb}WidgetRequest"))
                .text(3, ".gen.v1.Widget")
                .message(4, &standard)
        });
        let service = message()
            .text(1, "Service")
            .each(2, &methods)
            .message(3, &message().message(51002, &message().flag(2, true)));
        let mut file = message().text(1, "gen.proto").text(2, "gen.v1");
        for import in FILES {
            file = file.text(3, import);
        }
        let file = file
            .each(4, &messages)
            .each(5, &enums)
            .message(6, &service)
            .text(12, "editions")
            // Edition 2023.
            .number(14, 1000);
        message().message(1, &file).0
    }

    fn request(&self, choices: &mut Choices<'_>, session: &mut Session) -> Request {
        let creates = !choices.rarely(2);
        let mut widget = Vec::new();
        let text = |name: &str| Tree::Text(name.to_owned());
        if !creates {
            let name = text("teams/A/widgets/w1");
            widget.push((1, "name".to_owned(), name));
        }
        let mut chosen = false;
        for field in &self.fields {
            let is_member = field.shape == Shape::Oneof;
            if choices.rarely(4) || (is_member && chosen) {
                continue;
            }
            chosen |= is_member;
            let shape = match field.shape {
                Shape::Implicit => "Implicit",
                Shape::Explicit => "Explicit",
                Shape::Oneof => "Oneof",
                Shape::Packed | Shape::Repeated => "Repeated",
                Shape::Map(_) => "Map",
                Shape::Group => "Group",
            };
            session.saw(format!("{shape}/{}", field.kind));
            widget.push((field.number, field.name(), field.value(choices)));
        }
        let widget = Tree::Message(widget);
        let rpc = |verb: &str| format!("{SERVICE}/{verb}Widget");
        if creates {
            let fields = vec![
                (1, "parent".to_owned(), text("teams/A")),
                (2, "widget".to_owned(), widget),
            ];
            return Request::new(rpc("Create"), Tree::Message(fields));
        }
        let mut fields = vec![(1, "widget".to_owned(), widget)];
        if choices.rarely(2) {
            let mut paths: Vec<String> = self.fields.iter().map(Field::name).collect();
            paths.push("*".into());
            let paths = choices.list(2, |choices| paths[choices.below(paths.len())].clone());
            fields.push((2, "update_mask".to_owned(), Tree::Mask(paths)));
        }
        Request::new(rpc("Update"), Tree::Message(fields))
    }
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let widget = Widget::new(choices);
    let file = widget.file();
    let (_, imports) = fixture(IMPORTS).expect("a listed fixture");
    let descriptors = con("cat", [Val::File(IMPORTS), Val::Bytes(file.clone())]);
    let api = Api::read(&[imports, &file], descriptors, SERVICE).expect("the service is valid");
    let pin = super::policy::open_server(session, &api).expect("a policy for everything");
    for _ in 0..6 {
        let request = widget.request(choices, session);
        compared(session, &pin, &request);
        match choices.below(4) {
            0 => route(choices, session, &pin, &request),
            form => {
                let encoding = ENCODINGS[form % 2];
                body(choices, session, &pin, &request, encoding, false);
            }
        }
        if choices.is_empty() {
            return;
        }
    }
}
