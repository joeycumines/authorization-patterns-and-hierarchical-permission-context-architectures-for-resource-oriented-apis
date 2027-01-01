//! Services in which a few declarations were edited. One is removed,
//! repeated or moved, or takes the value of another of its kind, and
//! everything around it stays as it was.

use super::api::wire;
use super::evolution::{blame, show, survey};
use super::schema;
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, fixture, text};
use authz::descriptor::AuthzExtensions;
use std::sync::OnceLock;

/// It holds everything that these services import.
const IMPORTS: &str = "prelude.pb";
const SERVICES: &[(&str, &str)] = &[
    ("archetypes.pb", "widgets.v1.WidgetService"),
    ("suite.pb", "suite.v1.WidgetService"),
    ("partials.pb", "partials.v1.WidgetService"),
    ("delegation.pb", "shop.v1.Shop"),
    ("edition.pb", "wire.v1.WidgetService"),
    ("walkthrough.pb", "suite.v1.WidgetService"),
];

/// What a message in a descriptor set declares.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Set,
    File,
    Message,
    Field,
    Service,
    Method,
    /// Options of anything, which are told apart by what holds them.
    FileOptions,
    MessageOptions,
    FieldOptions,
    ServiceOptions,
    MethodOptions,
    Resource,
    Reference,
    Guard,
    Features,
    Operation,
    Http,
    ServiceAuthz,
    Import,
    MethodAuthz,
    Standard,
    Requirement,
}

/// What this field of a declaration declares, unless it is a plain value.
fn inside(kind: Kind, number: u32) -> Option<Kind> {
    Some(match (kind, number) {
        (Kind::Set, 1) => Kind::File,
        (Kind::File, 4) | (Kind::Message, 3) => Kind::Message,
        (Kind::File, 6) => Kind::Service,
        (Kind::File, 7) | (Kind::Message, 2 | 6) => Kind::Field,
        (Kind::File, 8) => Kind::FileOptions,
        (Kind::Message, 7) => Kind::MessageOptions,
        (Kind::Field, 8) => Kind::FieldOptions,
        (Kind::Service, 2) => Kind::Method,
        (Kind::Service, 3) => Kind::ServiceOptions,
        (Kind::Method, 4) => Kind::MethodOptions,
        (Kind::FileOptions | Kind::MessageOptions, 1053) => Kind::Resource,
        (Kind::FieldOptions, 1055) => Kind::Reference,
        (Kind::FieldOptions, 51003) => Kind::Guard,
        (Kind::FieldOptions, 21) => Kind::Features,
        (Kind::MethodOptions, 1049) => Kind::Operation,
        (Kind::MethodOptions, 72_295_728) => Kind::Http,
        (Kind::MethodOptions, 51001) | (Kind::Import, 2) => Kind::MethodAuthz,
        (Kind::ServiceOptions, 51002) => Kind::ServiceAuthz,
        (Kind::ServiceAuthz, 3) => Kind::Import,
        (Kind::MethodAuthz, 1) => Kind::Standard,
        (Kind::MethodAuthz, 3) => Kind::Requirement,
        _ => return None,
    })
}

#[derive(Clone)]
enum Value {
    Number(u64),
    Bytes(Vec<u8>),
    Raw(u32, Vec<u8>),
    Declares(Kind, Vec<Part>),
}

#[derive(Clone)]
struct Part {
    number: u32,
    value: Value,
}

fn read(kind: Kind, bytes: &[u8]) -> Vec<Part> {
    let value = |(number, value)| {
        let value = match value {
            wire::Value::Number(value) => Value::Number(value),
            wire::Value::Raw(kind, value) => Value::Raw(kind, value.to_vec()),
            wire::Value::Bytes(value) => match inside(kind, number) {
                Some(kind) => Value::Declares(kind, read(kind, value)),
                None => Value::Bytes(value.to_vec()),
            },
        };
        Part { number, value }
    };
    wire::fields(bytes).into_iter().map(value).collect()
}

fn write(parts: &[Part]) -> Vec<u8> {
    let mut out = Vec::new();
    for Part { number, value } in parts {
        match value {
            Value::Number(value) => wire::put_number(*number, *value, &mut out),
            Value::Bytes(value) => wire::put_bytes(*number, value, &mut out),
            Value::Declares(_, parts) => wire::put_bytes(*number, &write(parts), &mut out),
            Value::Raw(kind, value) => {
                wire::put_tag(*number, *kind, &mut out);
                out.extend(value);
            }
        }
    }
    out
}

/// A part of the set, by its position in each declaration around it.
#[derive(Clone)]
struct Place {
    path: Vec<usize>,
    /// What it is a part of.
    of: Kind,
    number: u32,
}

/// Every part except the files themselves.
fn places(kind: Kind, parts: &[Part], path: &mut Vec<usize>, out: &mut Vec<Place>) {
    for (index, part) in parts.iter().enumerate() {
        path.push(index);
        if kind != Kind::Set {
            out.push(Place {
                path: path.clone(),
                of: kind,
                number: part.number,
            });
        }
        if let Value::Declares(kind, parts) = &part.value {
            places(*kind, parts, path, out);
        }
        path.pop();
    }
}

/// The parts of the declaration at this path.
fn declaration<'a>(mut parts: &'a mut Vec<Part>, path: &[usize]) -> &'a mut Vec<Part> {
    for &index in path {
        let Value::Declares(_, inner) = &mut parts[index].value else {
            unreachable!("only a declaration has parts");
        };
        parts = inner;
    }
    parts
}

fn names(set: &[Part]) -> Vec<String> {
    let text = |parts: &[Part], number| {
        parts.iter().find_map(|part| match &part.value {
            Value::Bytes(value) if part.number == number => String::from_utf8(value.clone()).ok(),
            _ => None,
        })
    };
    let mut out = Vec::new();
    for file in set {
        let Value::Declares(_, file) = &file.value else {
            continue;
        };
        let package = text(file, 2).unwrap_or_default();
        for part in file {
            let Value::Declares(kind, inner) = &part.value else {
                continue;
            };
            let name = format!("{package}.{}", text(inner, 1).unwrap_or_default());
            if *kind == Kind::Service {
                for method in inner {
                    if let Value::Declares(Kind::Method, method) = &method.value {
                        let method = text(method, 1).unwrap_or_default();
                        out.push(format!("{name}/{method}"));
                    }
                }
                out.push(name);
            } else {
                out.push(format!(".{name}"));
            }
        }
    }
    out
}

fn edit(choices: &mut Choices<'_>, set: &mut Vec<Part>) {
    let mut all = Vec::new();
    places(Kind::Set, set, &mut Vec::new(), &mut all);
    if all.is_empty() {
        return;
    }
    let place = choices.pick(&all);
    let (&at, above) = place.path.split_last().expect("a part has a position");
    let same: Vec<_> = all
        .iter()
        .filter(|other| other.of == place.of && other.number == place.number)
        .collect();
    let found = |set: &mut Vec<Part>, other: &Place| {
        let (&at, above) = other.path.split_last().expect("a part has a position");
        declaration(set, above)[at].clone()
    };
    match choices.below(6) {
        0 => drop(declaration(set, above).remove(at)),
        1 => {
            let part = declaration(set, above)[at].clone();
            declaration(set, above).insert(at, part);
        }
        // The value of another of its kind, or one more of its kind.
        2 | 3 => {
            let other = found(set, choices.pick(&same));
            if choices.rarely(3) {
                declaration(set, above).push(other);
            } else {
                declaration(set, above)[at] = other;
            }
        }
        // It moves to another declaration that can hold it.
        4 => {
            let into = choices.pick(&same).path.clone();
            let (_, into) = into.split_last().expect("a part has a position");
            let part = declaration(set, above)[at].clone();
            declaration(set, into).push(part);
            declaration(set, above).remove(at);
        }
        _ => {
            let named = names(set);
            let part = &mut declaration(set, above)[at];
            match &mut part.value {
                Value::Number(value) => *value = choices.pick(&[0, 1, 2, 3, 5, 8, 9, 11, 99]),
                Value::Bytes(value) => match choices.below(7) {
                    0 => value.clear(),
                    6 => value.push(0xff),
                    1 => value.extend(b"s"),
                    2 => value.extend(b"[]"),
                    3 => value.insert(0, b'.'),
                    4 if !named.is_empty() => *value = choices.pick(&named).into_bytes(),
                    _ => *value = choices.pick(&["name", "parent", "-", "a/b"]).into(),
                },
                // Another field of the same declaration takes its place.
                Value::Raw(..) => part.number = 1 + choices.below(8) as u32,
                Value::Declares(_, parts) => parts.clear(),
            }
        }
    }
}

/// Two files of other packages define a type instead of the service, and they
/// can disagree about it.
fn define_elsewhere(choices: &mut Choices<'_>, set: &mut Vec<Part>) {
    let mut all = Vec::new();
    places(Kind::Set, set, &mut Vec::new(), &mut all);
    all.retain(|place| inside(place.of, place.number) == Some(Kind::Resource));
    if all.is_empty() {
        return;
    }
    let place = choices.pick(&all);
    let (&at, above) = place.path.split_last().expect("a part has a position");
    let one = declaration(set, above).remove(at);
    let text = |number, value: &str| Part {
        number,
        value: Value::Bytes(value.into()),
    };
    let mut other = one.clone();
    if let Value::Declares(_, parts) = &mut other.value {
        match choices.below(3) {
            0 => {}
            1 => parts.push(text(2, "elsewhere/{id}")),
            _ => parts.retain(|part| part.number != 2),
        }
    }
    for (name, package, resource) in [
        ("elsewhere/a.proto", "elsewhere.a", one),
        ("elsewhere/b.proto", "elsewhere.b", other),
    ] {
        let options = Part {
            number: 8,
            value: Value::Declares(Kind::FileOptions, vec![resource]),
        };
        let file = vec![
            text(1, name),
            text(2, package),
            text(3, "google/api/resource.proto"),
            options,
            text(12, "proto3"),
        ];
        set.push(Part {
            number: 1,
            value: Value::Declares(Kind::File, file),
        });
    }
}

/// The files of the services themselves.
fn sources() -> &'static [(&'static str, Vec<Part>)] {
    static SOURCES: OnceLock<Vec<(&str, Vec<Part>)>> = OnceLock::new();
    SOURCES.get_or_init(|| {
        let own = |&(file, service): &(&'static str, &'static str)| {
            let set = read(Kind::Set, fixture(file).expect("a listed fixture").1);
            let own = set.into_iter().filter(|file| {
                let Value::Declares(_, parts) = &file.value else {
                    return false;
                };
                let name = parts.iter().find(|part| part.number == 1);
                !matches!(name, Some(Part { value: Value::Bytes(name), .. })
                    if name.starts_with(b"google/") || name.starts_with(b"authz/"))
            });
            (service, own.collect())
        };
        SERVICES.iter().map(own).collect()
    })
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let sources = sources();
    for _ in 0..3 {
        let first = choices.below(sources.len() + 1);
        let (mut service, mut set) = match sources.get(first) {
            Some((service, set)) => (*service, set.clone()),
            None => {
                let (_, file) = schema::descriptors(choices, 64);
                (schema::SERVICE, read(Kind::Set, &file))
            }
        };
        // Another service, which may belong to the same API.
        if choices.rarely(3) {
            let (_, other) = choices.pick(sources);
            set.extend(other);
        }
        if choices.rarely(6) {
            define_elsewhere(choices, &mut set);
        } else {
            for _ in 0..1 + choices.below(3) {
                edit(choices, &mut set);
            }
        }
        if choices.rarely(8) {
            service = choices.pick(&["widgets.example", "gen.example", "missing", ""]);
        }
        let own = write(&set);
        let descriptors = con("cat", [Val::File(IMPORTS), Val::Bytes(own.clone())]);
        let args = [descriptors.clone(), text(service)];
        let made = session.call("descriptor::Catalog::interpret", args);
        let with = val(AuthzExtensions::REFERENCE);
        blame(session, &made, &descriptors, service, with);
        if choices.rarely(4) {
            let files: Vec<_> = wire::chunks(&own, 1)
                .map(|file| wire::text(file, 1))
                .collect();
            survey(choices, session, descriptors, &files);
        }
        if let Some(slot) = made.slot() {
            show(session, &Val::Slot(slot));
            session.call("server::etag::descriptor_etag", [Val::Slot(slot)]);
            session.call("descriptor::Catalog::manifest", [Val::Slot(slot)]);
        }
        session.saw(format!("interpret/{}", made.outcome()));
        if choices.is_empty() {
            break;
        }
    }
}
