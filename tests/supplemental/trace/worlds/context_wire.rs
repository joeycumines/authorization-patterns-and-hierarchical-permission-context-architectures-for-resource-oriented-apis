//! Context queries and responses on the wire, in both encodings: what the
//! crate writes, that text changed at random, and arbitrary bytes.

use super::{PROFILES, name, response, text as words};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::context::Query;

const JSON: &[&str] = &[
    "{}",
    "[]",
    "null",
    "\"\"",
    ",",
    ":",
    "{",
    "}",
    "1",
    "-1",
    "1e3",
    "0.5",
    "\"\\u0041\"",
    "\"\\ud800\"",
    "\"contexts\":",
    "\"keySets\":",
    "\"key_sets\":",
    "\"claims\":",
    "\"service\":",
    " ",
];

/// Change a few bytes, or keep them.
fn mutate(choices: &mut Choices<'_>, mut bytes: Vec<u8>, json: bool) -> Vec<u8> {
    for _ in 0..choices.below(4) {
        let at = choices.below(bytes.len() + 1);
        match choices.below(5) {
            0 => bytes.truncate(at),
            1 if at < bytes.len() => bytes[at] = choices.byte(),
            2 if at < bytes.len() => drop(bytes.remove(at)),
            3 if json => drop(bytes.splice(at..at, choices.pick(JSON).bytes())),
            _ => bytes.insert(at, choices.byte()),
        }
    }
    bytes
}

/// A value as the wire can carry it. An empty floor is no floor, and the
/// contexts that a decoder dropped are only counted, so the count is lost.
fn carried(value: &Val) -> Val {
    let mut value = value.clone();
    match &mut value {
        Val::Con(name, parts) if name == "Response" => {
            *parts.last_mut().expect("a response has fields") = Val::Num(0);
        }
        Val::Con(name, parts) if name == "Query" && parts[3].args("some") == Some(&[text("")]) => {
            parts[3] = con("none", []);
        }
        _ => {}
    }
    value
}

/// Read what the crate wrote. Whatever it accepts is what was written, and
/// both encodings accept the same.
fn round_trip(choices: &mut Choices<'_>, session: &mut Session, kind: &str, value: &Val) {
    let read = [("protobuf", false), ("protojson", true)].map(|(form, json)| {
        let encoded = session.call(&format!("context::{kind}::encode_{form}"), [value.clone()]);
        let encoded = encoded
            .args("Ok")
            .map_or(encoded.clone(), |args| args[0].clone());
        let Val::Bytes(bytes) = encoded else {
            return None;
        };
        let decode = format!("context::{kind}::decode_{form}");
        let read = session.call(&decode, [Val::Bytes(bytes.clone())]);
        let changed = mutate(choices, bytes, json);
        let changed = session.call(&decode, [Val::Bytes(changed)]);
        session.saw(format!("{kind}/{form}/{}", changed.outcome()));
        read.args("Ok").map(|read| read[0].clone())
    });
    // The Protobuf writer leaves out an empty key, which no catalog declares.
    let has_empty_key = |set: &Val| {
        set.args("KeySet")
            .is_some_and(|set| matches!(&set[1], Val::List(keys) if keys.contains(&text(""))))
    };
    let sendable = !matches!(value.args("Response"), Some([_, _, Val::List(sets), ..])
        if sets.iter().any(has_empty_key));
    if !sendable {
        return;
    }
    let [binary, json] = &read;
    assert!(binary == json, "the encodings of {value} read differently");
    if let Some(read) = binary
        && *read == carried(read)
    {
        read.assert_same(
            &carried(value),
            format_args!("{value} reads back as another"),
        );
    }
}

/// Read any bytes. What is accepted has a form that reads back the same.
fn read(session: &mut Session, kind: &str, form: &str, bytes: Vec<u8>) {
    let decode = format!("context::{kind}::decode_{form}");
    let read = session.call(&decode, [Val::Bytes(bytes)]);
    session.saw(format!("{kind}/{form}/{}", read.outcome()));
    let Some([value]) = read.args("Ok") else {
        return;
    };
    round_trip(&mut Choices::new(&[]), session, kind, &carried(value));
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    for _ in 0..4 {
        match choices.below(3) {
            0 => {
                let anchors = choices.list(3, name);
                let profile = choices.pick(PROFILES);
                let value = val(response(choices, "widgets.example", profile, &anchors));
                round_trip(choices, session, "Response", &value);
            }
            1 => {
                let value = val(Query {
                    service: words(choices, &["widgets.example", ""]),
                    anchors: choices.list(3, name),
                    maximum: choices.pick(PROFILES),
                    floor: if choices.rarely(2) {
                        Some(words(choices, &["t1", ""]))
                    } else {
                        None
                    },
                });
                round_trip(choices, session, "Query", &value);
            }
            _ => {
                let bytes = choices.bytes(256).to_vec();
                for kind in ["Query", "Response"] {
                    for form in ["protobuf", "protojson"] {
                        read(session, kind, form, bytes.clone());
                    }
                }
            }
        }
        if choices.is_empty() {
            return;
        }
    }
}
