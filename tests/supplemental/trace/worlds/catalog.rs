//! Descriptors that were changed on their way: whole fixtures with fields
//! moved, dropped or repeated, and with bytes changed.

use super::api::{fixtures, wire};
use super::evolution::{blame, show};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, fixture, text};
use authz::descriptor::AuthzExtensions;

/// Change one field somewhere below `body`, which stays well formed.
fn change(choices: &mut Choices<'_>, body: &[u8], depth: usize) -> Vec<u8> {
    let mut fields: Vec<Vec<u8>> = Vec::new();
    let parts = wire::fields(body);
    let at = choices.below(parts.len().max(1));
    for (index, (number, value)) in parts.into_iter().enumerate() {
        let mut field = Vec::new();
        match value {
            wire::Value::Number(value) => {
                let value = if index == at {
                    choices.pick(&[0, 1, 2, 3, 9, 11, 1000, 1010, u64::MAX])
                } else {
                    value
                };
                wire::put_number(number, value, &mut field);
            }
            wire::Value::Bytes(value) if index == at => {
                let printable = value.iter().all(|byte| (b' '..=b'~').contains(byte));
                let deeper = depth < 8 && !printable && !choices.rarely(8);
                let value = if deeper {
                    change(choices, value, depth + 1)
                } else {
                    let mut value = value.to_vec();
                    let at = choices.below(value.len() + 1);
                    match choices.below(4) {
                        0 => value.truncate(at),
                        1 if at < value.len() => value[at] = choices.byte(),
                        2 if at < value.len() => drop(value.remove(at)),
                        _ => value.insert(at, choices.pick(b"a.A_{}/0 \xff")),
                    }
                    value
                };
                wire::put_bytes(number, &value, &mut field);
                if !deeper && choices.rarely(4) {
                    // The same field under another number.
                    field.clear();
                    wire::put_bytes(choices.pick(&[1, 2, 3, 4, 6, 7, 8, 99]), &value, &mut field);
                }
            }
            wire::Value::Bytes(value) => wire::put_bytes(number, value, &mut field),
            wire::Value::Raw(kind, value) => {
                wire::put_tag(number, kind, &mut field);
                field.extend(value);
            }
        }
        fields.push(field);
    }
    if fields.is_empty() {
        return choices.bytes(4).to_vec();
    }
    match choices.below(12) {
        0 => drop(fields.remove(at)),
        1 => fields.insert(at, fields[at].clone()),
        2 => fields.swap(at, 0),
        _ => {}
    }
    fields.concat()
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let services: Vec<(&'static str, String)> = fixtures()
        .iter()
        .filter_map(|api| match api.descriptors {
            Val::File(file) => Some((file, api.service.clone())),
            _ => None,
        })
        .collect();
    for _ in 0..3 {
        let (file, service) = choices.pick(&services);
        let mut body = fixture(file).expect("a known fixture").1.to_vec();
        if choices.rarely(8) {
            for _ in 0..1 + choices.below(3) {
                let at = choices.below(body.len());
                body[at] = choices.byte();
            }
        } else {
            for _ in 0..1 + choices.below(2) {
                body = change(choices, &body, 0);
            }
        }
        let descriptors = Val::Bytes(body);
        let args = [descriptors.clone(), text(&service)];
        let made = session.call("descriptor::Catalog::interpret", args);
        let with = val(AuthzExtensions::REFERENCE);
        blame(session, &made, &descriptors, &service, with);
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
    limits(choices, session);
}

/// Sets that are too large, too deep or too long to read, at their limits.
fn limits(choices: &mut Choices<'_>, session: &mut Session) {
    if !choices.rarely(64) {
        return;
    }
    let mut nested = Vec::new();
    let depth = 60 + choices.below(10);
    for _ in 0..depth {
        let mut outer = Vec::new();
        wire::put_bytes(3, &nested, &mut outer);
        nested = outer;
    }
    let mut file = Vec::new();
    wire::put_bytes(4, &nested, &mut file);
    let mut set = Vec::new();
    wire::put_bytes(1, &file, &mut set);
    let made = session.call(
        "descriptor::Catalog::interpret",
        [Val::Bytes(set), text("a.B")],
    );
    assert!(
        made.args("Err").is_some(),
        "a set without the service is accepted"
    );
}
