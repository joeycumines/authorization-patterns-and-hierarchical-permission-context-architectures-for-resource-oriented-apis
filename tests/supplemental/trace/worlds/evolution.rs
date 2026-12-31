//! Successive versions of a service. Each version is interpreted, compared
//! with an earlier one and asked about names, roles and ceilings that were
//! written for another version. Some versions are not valid at all.

use super::api::{Api, fixtures};
use super::policy::{ceiling, selector, selectors};
use super::{name, schema};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::Name;
use authz::descriptor::{AuthzExtensions, Catalog};
use authz::policy::{Effect, Role};

/// What each accessor of a catalog shows.
pub fn show(session: &mut Session, catalog: &Val) {
    for part in [
        "service_symbol",
        "api_service",
        "resources",
        "methods",
        "keys",
    ] {
        session.call(&format!("descriptor::Catalog::{part}"), [catalog.clone()]);
    }
}

/// Whether a comparison lists no change. It has every role, changed or not.
fn quiet(diff: &Val) -> Option<bool> {
    let [service, Val::List(roles), rest @ ..] = diff.args("CapabilityDiff")? else {
        return None;
    };
    let empty = |list: &Val| matches!(list, Val::List(items) if items.is_empty());
    // The name, the four lists of what moved, and the issues, which stay.
    let still = |role: &Val| match role.args("RoleChange") {
        Some([_, moved @ .., _]) => moved.iter().all(empty),
        _ => false,
    };
    Some(service.args("none").is_some() && roles.iter().all(still) && rest.iter().all(empty))
}

/// Ask what is wrong with descriptors that were refused. It is what they were
/// refused for, whatever else there is.
pub fn blame(session: &mut Session, refused: &Val, descriptors: &Val, service: &str, with: Val) {
    let Some([error]) = refused.args("Err") else {
        return;
    };
    let args = [descriptors.clone(), text(service), with];
    let found = session.call("descriptor::Catalog::diagnose", args);
    let faults = match found.args("Err") {
        Some([Val::List(faults)]) => faults.iter(),
        _ => panic!("refused descriptors have a catalog"),
    };
    let errors = faults.map(|fault| &fault.args("Diagnostic").expect("a fault")[0]);
    assert!(
        errors.clone().any(|found| found == error),
        "the refusal is not listed"
    );
    session.saw(format!("diagnose/{}", errors.count().min(3)));
}

/// What some of the files declare, and under which numbers.
pub fn survey(choices: &mut Choices<'_>, session: &mut Session, descriptors: Val, files: &[&str]) {
    let package = choices.pick(&["authz.v1", "missing"]);
    let found = session.call(
        "descriptor::extensions::AuthzExtensions::find",
        [descriptors.clone(), text(package)],
    );
    let Some([extensions]) = found.args("Ok") else {
        return;
    };
    let files = files.iter().filter(|_| !choices.rarely(4));
    let files = Val::List(files.map(|file| text(file)).collect());
    let args = [descriptors, extensions.clone(), files];
    session.call("descriptor::register::module::Module::read", args);
    let known = extensions.args("some").map_or("none", |_| "some");
    session.saw(format!("survey/{known}"));
}

/// Copies of the parts of a catalog, and its parts by name.
fn parts(choices: &mut Choices<'_>, session: &mut Session, slot: usize) {
    let catalog = Val::Slot(slot);
    let Some(live) = session.get::<Catalog>(slot) else {
        return;
    };
    let methods = live.methods();
    let method = choices.below(methods.len().max(1));
    let requirements = methods
        .get(method)
        .map_or(0, |method| method.requirements().len());
    let rpc = methods
        .get(method)
        .map_or("missing", |method| method.rpc())
        .to_owned();
    let resources = live.resources().len();
    let keys = live.keys();
    let key = keys.get(choices.below(keys.len().max(1)));
    let key = key
        .map_or("missing.get", |key| key.permission().key())
        .to_owned();
    let odd = choices.rarely(8);
    let named = if odd {
        ["missing", ""]
    } else {
        [rpc.as_str(), key.as_str()]
    };
    session.call(
        "descriptor::Catalog::method",
        [catalog.clone(), text(named[0])],
    );
    session.call(
        "descriptor::Catalog::key",
        [catalog.clone(), text(named[1])],
    );
    if resources > 0 {
        let list = con("descriptor::Catalog::resources", [catalog.clone()]);
        let resource = con("at", [list, Val::Num(choices.below(resources) as i128)]);
        session.call("descriptor::Resource::Clone::clone", [resource]);
    }
    if requirements > 0 {
        let list = con("descriptor::Catalog::methods", [catalog]);
        let method = con("at", [list, Val::Num(method as i128)]);
        let list = con("descriptor::Method::requirements", [method]);
        let requirement = con("at", [list, Val::Num(choices.below(requirements) as i128)]);
        for (part, of) in [("binding", "Binding"), ("permission", "Permission")] {
            let part = con(
                &format!("descriptor::Requirement::{part}"),
                [requirement.clone()],
            );
            session.call(&format!("descriptor::{of}::Clone::clone"), [part]);
        }
        session.call("descriptor::Requirement::Clone::clone", [requirement]);
    }
}

/// The descriptors of the next version: the last ones with a few decisions
/// changed, and sometimes with a few bytes changed as well.
fn next(choices: &mut Choices<'_>, seed: &mut [u8]) -> Val {
    for _ in 0..1 + choices.below(3) {
        let at = choices.below(seed.len());
        seed[at] = choices.byte();
    }
    let odds = choices.pick(&[64, 64, 16, 4]);
    let (value, mut file) = schema::descriptors(&mut Choices::new(seed), odds);
    if !choices.rarely(4) {
        return value;
    }
    for _ in 0..1 + choices.below(3) {
        let at = choices.below(file.len());
        match choices.below(4) {
            0 => file[at] = choices.byte(),
            1 => file[at] ^= 1 << choices.below(8),
            2 => drop(file.remove(at)),
            _ => file.insert(at, choices.byte()),
        }
        if file.is_empty() {
            break;
        }
    }
    con("cat", [Val::File("prelude.pb"), Val::Bytes(file)])
}

fn extensions(choices: &mut Choices<'_>) -> AuthzExtensions {
    let number = |choices: &mut Choices<'_>, usual| {
        if choices.rarely(8) {
            choices.pick(&[49_999, 50_000, 99_999, 100_000, 51_001, 51_002])
        } else {
            usual
        }
    };
    AuthzExtensions {
        method: number(choices, 51_001),
        service: number(choices, 51_002),
        field: if choices.rarely(3) {
            None
        } else {
            Some(number(choices, 51_003))
        },
    }
}

fn ask(choices: &mut Choices<'_>, session: &mut Session, api: &Api, now: usize, before: usize) {
    let catalog = Val::Slot(now);
    match choices.below(8) {
        6 => parts(choices, session, now),
        0 => {
            let roles: Vec<_> = choices.list(3, |choices| {
                let name = choices.pick(&["viewer", "editor", ""]);
                Role::new(name, selectors(choices, api))
            });
            let first = choices.rarely(8);
            let previous = if first {
                con("none", [])
            } else {
                con("some", [Val::Slot(before)])
            };
            let args = [catalog, previous, val(&roles)];
            let diff = session.call("descriptor::Catalog::capability_diff", args);
            let quiet = quiet(&diff).expect("a comparison");
            assert!(
                first || now != before || quiet,
                "a catalog differs from itself"
            );
            session.saw(format!("diff/{quiet}"));
        }
        1 => {
            let role = val(Role::new("viewer", selectors(choices, api)));
            let keys = session.call("descriptor::Catalog::expand_role", [catalog, role]);
            session.saw(format!("expand/{}", keys.args("Ok").is_some()));
        }
        2 => {
            let list = val(selectors(choices, api));
            session.call("descriptor::Catalog::validate_selectors", [catalog, list]);
        }
        3 => {
            let name = if choices.rarely(2) {
                name(choices)
            } else {
                Name::parse(api.name(choices)).unwrap_or_else(|_| Name::root())
            };
            for question in ["is_resource", "is_collection"] {
                let question = format!("descriptor::Catalog::{question}");
                session.call(&question, [catalog.clone(), val(&name)]);
            }
            let keys = session
                .get::<Catalog>(now)
                .map_or(0, |catalog| catalog.keys().len());
            if keys > 0 {
                let list = con("descriptor::Catalog::keys", [catalog]);
                let key = con("at", [list, Val::Num(choices.below(keys) as i128)]);
                session.call("descriptor::Key::reaches", [key, val(&name)]);
            }
        }
        4 => {
            let count = session
                .get::<Catalog>(now)
                .map_or(0, |catalog| catalog.methods().len());
            if count > 0 {
                let list = con("descriptor::Catalog::methods", [catalog]);
                let method = con("at", [list, Val::Num(choices.below(count) as i128)]);
                let ceiling = val(ceiling(choices, api));
                session.call("descriptor::Method::availability", [method, ceiling]);
            }
        }
        5 => {
            let keys = session
                .get::<Catalog>(now)
                .map_or(0, |catalog| catalog.keys().len());
            if keys > 0 {
                let list = con("descriptor::Catalog::keys", [catalog]);
                let key = con("at", [list, Val::Num(choices.below(keys) as i128)]);
                let permission = con("descriptor::Key::permission", [key]);
                let effect = choices.pick(&[Effect::Permit, Effect::Forbid]);
                let args = [val(selector(choices, api)), permission.clone(), val(effect)];
                session.call("policy::Selector::selects", args);
                let ceiling = ceiling(choices, api);
                session.call("policy::Ceiling::permits", [val(&ceiling), permission]);
                session.call("policy::Ceiling::read_only", [val(&ceiling)]);
                session.call("policy::Ceiling::validate", [val(&ceiling)]);
            }
        }
        _ => {
            session.call("server::etag::descriptor_etag", [catalog]);
        }
    }
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let fixtures = fixtures();
    let api = &fixtures[choices.below(fixtures.len())];
    let first = api.interpret(session);
    let mut versions: Vec<_> = first
        .and_then(|catalog| catalog.slot())
        .into_iter()
        .collect();
    let mut seed = choices.bytes(96).to_vec();
    seed.resize(96, 0);
    for _ in 0..10 {
        if choices.rarely(2) {
            let descriptors = next(choices, &mut seed);
            let (made, with) = if choices.rarely(4) {
                let with = val(extensions(choices));
                let args = [descriptors.clone(), text(schema::SERVICE), with.clone()];
                (
                    session.call("descriptor::Catalog::interpret_with", args),
                    with,
                )
            } else {
                let args = [descriptors.clone(), text(schema::SERVICE)];
                let made = session.call("descriptor::Catalog::interpret", args);
                (made, val(AuthzExtensions::REFERENCE))
            };
            blame(session, &made, &descriptors, schema::SERVICE, with);
            if choices.rarely(4) {
                survey(choices, session, descriptors, &["gen.proto"]);
            }
            session.saw(format!("interpret/{}", made.outcome()));
            if let Some(slot) = made.slot() {
                show(session, &Val::Slot(slot));
                versions.push(slot);
            }
        }
        for _ in 0..3 {
            let now = versions[versions.len() - 1 - choices.below(versions.len().min(2))];
            let before = versions[choices.below(versions.len())];
            ask(choices, session, api, now, before);
        }
        if choices.is_empty() {
            return;
        }
    }
}
