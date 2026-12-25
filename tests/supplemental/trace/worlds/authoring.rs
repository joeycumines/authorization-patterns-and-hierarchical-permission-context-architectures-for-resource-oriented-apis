//! Policies that are edited one part at a time and published, or refused, on
//! a store and on a server.

use super::api::{Api, fixtures};
use super::policy::{ERRORS, Style, grant, handlers, policy, projection};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};

/// Change one part of a document: add to it, or drop, repeat or move an entry.
fn edit(choices: &mut Choices<'_>, api: &Api, style: Style, document: &Val) -> Val {
    let (Some(parts), Val::Con(_, donor)) = (document.args("Policy"), policy(choices, api, style))
    else {
        return document.clone();
    };
    let mut parts = parts.to_vec();
    let at = choices.below(parts.len());
    if let (Val::List(entries), Val::List(donor)) = (&mut parts[at], &donor[at]) {
        let index = choices.below(entries.len().max(1));
        match choices.below(5) {
            0 | 1 => entries.extend(donor.first().cloned()),
            2 if !entries.is_empty() => drop(entries.remove(index)),
            3 if !entries.is_empty() => entries.push(entries[index].clone()),
            _ => entries.reverse(),
        }
    }
    Val::Con("Policy".into(), parts)
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let fixtures = fixtures();
    let api = &fixtures[choices.below(fixtures.len())];
    let style = choices.pick(&[Style::Full, Style::Additive]);
    let projection = val(projection(choices, style));
    let mut live = None;
    let mut accepted = Val::Bytes(Vec::new());
    for _ in 0..6 {
        accepted = policy(choices, api, style);
        let Some(catalog) = api.interpret(session) else {
            return;
        };
        let made = session.call(
            "store::Store::new",
            [catalog, accepted.clone(), projection.clone()],
        );
        if made.slot().is_some() {
            live = made.slot();
            break;
        }
    }
    let Some(store) = live else { return };
    let mut shown = session.call("store::Store::policy", [Val::Slot(store)]);
    let mut draft = accepted.clone();
    for turn in 1.. {
        // An edit starts from the live policy, or from a draft that failed.
        let base = if choices.rarely(3) { &draft } else { &accepted };
        let mut next = edit(choices, api, style, base);
        if choices.rarely(8) {
            let subject = text(choices.pick(&["alice", "", "bob"]));
            next = assign(session, &next, subject, grant(choices, api, style));
        }
        let before = revision(session, store);
        let value = session.call("store::Store::replace", [Val::Update(store), next.clone()]);
        let published = value.args("Ok").is_some();
        let after = revision(session, store);
        assert_eq!(after, before + i128::from(published));
        let now = session.call("store::Store::policy", [Val::Slot(store)]);
        if published {
            assert_eq!(value.args("Ok"), Some(&[Val::Num(after)][..]));
        } else {
            assert_eq!(now, shown, "a refused policy changed the live one");
        }
        shown = now;
        session.saw(format!("replace/{}", value.outcome()));
        // An edit is accepted exactly when the same document is accepted new.
        if choices.rarely(3)
            && let Some(catalog) = api.interpret(session)
        {
            let args = [catalog, next.clone(), projection.clone()];
            let made = session.call("store::Store::new", args);
            assert_eq!(
                made.args("Ok").is_some(),
                published,
                "history decides whether a policy is valid"
            );
            if let Some(store) = made.slot() {
                let handlers = handlers(choices, api);
                let args = [Val::Slot(store), handlers, val(choices.pick(ERRORS))];
                let made = session.call("server::Server::register", args);
                session.saw(format!("register/{}", made.outcome()));
            }
        }
        if published {
            accepted = next.clone();
        }
        draft = next;
        if turn == 24 || choices.is_empty() {
            return;
        }
    }
}

fn revision(session: &mut Session, store: usize) -> i128 {
    match session.call("store::Store::revision", [Val::Slot(store)]) {
        Val::Num(revision) => revision,
        other => panic!("a revision is a number, not {other}"),
    }
}

/// Add a binding, by the call for it and by hand.
fn assign(session: &mut Session, document: &Val, subject: Val, grant: Val) -> Val {
    let args = [document.clone(), subject.clone(), grant.clone()];
    let made = session.call("policy::document::Policy::assign_subject", args);
    let mut parts = document.args("Policy").expect("a policy").to_vec();
    if let Val::List(bindings) = &mut parts[1] {
        bindings.push(con("Assignment", [con("Subject", [subject]), grant]));
    }
    let next = con("Policy", parts);
    let copy = session.call("policy::document::Policy::Clone::clone", [next.clone()]);
    made.assert_same(&copy, "a binding was not added at the end");
    next
}
