//! Two clients over their whole lives: replies come late, out of order, to
//! the wrong client, or not at all, while sessions and descriptors change.

use super::{NAMES, PROFILES, deadline, name, now, option, response, text};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text as string};
use authz::Name;
use authz::client::{AliasHint, Client, Features, Retention};
use authz::context::{Context, Profile};
use authz::descriptor::{AccessClass, AuthzExtensions};
use authz::policy::{Ceiling, Limit, ResourceType};
use authz::request::Encoding;

const SERVICE: &str = "widgets.v1.WidgetService";

fn extensions(choices: &mut Choices<'_>) -> AuthzExtensions {
    let reference = AuthzExtensions::REFERENCE;
    choices.usually(&[
        reference,
        AuthzExtensions {
            method: 50_001,
            ..reference
        },
    ])
}

/// A client, and what its contract says that it remembers.
struct Peer {
    slot: usize,
    retention: Retention,
    session: String,
    /// The tickets that no later event has superseded.
    live: Vec<usize>,
    subject: Option<String>,
    floor: Option<String>,
}

/// What a ticket is to the client that its reply goes to.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Status {
    Live,
    Superseded,
    Foreign,
    /// Of another client that took the same session identifier, which the
    /// contract tells callers not to do. Either answer is right.
    Shared,
}

/// A dispatch whose reply has not arrived.
struct Open {
    ticket: usize,
    from: usize,
    session: String,
    anchors: Vec<Name>,
    maximum: Profile,
}

fn descriptors(choices: &mut Choices<'_>) -> Vec<Val> {
    let file = choices.usually(&["widgets.pb", "get.pb"]);
    let service = if choices.rarely(8) {
        "widgets.v1.Missing"
    } else {
        SERVICE
    };
    vec![Val::File(file), string(service)]
}

fn catalog(choices: &mut Choices<'_>, session: &mut Session) -> Option<Val> {
    let args = descriptors(choices);
    session
        .call("descriptor::Catalog::interpret", args)
        .slot()
        .map(Val::Slot)
}

fn ceiling(choices: &mut Choices<'_>) -> Ceiling {
    match choices.below(3) {
        0 => Ceiling::Unrestricted,
        1 => Ceiling::Restricted(choices.list(2, |choices| Limit {
            resource: choices.pick(&[
                ResourceType::Any,
                ResourceType::Exact("widgets.example/Widget".into()),
            ]),
            class: choices.pick(&[AccessClass::Read, AccessClass::Create, AccessClass::Execute]),
        })),
        _ => Ceiling::Restricted(Vec::new()),
    }
}

fn call(choices: &mut Choices<'_>) -> Val {
    // The names that each method takes are at these places in `NAMES`.
    let (rpc, field, fitting) = if choices.rarely(16) {
        ("Nope", "name", [1, 7])
    } else {
        choices.pick(&[
            ("GetWidget", "name", [1, 7]),
            ("ListWidgets", "parent", [3, 6]),
        ])
    };
    let target = if choices.rarely(8) {
        "companies/A/teams/-"
    } else if choices.rarely(6) {
        choices.pick(NAMES)
    } else {
        NAMES[choices.pick(&fitting)]
    };
    let body = if choices.rarely(12) {
        choices.bytes(16).to_vec()
    } else {
        format!("{{\"{field}\":\"{target}\"}}").into_bytes()
    };
    let rpc = string(&format!("{SERVICE}/{rpc}"));
    con("Call", [rpc, val(Encoding::ProtoJson), Val::Bytes(body)])
}

fn create(choices: &mut Choices<'_>, session: &mut Session) -> Option<Peer> {
    let retention = choices.pick(&[Retention::Single, Retention::Multi]);
    let name = text(choices, &["s1", "s2", "s1", ""]);
    let who = string(&name);
    let made = if choices.rarely(2) {
        let features = choices.pick(&[Features::Core, Features::FieldGuards]);
        let mut args = descriptors(choices);
        args.extend([val(extensions(choices)), val(features), who, val(retention)]);
        session.call("client::Client::from_descriptors", args)
    } else {
        let catalog = catalog(choices, session)?;
        session.call("client::Client::new", [catalog, who, val(retention)])
    };
    let mut slot = made.slot()?;
    if choices.rarely(2) {
        let etag = string(&text(choices, &["e1", "e2", ""]));
        slot = session
            .call("client::Client::with_etag", [Val::Slot(slot), etag])
            .slot()?;
    }
    Some(Peer {
        slot,
        retention,
        session: name,
        live: Vec::new(),
        subject: None,
        floor: None,
    })
}

/// Everything a client shows without choosing a target.
fn observe(session: &mut Session, peer: &Peer) -> [Val; 2] {
    let subject = session.call("client::Client::subject_context", [Val::Slot(peer.slot)]);
    assert_eq!(subject, option(peer.subject.as_deref()), "another subject");
    let etag = session.call("client::Client::loaded_etag", [Val::Slot(peer.slot)]);
    [subject, etag]
}

/// What a client can say now, to see whether an event changed it.
fn evidence(session: &mut Session, peer: &Peer) -> Vec<Val> {
    let advice = con(
        "client::Client::at",
        [Val::Slot(peer.slot), val(deadline(50))],
    );
    let mut shown = observe(session, peer).to_vec();
    let everything = val(Ceiling::Unrestricted);
    shown.push(session.call("client::Advice::discover", [advice.clone(), everything]));
    for name in &NAMES[..3] {
        let name = Name::parse(name).unwrap_or_else(|_| Name::root());
        shown.push(session.call("client::Advice::allowed_keys", [advice.clone(), val(name)]));
    }
    shown
}

/// The keys at one place, now and later. Time alone allows nothing new, so an
/// expired denial does not bring back what it denied.
fn wait(choices: &mut Choices<'_>, session: &mut Session, peer: &Peer) {
    let place = val(name(choices));
    let mut keys = |seconds| {
        let advice = con(
            "client::Client::at",
            [Val::Slot(peer.slot), val(deadline(seconds))],
        );
        let shown = session.call("client::Advice::allowed_keys", [advice, place.clone()]);
        match shown.args("some") {
            Some([Val::List(keys)]) => keys.clone(),
            _ => Vec::new(),
        }
    };
    let [early, late] = [keys(50), keys(150)];
    assert!(
        late.iter().all(|key| early.contains(key)),
        "time alone allowed {late:?} at {place}"
    );
    let change = if late.len() < early.len() {
        "fewer"
    } else {
        "same"
    };
    session.saw(format!("wait/{change}"));
}

fn ask(choices: &mut Choices<'_>, session: &mut Session, peer: &Peer) {
    let mut advice = con(
        "client::Client::at",
        [Val::Slot(peer.slot), val(now(choices))],
    );
    if choices.rarely(4) {
        advice = con(
            "client::Advice::with_profile",
            [advice, val(choices.pick(PROFILES))],
        );
    }
    let answer = match choices.below(5) {
        0 => session.call("client::Advice::allowed_keys", [advice, val(name(choices))]),
        1 => session.call(
            "client::Advice::offer",
            [advice, call(choices), val(ceiling(choices))],
        ),
        2 => session.call("client::Advice::discover", [advice, val(ceiling(choices))]),
        3 => session.call(
            "client::Advice::usable_methods_at",
            [advice, val(name(choices)), val(ceiling(choices))],
        ),
        _ => {
            let aliases = choices.list(2, |choices| match choices.below(3) {
                0 => AliasHint::Resolved {
                    supplied: name(choices),
                    target: name(choices),
                },
                1 => AliasHint::InPlace(name(choices)),
                _ => AliasHint::Unknown(name(choices)),
            });
            session.call(
                "client::Advice::offer_with_aliases",
                [advice, call(choices), val(ceiling(choices)), val(&aliases)],
            )
        }
    };
    if let Some([reason]) = answer.args("Err") {
        session.saw(format!("offer/Err/{reason}").replace(['(', ')'], ""));
    }
    if let Some([Val::Con(kind, parts)]) = answer.args("Ok")
        && let Some(Val::Con(verdict, _)) = parts.first()
    {
        session.saw(format!("offer/{kind}/{verdict}"));
    }
}

/// Take a reply to a client, and hold the client to its contract.
fn settle(
    session: &mut Session,
    peer: &mut Peer,
    open: Open,
    receive: impl FnOnce(&mut Session, [Val; 2]) -> Val,
) -> Val {
    let status = if open.from != peer.slot {
        if open.session == peer.session {
            Status::Shared
        } else {
            Status::Foreign
        }
    } else if peer.live.contains(&open.ticket) {
        Status::Live
    } else {
        Status::Superseded
    };
    let before = evidence(session, peer);
    let args = [Val::Update(peer.slot), Val::Slot(open.ticket)];
    let receipt = receive(session, args);
    let Val::Con(kind, parts) = &receipt else {
        panic!("a receipt is a variant")
    };
    let reason = match parts.first() {
        Some(Val::Con(reason, _)) => format!("/{reason}"),
        _ => String::new(),
    };
    session.saw(format!("{:?}/{status:?}/{kind}{reason}", peer.retention));
    let ignored = kind == "Ignored";
    match status {
        Status::Live => assert!(!ignored, "a reply to a live ticket was ignored"),
        Status::Superseded | Status::Foreign => {
            assert!(ignored, "a reply to a dead ticket gave {receipt}");
        }
        Status::Shared => {}
    }
    if !ignored {
        if peer.retention == Retention::Single {
            peer.live.clear();
        }
        peer.live.retain(|&ticket| ticket != open.ticket);
    }
    if ignored || kind == "Rejected" || kind == "Unchanged" {
        assert_eq!(
            evidence(session, peer),
            before,
            "{receipt} changed the client"
        );
    }
    receipt
}

/// Whether two contexts for different anchors claim one requested anchor.
fn is_claimed_twice(contexts: &[Context]) -> bool {
    contexts.iter().enumerate().any(|(index, one)| {
        contexts[..index].iter().any(|other| {
            one.anchor != other.anchor
                && one
                    .requested_anchors
                    .iter()
                    .any(|name| other.requested_anchors.contains(name))
        })
    })
}

/// Usually the oldest reply this client waits for, and sometimes any.
fn deliver(choices: &mut Choices<'_>, peer: &Peer, open: &mut Vec<Open>) -> Open {
    let own = open.iter().position(|open| open.from == peer.slot);
    match own {
        Some(index) if !choices.rarely(4) => open.remove(index),
        _ => open.remove(choices.below(open.len())),
    }
}

/// What a client learns from one reply about the service root.
fn from_root(choices: &mut Choices<'_>, session: &mut Session, peer: &Peer) {
    let service = service(session, peer);
    let anchor = if choices.rarely(6) {
        name(choices)
    } else {
        Name::root()
    };
    let profile = if choices.rarely(8) {
        choices.pick(PROFILES)
    } else {
        Profile::GrantShaped
    };
    let reply = val(response(choices, &service, profile, &[anchor]));
    let catalog = con("client::Client::catalog", [Val::Slot(peer.slot)]);
    let etag = match choices.below(4) {
        0 => con("none", []),
        other => con("some", [string(["e1", "e2", ""][other - 1])]),
    };
    let now = val(now(choices));
    let args = [catalog.clone(), reply.clone(), etag, now.clone()];
    session.call("descriptor::Catalog::root_snapshot", args.clone());
    let advice = con(
        "client::RootSnapshot::advice",
        [con("descriptor::Catalog::root_snapshot", args)],
    );
    let (call, ceiling) = (call(choices), val(ceiling(choices)));
    session.call(
        "client::Advice::offer",
        [advice.clone(), call.clone(), ceiling.clone()],
    );
    session.call("client::Advice::allowed_keys", [advice, val(name(choices))]);
    let args = [catalog, reply, call, ceiling, now];
    session.call("descriptor::Catalog::offer_from_root", args);
}

/// New descriptors end every fetch. The floor and the subject stay.
fn refreshed(peer: &mut Peer, made: &Val) {
    if made.args("Ok").is_some() {
        peer.live.clear();
    }
}

/// The logical name of the API that a client has loaded.
fn service(session: &Session, peer: &Peer) -> String {
    let catalog = session.get::<Client>(peer.slot).map(Client::catalog);
    catalog
        .and_then(|catalog| catalog.api_service())
        .unwrap_or_default()
        .into()
}

fn act(choices: &mut Choices<'_>, session: &mut Session, peer: &mut Peer, open: &mut Vec<Open>) {
    let client = Val::Update(peer.slot);
    // Most turns build evidence up. A disruption is rarer, so that there is
    // something for it to disturb.
    let turn = match choices.below(16) {
        turn @ 0..12 => turn,
        12 => 12 + choices.below(6),
        _ => return,
    };
    match turn {
        0..4 => {
            let multi = matches!(peer.retention, Retention::Multi);
            let root = if multi {
                choices.rarely(3)
            } else {
                !choices.rarely(8)
            };
            let (sent, anchors, maximum) = if root {
                let sent = session.call("client::Client::dispatch_root", [client]);
                (sent, vec![Name::root()], Profile::GrantShaped)
            } else {
                let anchors = if choices.rarely(8) {
                    choices.list(3, name)
                } else {
                    // These have contexts of their own.
                    let place = NAMES[choices.pick(&[1, 3, 3, 7])];
                    vec![Name::parse(place).expect("listed names are valid")]
                };
                let maximum = choices.pick(PROFILES);
                let args = [client, val(&anchors), val(maximum)];
                (
                    session.call("client::Client::dispatch", args),
                    anchors,
                    maximum,
                )
            };
            let Some(ticket) = sent.slot() else { return };
            let query = sent.args("Ok").and_then(|sent| sent[0].args("pair"));
            let query = query.and_then(|parts| parts[0].args("Query"));
            assert_eq!(
                query.map(|query| &query[3]),
                Some(&option(peer.floor.as_deref())),
                "a query asks for another floor"
            );
            if peer.retention == Retention::Single {
                peer.live.clear();
            }
            peer.live.push(ticket);
            open.push(Open {
                ticket,
                from: peer.slot,
                session: peer.session.clone(),
                anchors,
                maximum,
            });
        }
        // Replies take most turns, so that evidence builds up.
        4..11 if !open.is_empty() => {
            let open = deliver(choices, peer, open);
            let service = service(session, peer);
            let reply = response(choices, &service, open.maximum, &open.anchors);
            let now = val(now(choices));
            let in_one = choices.rarely(3);
            let receipt = settle(session, peer, open, |session, [client, ticket]| {
                if in_one {
                    let reply = con("Typed", [val(&reply)]);
                    let reply = session.call("client::Delivery::Clone::clone", [reply]);
                    return session.call("client::Client::finish", [client, ticket, reply, now]);
                }
                let args = [client, ticket, val(&reply), now];
                session.call("client::Client::receive", args)
            });
            // Such a reply is discarded as a whole, whatever else is right.
            if is_claimed_twice(&reply.contexts) {
                let Val::Con(kind, reason) = &receipt else {
                    panic!("a receipt is a variant")
                };
                assert!(
                    matches!(kind.as_str(), "Cleared" | "Rejected" | "Ignored"),
                    "an anchor claimed twice gave {receipt}"
                );
                if reason
                    .first()
                    .is_some_and(|reason| *reason == con("Malformed", []))
                {
                    session.saw(format!("claimed twice/{kind}"));
                }
            }
            if receipt.args("Accepted").is_some() {
                let subject = &reply.stamp.subject;
                // Overlapping replies must not switch the subject back.
                if peer.subject.as_ref().is_some_and(|known| known != subject) {
                    peer.live.clear();
                }
                peer.subject = Some(reply.stamp.subject);
                peer.floor = Some(reply.stamp.token);
            }
            for read in ["accepted", "discarded_contexts", "refresh"] {
                session.call(&format!("client::Receipt::{read}"), [receipt.clone()]);
            }
        }
        11 if !open.is_empty() => {
            let open = deliver(choices, peer, open);
            let end = choices.pick(&["", "Malformed", "TransportError", "Cancelled"]);
            let now = val(now(choices));
            settle(session, peer, open, |session, [client, ticket]| {
                if end.is_empty() {
                    return session.call("client::Client::receive_malformed", [client, ticket]);
                }
                let args = [client, ticket, con(end, []), now];
                session.call("client::Client::finish", args)
            });
        }
        12 => {
            session.call("client::Client::invalidate", [client]);
            peer.live.clear();
        }
        13 => {
            let who = text(choices, &["s3", "s2", "s1", ""]);
            let made = session.call("client::Client::sign_in", [client, string(&who)]);
            if made.args("Ok").is_some() {
                *peer = Peer {
                    slot: peer.slot,
                    retention: peer.retention,
                    session: who,
                    live: Vec::new(),
                    subject: None,
                    floor: None,
                };
            }
        }
        14 => {
            let etag = string(&text(choices, &["e1", "e2", ""]));
            if let Some(catalog) = catalog(choices, session) {
                let args = [client, catalog, etag];
                let made = session.call("client::Client::refresh_catalog", args);
                refreshed(peer, &made);
            }
        }
        15 => {
            let features = choices.pick(&[Features::Core, Features::FieldGuards]);
            let mut args = vec![client];
            args.extend(descriptors(choices));
            args.extend([
                val(extensions(choices)),
                val(features),
                string(&text(choices, &["e1", "e2", ""])),
            ]);
            let made = session.call("client::Client::refresh_descriptors", args);
            refreshed(peer, &made);
        }
        16 => {
            let now = val(now(choices));
            let removed = session.call("client::Client::evict_expired", [client, now]);
            let changed = if matches!(removed, Val::Num(0)) {
                "none"
            } else {
                "some"
            };
            session.saw(format!("evict_expired/{changed}"));
        }
        17 => {
            let max_slots = val(choices.below(4));
            let removed = session.call("client::Client::retain_slots", [client, max_slots]);
            let changed = if matches!(removed, Val::Num(0)) {
                "none"
            } else {
                "some"
            };
            session.saw(format!("retain_slots/{changed}"));
        }
        _ => {}
    }
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let mut peers: Vec<_> = (0..2).filter_map(|_| create(choices, session)).collect();
    if peers.is_empty() {
        return;
    }
    let mut open = Vec::new();
    for _ in 0..40 {
        let peer = choices.below(peers.len());
        let peer = &mut peers[peer];
        act(choices, session, peer, &mut open);
        observe(session, peer);
        if choices.rarely(8) {
            from_root(choices, session, peer);
        }
        ask(choices, session, peer);
        if choices.rarely(4) {
            wait(choices, session, peer);
        }
        if choices.is_empty() {
            return;
        }
    }
}
