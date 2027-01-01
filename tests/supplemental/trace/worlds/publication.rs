//! Proofs that are cached and served again: across sessions and principals,
//! after policy changes, and close to every deadline.

use super::api::Api;
use super::policy::{Style, caller, policy, server};
use super::{PROFILES, deadline, schema, time};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::Name;
use authz::context::Query;
use authz::freshness::{Revision, Timestamp};
use authz::server::Visibility;

struct Caller {
    slot: usize,
    /// Everything that affects its policy, but not its session.
    digest: String,
}

struct World<'a> {
    api: &'a Api,
    style: Style,
    server: usize,
    callers: Vec<Caller>,
    /// What a cache holds, by slot.
    proofs: Vec<usize>,
    counter: u64,
}

/// One request for a context, as each call takes it.
struct Ask {
    pin: Val,
    query: Val,
    aliases: Val,
    snapshot: Val,
    digest: Val,
    expires: Timestamp,
}

/// The call that makes a caller, without its session.
fn digest(make: &Val) -> String {
    make.to_string().replace("/s1", "").replace("/s2", "")
}

fn snapshot(choices: &mut Choices<'_>, counter: u64, proof: Timestamp, session: Timestamp) -> Val {
    let revision = Revision::new("a", 1, counter).expect("a valid revision");
    let source = if choices.rarely(4) {
        let state = choices.pick(&["Active", "Active", "FloorUnplaceable", "Retired"]);
        con(
            "freshness::Source::replica",
            [val(revision), Val::Num(1), con(state, [])],
        )
    } else {
        let token = val(revision.to_token());
        if choices.rarely(6) {
            con("freshness::Source::current", [token])
        } else {
            con("freshness::Source::current_at", [token, val(revision)])
        }
    };
    con("Snapshot", [source, val(proof), val(session)])
}

impl World<'_> {
    fn query(&self, choices: &mut Choices<'_>) -> Query {
        let count = if choices.rarely(6) {
            choices.below(4)
        } else {
            1
        };
        Query {
            service: if choices.rarely(16) {
                choices.pick(&["", "other.example"]).into()
            } else {
                self.api.domain.clone()
            },
            anchors: (0..count)
                .map(|_| match choices.below(4) {
                    0 => Name::root(),
                    1 => Name::parse("companies/A/teams/me").expect("a valid name"),
                    2 => Name::parse(self.api.parent(choices)).unwrap_or_else(|_| Name::root()),
                    _ => Name::parse(self.api.name(choices)).unwrap_or_else(|_| Name::root()),
                })
                .collect(),
            maximum: choices.pick(PROFILES),
            floor: if choices.rarely(4) {
                Some(
                    choices
                        .pick(&["v1:a:1:1", "", "v1:a:1:99", "v1:b:9:9", "bad"])
                        .into(),
                )
            } else {
                None
            },
        }
    }

    fn aliases(&self, choices: &mut Choices<'_>) -> Val {
        if !choices.rarely(3) {
            return Val::List(Vec::new());
        }
        let supplied = val(Name::parse("companies/A/teams/me").expect("a valid name"));
        let target = choices.pick(&["companies/A/teams/B", "companies/A/teams/B2", "other/x"]);
        let visibility = choices.pick(&[
            Visibility::Readable,
            Visibility::OwnResource,
            Visibility::Hidden,
        ]);
        let alias = if choices.rarely(4) {
            con("Missing", [supplied])
        } else {
            let target = val(Name::parse(target).expect("a valid name"));
            con("Resolved", [supplied, target, val(visibility)])
        };
        Val::List(vec![alias])
    }

    fn ask(&self, choices: &mut Choices<'_>, session: &mut Session) -> Option<Ask> {
        let caller = &self.callers[choices.below(self.callers.len())];
        let args = [Val::Slot(self.server), Val::Slot(caller.slot), text("r1")];
        session
            .call("server::Server::pin", args.clone())
            .args("Ok")?;
        // A host that forgets something in its digest gets right answers too,
        // as long as the caller and the policy themselves say what changed.
        let digest = if choices.rarely(4) {
            choices.pick(&["same", ""])
        } else {
            caller.digest.as_str()
        };
        let (proof_expiry, session_expiry) = if choices.rarely(4) {
            (time(choices), time(choices))
        } else {
            (deadline(200), choices.pick(&[deadline(300), deadline(150)]))
        };
        Some(Ask {
            pin: con("server::Server::pin", args),
            query: val(self.query(choices)),
            aliases: self.aliases(choices),
            snapshot: snapshot(choices, self.counter, proof_expiry, session_expiry),
            digest: text(digest),
            expires: proof_expiry.earlier(session_expiry),
        })
    }

    fn serve(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let Some(ask) = self.ask(choices, session) else {
            return;
        };
        let call = [
            ask.pin.clone(),
            ask.query.clone(),
            ask.snapshot.clone(),
            ask.aliases.clone(),
        ];
        let mut keyed = call.to_vec();
        keyed.push(ask.digest.clone());
        let keys = session.call("server::Pin::cache_keys", keyed);
        let Val::List(keys) = keys else {
            unreachable!("keys are a list")
        };
        let fresh = session.call("server::Pin::query_with_aliases", call.clone());
        if ask.aliases == Val::List(Vec::new()) {
            let args = [ask.pin.clone(), ask.query.clone(), ask.snapshot.clone()];
            let plain = session.call("server::Pin::query_permission_contexts", args);
            plain.assert_same(&fresh, "no aliases differ from an empty list");
        }
        session.saw(format!("query/{}", fresh.outcome()));
        if ask.aliases == Val::List(Vec::new())
            && let Some([server, caller, _]) = ask.pin.args("server::Server::pin")
        {
            let args = [
                server.clone(),
                caller.clone(),
                ask.query.clone(),
                ask.snapshot.clone(),
            ];
            let direct = session.call("server::Server::query_permission_contexts", args);
            direct.assert_same(&fresh, "a server and its pin differ");
        }
        let expires = session.call("context::Snapshot::expires", [ask.snapshot.clone()]);
        assert_eq!(expires, val(ask.expires));
        // Usually what a cache finds under these keys, and sometimes the rest.
        let entry = |session: &Session, slot: usize| {
            let proof = session.get::<authz::server::cache::SharedProof>(slot);
            proof.map(|proof| (text(&proof.key()), proof.expires()))
        };
        let everything = choices.rarely(6);
        let held: Vec<_> = self
            .proofs
            .iter()
            .filter(|slot| {
                let fits = entry(session, **slot).is_some_and(|(key, _)| keys.contains(&key));
                (fits || everything) && !choices.rarely(6)
            })
            .copied()
            .collect();
        let now = if choices.rarely(3) {
            time(choices)
        } else {
            deadline(50)
        };
        let slots = held.iter().map(|slot| Val::Slot(*slot)).collect();
        let mut served = call.to_vec();
        served.push(con(
            "Reuse",
            [ask.digest.clone(), Val::List(slots), val(now)],
        ));
        let served = session.call("server::Pin::query_with_proofs", served);
        let hit = held.iter().any(|slot| {
            entry(session, *slot)
                .is_some_and(|(key, expires)| keys.contains(&key) && !expires.is_expired_at(now))
        });
        let Some(output) = served.slot() else {
            served.assert_same(&fresh, "a cache changes an error");
            session.saw("proofs/error".into());
            return;
        };
        session.saw(format!("proofs/{}", if hit { "hit" } else { "miss" }));
        assert_eq!(
            response(&served),
            response(&fresh),
            "a hit differs from a fresh answer"
        );
        let expires = expiry(&served).expect("a response has a deadline");
        assert!(
            expires.earlier(ask.expires) == expires,
            "a hit extends a deadline"
        );
        assert!(hit || expires == ask.expires, "nothing shortens a deadline");
        let made = session.call("server::QueryOutput::shared_proofs", [Val::Slot(output)]);
        if let Val::List(made) = made {
            for proof in made.iter().filter_map(Val::slot) {
                let clone = "server::cache::SharedProof::Clone::clone";
                let copy = session.call(clone, [Val::Slot(proof)]).slot();
                self.proofs.extend(copy);
            }
        }
        session.call("server::QueryOutput::into_parts", [Val::Slot(output)]);
    }

    fn act(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        match choices.below(8) {
            0 => {
                // The host moves its revision along with the grants.
                self.counter += 1;
                let next = policy(choices, self.api, self.style);
                session.call(
                    "server::Server::replace_policy",
                    [Val::Update(self.server), next],
                );
            }
            1 => self.counter += 1,
            2 => self.join(choices, session),
            _ => self.serve(choices, session),
        }
    }

    fn join(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let make = caller(choices, self.api, self.style);
        let digest = digest(&make);
        if let Val::Con(name, args) = make {
            let slot = session.call(&name, args).slot();
            self.callers
                .extend(slot.map(|slot| Caller { slot, digest }));
        }
    }
}

/// The parts of a response, wherever the call put it.
fn find(value: &Val) -> Option<&[Val]> {
    match value {
        Val::Con(name, parts) if name == "Response" => Some(parts),
        Val::Con(_, parts) => parts.iter().find_map(find),
        _ => None,
    }
}

/// A response without its deadline, which a cached proof can only shorten.
fn response(value: &Val) -> Option<Vec<Val>> {
    let mut parts = find(value)?.to_vec();
    if let Val::Con(_, stamp) = &mut parts[0] {
        stamp.pop();
    }
    Some(parts)
}

fn expiry(value: &Val) -> Option<Timestamp> {
    let stamp = find(value)?[0].args("Stamp")?;
    crate::trace::objects::plain(stamp.last()?).ok()
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let mut made = None;
    let api = schema::any(choices, 3, &mut made);
    let style = choices.pick(&[Style::Full, Style::Additive]);
    let Some(server) = (0..6).find_map(|_| server(choices, session, api, style)) else {
        return;
    };
    let mut world = World {
        api,
        style,
        server,
        callers: Vec::new(),
        proofs: Vec::new(),
        counter: 1,
    };
    while world.callers.len() < 2 {
        world.join(choices, session);
    }
    for _ in 0..24 {
        world.act(choices, session);
        if choices.is_empty() {
            return;
        }
    }
}
