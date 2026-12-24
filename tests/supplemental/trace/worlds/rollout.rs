//! A service and its clients together. Contexts and calls cross the wire,
//! where they are lost, delayed or damaged, while policies are published and
//! releases with other descriptors replace the server.

use super::api::{Api, ENCODINGS, fixtures, releases};
use super::policy::{Style, ceiling, policy, server};
use super::{PROFILES, deadline, schema};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::Name;
use authz::client::Retention;
use authz::context::Profile;
use authz::freshness::Revision;
use authz::request::Encoding;
use authz::server::Server;

struct Peer {
    slot: usize,
    retention: Retention,
    release: usize,
    evidence: Evidence,
}

/// The states of the service that a client's contexts show.
#[derive(Clone, Copy, PartialEq)]
enum Evidence {
    Nothing,
    One(usize),
    Several,
}

/// A reply on its way back.
struct Reply {
    client: usize,
    ticket: usize,
    encoding: Encoding,
    /// No bytes if the server refused the query.
    body: Option<Vec<u8>>,
    state: usize,
    damaged: bool,
}

struct World<'a> {
    releases: &'a [Api],
    style: Style,
    server: usize,
    caller: usize,
    ceiling: Val,
    release: usize,
    /// Counts everything that can change an answer.
    state: usize,
    clients: Vec<Peer>,
    replies: Vec<Reply>,
}

const WHO: &str = "alice/s1";

fn form(encoding: Encoding) -> &'static str {
    match encoding {
        Encoding::Protobuf => "protobuf",
        Encoding::ProtoJson => "protojson",
    }
}

fn damage(choices: &mut Choices<'_>, body: &mut Vec<u8>) -> bool {
    if !choices.rarely(8) || body.is_empty() {
        return false;
    }
    let at = choices.below(body.len());
    match choices.below(3) {
        0 => body.truncate(at),
        1 => body[at] = choices.byte(),
        _ => drop(body.remove(at)),
    }
    true
}

impl<'a> World<'a> {
    fn api(&self) -> &'a Api {
        &self.releases[self.release]
    }

    fn pin(&self) -> Val {
        let args = [Val::Slot(self.server), Val::Slot(self.caller), text("r1")];
        con("server::Server::pin", args)
    }

    fn etag(&self, session: &Session) -> Val {
        text(
            session
                .get::<Server>(self.server)
                .expect("a live server")
                .descriptor_etag(),
        )
    }

    fn connect(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let retention = choices.pick(&[Retention::Single, Retention::Multi]);
        let Some(catalog) = self.api().interpret(session) else {
            return;
        };
        let made = session.call("client::Client::new", [catalog, text(WHO), val(retention)]);
        let Some(client) = made.slot() else { return };
        let args = [Val::Slot(client), self.etag(session)];
        if let Some(slot) = session.call("client::Client::with_etag", args).slot() {
            self.clients.push(Peer {
                slot,
                retention,
                release: self.release,
                evidence: Evidence::Nothing,
            });
        }
    }

    /// A query goes out. The server's reply is on its way, or lost.
    fn fetch(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let client = choices.below(self.clients.len());
        let peer = &self.clients[client];
        let slot = Val::Update(peer.slot);
        let sent = if matches!(peer.retention, Retention::Single) || choices.rarely(3) {
            session.call("client::Client::dispatch_root", [slot])
        } else {
            let api = self.api();
            let mut anchors: Vec<Name> = Vec::new();
            for _ in 0..1 + choices.below(2) {
                let anchor = Name::parse(if choices.rarely(2) {
                    api.parent(choices)
                } else {
                    api.name(choices)
                });
                let anchor = anchor.unwrap_or_else(|_| Name::root());
                if !anchors.contains(&anchor) {
                    anchors.push(anchor);
                }
            }
            let maximum: Profile = choices.pick(PROFILES);
            session.call(
                "client::Client::dispatch",
                [slot, val(&anchors), val(maximum)],
            )
        };
        let Some([sent]) = sent.args("Ok") else {
            return;
        };
        let Some([query, Val::Slot(ticket)]) = sent.args("pair") else {
            panic!("a dispatch returns a query and a ticket")
        };
        let encoding = choices.pick(ENCODINGS);
        let form = form(encoding);
        let encoded = session.call(&format!("context::Query::encode_{form}"), [query.clone()]);
        let Some(mut body) = bytes(&encoded) else {
            return;
        };
        let damaged = damage(choices, &mut body);
        let read = session.call(
            &format!("context::Query::decode_{form}"),
            [Val::Bytes(body)],
        );
        assert!(
            damaged || read.args("Ok") == Some(&[query.clone()][..]),
            "{query} reads back as {read}"
        );
        if choices.rarely(12) {
            return;
        }
        let mut reply = Reply {
            client,
            ticket: *ticket,
            encoding,
            body: None,
            state: self.state,
            damaged,
        };
        if let Some([query]) = read.args("Ok") {
            let token = Revision::new("a", 1, self.state as u64)
                .expect("a valid revision")
                .to_token();
            let source = con("freshness::Source::current", [val(&token)]);
            let expires = val(deadline(100 + choices.below(2) as i64 * 100));
            let snapshot = con("Snapshot", [source, expires.clone(), expires]);
            let answer = session.call(
                "server::Pin::query_permission_contexts",
                [self.pin(), query.clone(), snapshot],
            );
            if let Some(slot) = answer.slot().filter(|_| answer.args("Ok").is_some()) {
                let parts = session.call("server::QueryOutput::into_parts", [Val::Slot(slot)]);
                let Some([response, _]) = parts.args("pair") else {
                    return;
                };
                let encoded = session.call(
                    &format!("context::Response::encode_{form}"),
                    [response.clone()],
                );
                if let Some(mut body) = bytes(&encoded) {
                    let read = session.call(
                        &format!("context::Response::decode_{form}"),
                        [Val::Bytes(body.clone())],
                    );
                    assert_eq!(
                        read.args("Ok"),
                        Some(&[response.clone()][..]),
                        "a reply reads back as another"
                    );
                    reply.damaged |= damage(choices, &mut body);
                    reply.body = Some(body);
                }
            }
        }
        self.replies.push(reply);
    }

    fn deliver(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        if self.replies.is_empty() {
            return;
        }
        let at = if choices.rarely(3) {
            choices.below(self.replies.len())
        } else {
            0
        };
        let reply = self.replies.remove(at);
        let peer = &mut self.clients[reply.client];
        let client = Val::Update(peer.slot);
        let response = reply.body.and_then(|body| {
            let name = format!("context::Response::decode_{}", form(reply.encoding));
            let read = session.call(&name, [Val::Bytes(body)]);
            read.args("Ok").map(|read| read[0].clone())
        });
        let ticket = Val::Slot(reply.ticket);
        let receipt = match response {
            Some(response) => {
                let now = val(deadline(50));
                session.call("client::Client::receive", [client, ticket, response, now])
            }
            None => session.call("client::Client::receive_malformed", [client, ticket]),
        };
        let Val::Con(kind, _) = &receipt else {
            panic!("a receipt is a variant")
        };
        session.saw(format!("receipt/{kind}"));
        if kind == "Accepted" {
            let single = matches!(peer.retention, Retention::Single);
            let shown = Evidence::One(reply.state);
            peer.evidence = match peer.evidence {
                _ if reply.damaged => Evidence::Several,
                // One old context can answer for a part of the names.
                before if !single && before != Evidence::Nothing && before != shown => {
                    Evidence::Several
                }
                _ => shown,
            };
        }
        if self.release != peer.release && choices.rarely(2) {
            self.refresh(session, reply.client);
        }
    }

    fn refresh(&mut self, session: &mut Session, client: usize) {
        let Some(catalog) = self.api().interpret(session) else {
            return;
        };
        let etag = self.etag(session);
        let peer = &mut self.clients[client];
        let args = [Val::Update(peer.slot), catalog, etag];
        let made = session.call("client::Client::refresh_catalog", args);
        if made.args("Ok").is_some() {
            peer.release = self.release;
            peer.evidence = Evidence::Nothing;
        }
    }

    /// Predict a call and make it. A prediction from evidence that is
    /// complete and current agrees with the server.
    fn predict(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let peer = &self.clients[choices.below(self.clients.len())];
        let api = &self.releases[peer.release];
        let call = api.any_call(choices);
        let mut advice = con(
            "client::Client::at",
            [Val::Slot(peer.slot), val(deadline(60))],
        );
        if choices.rarely(6) {
            advice = con("client::Advice::Clone::clone", [advice]);
        }
        if choices.rarely(6) {
            advice = con(
                "client::Advice::with_profile",
                [advice, val(choices.pick(PROFILES))],
            );
        }
        let offer = session.call(
            "client::Advice::offer",
            [advice, call.clone(), self.ceiling.clone()],
        );
        let step = session.call("server::Pin::authorize", [self.pin(), call.clone()]);
        let truthful = [Evidence::Nothing, Evidence::One(self.state)].contains(&peer.evidence);
        let current = truthful && peer.release == self.release;
        let answer = step.outcome();
        let current_or_stale = if current { "current" } else { "stale" };
        let Some([Val::Con(kind, parts)]) = offer.args("Ok") else {
            let reason = offer.outcome().to_owned();
            session.saw(format!("{current_or_stale}/{reason}/{answer}"));
            if current {
                match reason.as_str() {
                    "Unimplemented" => assert_eq!(answer, reason, "{call}"),
                    "Ceiling" => assert_ne!(answer, "Ready", "{call} is beyond the ceiling"),
                    _ => {}
                }
            }
            return;
        };
        let Some(Val::Con(verdict, _)) = parts.first() else {
            return;
        };
        // The crate refuses each call that creates at the root, as if it
        // created a resource of the type of the service.
        if verdict == "Allow" && answer == "PermissionDenied" && api.creates_at_root(&call) {
            session.saw("root creation/PermissionDenied".into());
            return;
        }
        session.saw(format!("{current_or_stale}/{kind}/{verdict}/{answer}"));
        if current {
            match verdict.as_str() {
                "Allow" => assert_ne!(answer, "PermissionDenied", "{call} was offered"),
                "DenyPolicy" | "DenyCeiling" => {
                    assert_ne!(answer, "Ready", "{call} was not offered")
                }
                _ => {}
            }
        }
    }

    fn act(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        match choices.below(16) {
            0..4 => self.fetch(choices, session),
            4..8 => self.deliver(choices, session),
            8 => {
                let next = policy(choices, self.api(), self.style);
                let args = [Val::Update(self.server), next];
                let made = session.call("server::Server::replace_policy", args);
                self.state += usize::from(made.args("Ok").is_some());
            }
            9 if choices.rarely(2) => {
                let release = choices.below(self.releases.len());
                if let Some(server) = server(choices, session, &self.releases[release], self.style)
                {
                    self.server = server;
                    self.release = release;
                    self.state += 1;
                }
            }
            10 if choices.rarely(2) => self.connect(choices, session),
            11 if choices.rarely(2) => {
                let client = choices.below(self.clients.len());
                let peer = &mut self.clients[client];
                session.call("client::Client::invalidate", [Val::Update(peer.slot)]);
                peer.evidence = Evidence::Nothing;
            }
            _ => self.predict(choices, session),
        }
    }
}

fn bytes(encoded: &Val) -> Option<Vec<u8>> {
    match encoded {
        Val::Bytes(bytes) => Some(bytes.clone()),
        Val::Con(name, parts) if name == "Ok" => bytes(&parts[0]),
        _ => None,
    }
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    let style = choices.pick(&[Style::Full, Style::Additive]);
    let made: Vec<Api>;
    let releases = match choices.below(4) {
        0 | 1 => {
            // Unrelated methods under the same names are the largest change.
            made = (0..4)
                .filter_map(|_| schema::api(choices))
                .take(2)
                .collect();
            &made
        }
        2 => std::slice::from_ref(&fixtures()[choices.below(fixtures().len())]),
        _ => releases(),
    };
    if releases.is_empty() {
        return;
    }
    let release = choices.below(releases.len());
    let api = &releases[release];
    let Some(server) = (0..6).find_map(|_| server(choices, session, api, style)) else {
        return;
    };
    let ceiling = val(ceiling(choices, api));
    let identity = con("CallerIdentity", [text("alice"), text(WHO)]);
    let caller = con("server::Caller::new", [identity]);
    let made = session.call("server::Caller::with_ceiling", [caller, ceiling.clone()]);
    let Some(caller) = made.slot() else { return };
    let mut world = World {
        releases,
        style,
        server,
        caller,
        ceiling,
        release,
        state: 1,
        clients: Vec::new(),
        replies: Vec::new(),
    };
    let pin = [Val::Slot(server), Val::Slot(caller), text("r1")];
    if session
        .call("server::Server::pin", pin)
        .args("Ok")
        .is_none()
    {
        return;
    }
    world.connect(choices, session);
    world.connect(choices, session);
    if world.clients.is_empty() {
        return;
    }
    for _ in 0..40 {
        world.act(choices, session);
        if choices.is_empty() {
            return;
        }
    }
}
