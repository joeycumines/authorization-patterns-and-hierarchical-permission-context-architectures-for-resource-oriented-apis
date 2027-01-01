//! Clients: what they conclude from replies, and what they offer.
//!
//! A client answers these, one JSON object for each:
//!
//! * `{"open": {"descriptors" | "manifest": …, "etag": …, "mode": …}}`: starts
//!   again. The descriptors are the base64 of a `FileDescriptorSet`, the
//!   manifest is a JSON text, and the mode is `single` or `multi`.
//! * `{"refresh": {"descriptors" | "manifest": …, "etag": …}}`: the API has
//!   changed. `{"signIn": {}}`, `{"invalidate": {}}`, `{"evictExpired":
//!   {"now": …}}` and `{"retainSlots": {"count": …}}` do what they say. A time is
//!   a text of the nanoseconds since 1970.
//! * `{"learnAlias": {"supplied": …, "target": …}}`: remembers what an alias
//!   stands for, until somebody else is signed in or answered. It can be
//!   `refused`. What an offer says of the same name counts instead.
//! * `{"dispatch": {"anchors": […], "maximum": …}}`: answers with the `request`
//!   that it sends, in base64, or that it `refused`. The queries of one client
//!   count from 0.
//! * `{"finish": {"ticket": …, "protobuf" | "json" | "malformed" | "failed": …,
//!   "now": …}}`: the reply, as it arrived. It answers with the `receipt`.
//! * `{"offer": {"rpc": …, "protobuf" | "json": …, "ceiling": …, "hints": […],
//!   "maximum": …, "now": …}}`: answers with the `offer`. With a `reply` in
//!   binary, the client keeps nothing, and the reply is all that it knows.
//! * `{"usableAt": …}`, `{"discover": …}`, `{"allowedKeys": …}`: the lists.
//!
//! What a client may conclude follows from what it has got, so every client
//! gives the same answers. No client is told what the server knows.

use super::case::{Api, base64, unbase64};
use super::peer::{CLIENT, Peer, hello};
use super::policy;
use authz::client::{
    Advice, AliasHint, Client, ClientError, Delivery, Features, Offer, Receipt, RefreshAction,
    Rejection, Retention, Ticket, Unavailable, Verdict,
};
use authz::context::{Profile, Response};
use authz::freshness::Timestamp;
use authz::policy::Ceiling;
use authz::request::{Call, Encoding};
use authz::{Name, Region};
use serde_json::{Value, json};
use std::io;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Way {
    /// What the crate says, and nothing else.
    Plain,
    /// Another user's reply counts.
    CrossSession,
    /// A reply that is older than the evidence replaces it.
    StaleFloor,
    /// The clock stands still.
    Expired,
    /// What is not known is allowed.
    Hopeful,
    /// A changed API leaves the evidence as it was.
    Outdated,
    /// The field guards of a write are ignored.
    Unguarded,
    /// An alias stands for the same with the next user.
    Remembering,
}

impl Way {
    pub const MISTAKES: [Self; 7] = [
        Self::CrossSession,
        Self::StaleFloor,
        Self::Expired,
        Self::Hopeful,
        Self::Outdated,
        Self::Unguarded,
        Self::Remembering,
    ];
}

/// The crate's client as a peer.
pub struct Adviser<'a> {
    api: &'a Api,
    way: Way,
    client: Client,
    tickets: Vec<Option<Ticket>>,
    aliases: Vec<(String, String)>,
}

impl<'a> Adviser<'a> {
    pub fn new(api: &'a Api, way: Way) -> Self {
        let client = api.client(Features::FieldGuards, Retention::Multi);
        Self {
            api,
            way,
            client,
            tickets: Vec::new(),
            aliases: Vec::new(),
        }
    }

    fn features(&self) -> Features {
        if self.way == Way::Unguarded {
            Features::Core
        } else {
            Features::FieldGuards
        }
    }

    fn open(&mut self, open: &Value) {
        let mode = if open["mode"] == "single" {
            Retention::Single
        } else {
            Retention::Multi
        };
        let client = self.api.client(self.features(), mode);
        self.client = match open["etag"].as_str() {
            Some(etag) => client.with_etag(etag).expect("a tag"),
            None => client,
        };
        self.tickets.clear();
        self.aliases.clear();
    }

    fn dispatch(&mut self, dispatch: &Value) -> Value {
        let anchors = dispatch["anchors"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str);
        let Some(anchors) = anchors.map(name).collect() else {
            return json!({ "refused": true });
        };
        let (query, ticket) = match self.client.dispatch(anchors, profile(&dispatch["maximum"])) {
            Ok(sent) => sent,
            Err(ClientError::GenerationExhausted) => panic!("so many queries"),
            Err(_) => return json!({ "refused": true }),
        };
        self.tickets.push(Some(ticket));
        json!({ "request": base64(&query.encode_protobuf()) })
    }

    fn finish(&mut self, finish: &Value) -> Value {
        let before = self.client.subject_context().map(String::from);
        let receipt = self.receive(finish);
        let is_same = before.is_none() || before.as_deref() == self.client.subject_context();
        if !is_same && self.way != Way::Remembering {
            self.aliases.clear();
        }
        receipt
    }

    fn receive(&mut self, finish: &Value) -> Value {
        let index = finish["ticket"]
            .as_u64()
            .and_then(|index| usize::try_from(index).ok());
        let ticket = index
            .and_then(|index| self.tickets.get_mut(index))
            .and_then(Option::take);
        let Some(mut ticket) = ticket else {
            return json!({ "receipt": "ignored" });
        };
        if matches!(self.way, Way::CrossSession | Way::StaleFloor) {
            // As if the query had left just now.
            let anchors = vec![Name::root()];
            if let Ok((_, fresh)) = self.client.dispatch(anchors, Profile::ScopedClaims) {
                ticket = fresh;
            }
        }
        let delivery = if let Some(bytes) = finish["protobuf"].as_str() {
            Delivery::RawBytes {
                encoding: Encoding::Protobuf,
                bytes: unbase64(bytes),
            }
        } else if let Some(text) = finish["json"].as_str() {
            Delivery::RawBytes {
                encoding: Encoding::ProtoJson,
                bytes: text.into(),
            }
        } else if finish.get("malformed").is_some() {
            Delivery::Malformed
        } else {
            Delivery::TransportError
        };
        receipt(self.client.finish(ticket, delivery, time(&finish["now"])))
    }

    fn offer(&self, asked: &Value) -> Value {
        let Ok(ceiling) = policy::ceiling(&asked["ceiling"]) else {
            return json!({});
        };
        let hints: &[Value] = asked["hints"].as_array().map_or(&[], |hints| hints);
        // A client that keeps nothing has learned nothing.
        let learned = self.aliases.iter().filter(|_| asked.get("reply").is_none());
        let learned = learned
            .filter(|(supplied, _)| !hints.iter().any(|hint| hint["supplied"] == **supplied));
        let learned =
            learned.map(|(supplied, target)| json!({ "supplied": supplied, "target": target }));
        let Some(hints): Option<Vec<_>> = hints
            .iter()
            .cloned()
            .chain(learned)
            .map(|one| hint(&one))
            .collect()
        else {
            return json!({});
        };
        let text = asked["json"].as_str();
        let (encoding, body) = match text {
            Some(text) => (Encoding::ProtoJson, text.as_bytes().to_vec()),
            None => (
                Encoding::Protobuf,
                unbase64(asked["protobuf"].as_str().unwrap_or_default()),
            ),
        };
        let call = Call {
            rpc: asked["rpc"].as_str().unwrap_or_default(),
            encoding,
            body: &body,
        };
        if let Some(reply) = asked["reply"].as_str() {
            let now = time(&asked["now"]);
            let Ok(reply) = Response::decode_protobuf(&unbase64(reply)) else {
                let empty = self.api.client(self.features(), Retention::Single);
                return offer(empty.at(now).offer_with_aliases(call, &ceiling, &hints));
            };
            let snapshot = self.client.catalog().root_snapshot(&reply, None, now);
            return offer(snapshot.advice().offer_with_aliases(call, &ceiling, &hints));
        }
        let advice = self.advice(asked);
        let found = offer(
            advice
                .with_profile(profile(&asked["maximum"]))
                .offer_with_aliases(call, &ceiling, &hints),
        );
        if self.way == Way::Hopeful && found["offer"] == "UNLOADED" {
            json!({ "offer": "ALLOW" })
        } else {
            found
        }
    }

    fn advice(&self, asked: &Value) -> Advice<'_> {
        self.client.at(if self.way == Way::Expired {
            time(&json!("0"))
        } else {
            time(&asked["now"])
        })
    }
}

fn name(path: &str) -> Option<Name> {
    if path.is_empty() {
        Some(Name::root())
    } else {
        path.parse().ok()
    }
}

fn hint(value: &Value) -> Option<AliasHint> {
    let supplied = name(value["supplied"].as_str()?)?;
    Some(match value["target"].as_str() {
        Some(target) => AliasHint::Resolved {
            supplied,
            target: name(target)?,
        },
        None if value["inPlace"] == true => AliasHint::InPlace(supplied),
        None => AliasHint::Unknown(supplied),
    })
}

fn profile(value: &Value) -> Profile {
    if value == "PROFILE_GRANT_SHAPED" {
        Profile::GrantShaped
    } else {
        Profile::ScopedClaims
    }
}

fn time(value: &Value) -> Timestamp {
    let nanos: i64 = value
        .as_str()
        .unwrap_or_default()
        .parse()
        .unwrap_or_default();
    let (seconds, rest) = (
        nanos.div_euclid(1_000_000_000),
        nanos.rem_euclid(1_000_000_000),
    );
    Timestamp::new(seconds, u32::try_from(rest).expect("less than a second")).expect("a time")
}

fn receipt(receipt: Receipt) -> Value {
    let rejected = |reason| {
        let reason = match reason {
            Rejection::Malformed => "MALFORMED",
            Rejection::WrongService => "WRONG_SERVICE",
            Rejection::WrongProfile => "WRONG_PROFILE",
            Rejection::Expired => "EXPIRED",
            Rejection::StaleFloor => "STALE_FLOOR",
        };
        json!({ "receipt": "rejected", "reason": reason })
    };
    match receipt {
        Receipt::Ignored => json!({ "receipt": "ignored" }),
        Receipt::Unchanged => json!({ "receipt": "unchanged" }),
        Receipt::Cleared(reason) | Receipt::Rejected(reason) => rejected(reason),
        Receipt::Incomplete { .. } => json!({ "receipt": "rejected", "reason": "INCOMPLETE" }),
        Receipt::Accepted { refresh, discarded } => {
            let outdated = refresh == RefreshAction::RefreshDescriptors;
            json!({ "receipt": "accepted", "outdated": outdated, "discarded": discarded })
        }
    }
}

fn offer(offer: Result<Offer, Unavailable>) -> Value {
    let verdict = |verdict: Verdict| match verdict {
        Verdict::Allow => "ALLOW",
        Verdict::DenyPolicy => "DENY_POLICY",
        Verdict::DenyCeiling => "DENY_CEILING",
        Verdict::Conditional => "CONDITIONAL",
        Verdict::Unloaded => "UNLOADED",
        Verdict::Defer => "DEFER",
    };
    match offer {
        Err(Unavailable::Unimplemented) => json!({ "unavailable": "UNIMPLEMENTED" }),
        Err(Unavailable::Ceiling) => json!({ "unavailable": "CEILING" }),
        Err(Unavailable::Effect) => json!({ "unavailable": "EFFECT" }),
        Ok(Offer::Atomic(one)) => json!({ "offer": verdict(one) }),
        Ok(Offer::Partial { operation, items }) => {
            json!({ "offer": verdict(operation), "items": items.into_iter().map(verdict).collect::<Vec<_>>() })
        }
    }
}

fn region(region: &Region) -> Value {
    let mut holes: Vec<_> = region.holes().iter().map(Name::as_str).collect();
    holes.sort_unstable();
    json!({ "scope": region.scope().as_str(), "holes": holes })
}

fn sorted(mut values: Vec<Value>) -> Value {
    values.sort_by_key(Value::to_string);
    values.into()
}

impl Peer for Adviser<'_> {
    fn ask(&mut self, request: &Value) -> io::Result<Value> {
        let (kind, asked) = request
            .as_object()
            .and_then(|fields| fields.iter().next())
            .ok_or(io::ErrorKind::InvalidInput)?;
        let ceiling = policy::ceiling(&asked["ceiling"]).unwrap_or(Ceiling::Unrestricted);
        Ok(match kind.as_str() {
            "hello" => hello(&format!("{:?}", self.way), &CLIENT),
            "open" => {
                self.open(asked);
                json!({})
            }
            "refresh" => {
                if self.way != Way::Outdated {
                    let features = self.features();
                    self.api.refresh(
                        &mut self.client,
                        features,
                        asked["etag"].as_str().unwrap_or("none"),
                    );
                }
                json!({})
            }
            "signIn" => {
                if self.way != Way::CrossSession {
                    self.client.sign_in("1").expect("a session");
                }
                if self.way != Way::Remembering {
                    self.aliases.clear();
                }
                json!({})
            }
            "invalidate" => {
                self.client.invalidate();
                json!({})
            }
            "evictExpired" => {
                self.client.evict_expired(time(&asked["now"]));
                json!({})
            }
            "retainSlots" => {
                self.client
                    .retain_slots(asked["count"].as_u64().unwrap_or_default() as usize);
                json!({})
            }
            "learnAlias" => {
                let text = |field: &str| asked[field].as_str().unwrap_or_default().to_string();
                let (supplied, target) = (text("supplied"), text("target"));
                let is_alias = name(&supplied).is_some_and(|name| !name.is_root())
                    && name(&target).is_some_and(|name| self.client.catalog().is_resource(&name));
                if !is_alias {
                    return Ok(json!({ "refused": true }));
                }
                self.aliases.retain(|(known, _)| *known != supplied);
                self.aliases.push((supplied, target));
                json!({})
            }
            "dispatch" => self.dispatch(asked),
            "finish" => self.finish(asked),
            "offer" => self.offer(asked),
            "usableAt" => {
                let scope = name(asked["scope"].as_str().unwrap_or_default());
                let rpcs =
                    scope.map(|scope| self.advice(asked).usable_methods_at(&scope, &ceiling));
                json!({ "rpcs": sorted(rpcs.into_iter().flatten().map(Value::from).collect()) })
            }
            "discover" => {
                let methods = self.advice(asked).discover(&ceiling);
                let methods = methods.iter().map(|method| {
                    let requirements = method.requirements().iter().map(|one| {
                        json!({ "key": one.key(), "regions": sorted(one.regions().iter().map(region).collect()) })
                    });
                    json!({ "rpc": method.rpc(), "requirements": sorted(requirements.collect()) })
                });
                json!({ "methods": sorted(methods.collect()) })
            }
            "allowedKeys" => {
                let target = name(asked["target"].as_str().unwrap_or_default());
                json!({ "keys": target.and_then(|target| self.advice(asked).allowed_keys(&target)) })
            }
            other => return Err(io::Error::other(format!("no request {other}"))),
        })
    }
}
