//! What a user, the clock and a server do to a client, one after the other. The
//! crate's client and a peer go through the same, and have to say the same.

use super::advice::{self, Adviser};
use super::case::{
    Api, METHODS, base64, caller, disturb, random_caller, random_contents, random_request,
};
use super::library::SERVICE;
use super::outcome::{Boundary, Difference, Outcome, Tally};
use super::peer::Peer;
use super::policy;
use super::random::Random;
use authz::Name;
use authz::context::{Kind, Profile, Query, Response, Scope, Snapshot};
use authz::freshness::{Source, Timestamp};
use authz::server::Server;
use serde_json::{Value, json};
use std::io;

const START: i64 = 1_900_000_000;

/// Seconds and nanoseconds after the start of the session.
fn after(seconds: i64, nanos: u32) -> Timestamp {
    Timestamp::new(START + seconds, nanos).expect("a time")
}

fn text(time: Timestamp) -> Value {
    json!((i128::from(time.seconds()) * 1_000_000_000 + i128::from(time.nanos())).to_string())
}

/// A time close to one at which something ends.
fn random_time(random: &mut Random) -> Timestamp {
    let (seconds, nanos) = (
        [0, 5, 5, 20, 1000][random.below(5)],
        [0, 1, 999_999, 999_999_999][random.below(4)],
    );
    after(seconds, nanos)
}

/// A query that has no reply yet.
struct Sent {
    ticket: usize,
    anchors: Vec<Name>,
    maximum: Profile,
}

/// Replies come from servers of the crate, whose policies allow different
/// things. Then some of them are damaged.
struct Replies<'a> {
    servers: &'a [Server],
}

impl Replies<'_> {
    fn random(&self, random: &mut Random, sent: &Sent) -> Option<Response> {
        let server = &self.servers[random.below(self.servers.len())];
        let service = "library.example".into();
        let query = Query {
            service,
            anchors: sent.anchors.clone(),
            maximum: sent.maximum,
            floor: None,
        };
        // A few states of the policy that come and go.
        let source = Source::current(["t1", "t1", "t2", "t3"][random.below(4)]).expect("a token");
        let expiry = if random.percent(30) {
            random_time(random)
        } else {
            after(1000, 0)
        };
        let snapshot = Snapshot {
            source,
            proof_expiry: expiry,
            session_expiry: expiry,
        };
        let caller = caller(&random_caller(random)).ok()?;
        let output = server
            .query_permission_contexts(&caller, &query, &snapshot)
            .ok()?;
        let mut response = output.response().clone();
        response.stamp.subject = ["ada/1", "ada/1", "ada/1", "ada/2"][random.below(4)].into();
        response.stamp.descriptor_etag =
            ["\"1\"", "\"1\"", "\"1\"", "\"2\""][random.below(4)].into();
        if random.percent(25) {
            damage(random, &mut response);
        }
        Some(response)
    }
}

/// Changes something that a client has to notice, or may have to.
fn damage(random: &mut Random, response: &mut Response) {
    let context = random.below(response.contexts.len());
    let other = policy::SCOPES[1 + random.below(policy::SCOPES.len() - 1)]
        .parse::<Name>()
        .expect("a name");
    match random.below(18) {
        0 => response.stamp.service = ["", "shop.example"][random.below(2)].into(),
        1 => response.stamp.token.clear(),
        2 => response.stamp.subject.clear(),
        3 => response.stamp.descriptor_etag.clear(),
        4 => response.profile = Profile::ScopedClaims,
        5 => response.profile = Profile::GrantShaped,
        6 => response.contexts.clear(),
        7 if !response.contexts.is_empty() => {
            let twice = response.contexts[context].clone();
            response.contexts.push(twice);
        }
        8 if !response.key_sets.is_empty() => {
            let set = random.below(response.key_sets.len());
            let keys = &mut response.key_sets[set].keys;
            match random.below(3) {
                0 => keys.push("books.zap".into()),
                1 => keys.reverse(),
                _ => keys.truncate(1),
            }
        }
        9 if !response.key_sets.is_empty() => {
            let set = random.below(response.key_sets.len());
            response.key_sets[set].id = random.below(3) as i32;
        }
        _ if response.contexts.is_empty() => {}
        10 => response.contexts[context].descendants_omitted = true,
        11 => response.contexts[context].anchor = other,
        12 => response.contexts[context].requested_anchors.push(other),
        13 => drop(response.contexts.remove(context)),
        _ => {
            let claims = &mut response.contexts[context].claims;
            if claims.is_empty() {
                return;
            }
            let claim = random.below(claims.len());
            match random.below(5) {
                0 => {
                    claims[claim].kind =
                        [Kind::Allow, Kind::Deny, Kind::Conditional][random.below(3)]
                }
                1 => claims[claim].holes.push(Scope::Resource(other)),
                2 => claims[claim].scope = Scope::Resource(other),
                3 => claims[claim].scope = Scope::Collection(other),
                _ => {
                    let twice = claims[claim].clone();
                    claims.push(twice);
                }
            }
        }
    }
}

fn random_hints(random: &mut Random) -> Value {
    let from = [
        "branches/main",
        "branches/north",
        "branches/north/shelves/new",
        "branches/north/shelves/fiction/books/emma",
        "me",
        "branches/main/shelves/new",
    ];
    let to = [
        "branches/north",
        "branches/south",
        "branches/north/shelves/fiction",
        "branches/north/shelves/fiction/books/emma",
        "authors/1",
        "branches/north/shelves",
    ];
    let one = |random: &mut Random| {
        let supplied = from[random.below(from.len())];
        match random.below(4) {
            0 | 1 => json!({ "supplied": supplied, "target": to[random.below(to.len())] }),
            2 => json!({ "supplied": supplied, "inPlace": true }),
            _ => json!({ "supplied": supplied }),
        }
    };
    (0..random.below(3)).map(|_| one(random)).collect()
}

/// A server on which most callers may do something.
fn random_server(api: &Api, random: &mut Random, is_valid: &dyn Fn(&Value) -> bool) -> Server {
    let mut rules = policy::random(random, is_valid);
    for subject in policy::SUBJECTS {
        let scope = policy::SCOPES[random.below(4)];
        let grant = json!({ "subject": subject, "scope": scope, "roles": ["librarian"] });
        let more = policy::with(&rules, [("grants", grant)]);
        if random.percent(75) && is_valid(&more) {
            rules = more;
        }
    }
    api.deploy(&rules)
        .or_else(|_| api.deploy(&json!({})))
        .expect("a policy without grants")
}

/// A session of a client that has the descriptors or a manifest. A manifest
/// tells how to read only JSON.
pub fn random(api: &Api, random: &mut Random) -> Value {
    let is_valid = |rules: &Value| api.deploy(rules).is_ok();
    let servers: Vec<_> = (0..3)
        .map(|_| random_server(api, random, &is_valid))
        .collect();
    let replies = Replies { servers: &servers };
    let contents = random_contents(random);
    let books = contents["books"].as_array().into_iter().flatten();
    let books: Vec<_> = books
        .map(|book| book["name"].as_str().expect("a name").to_string())
        .collect();
    let is_single = random.percent(35);
    let from = if random.percent(50) {
        "descriptors"
    } else {
        "manifest"
    };
    let mut open = json!({ "from": from, "mode": if is_single { "single" } else { "multi" } });
    if from == "manifest" || random.percent(60) {
        open["etag"] = json!("\"1\"");
    }
    let mut steps = vec![json!({ "open": open })];
    let (mut sent, mut dispatched, mut now) = (Vec::<Sent>::new(), 0, after(0, 0));
    let rpcs: Vec<_> = api
        .schema
        .rpcs
        .keys()
        .filter(|rpc| !rpc.starts_with("authz.") && !rpc.starts_with("grpc."))
        .cloned()
        .collect();
    let ceiling = |random: &mut Random| {
        if random.percent(35) {
            policy::random_ceiling(random)
        } else {
            Value::Null
        }
    };
    while steps.len() < 24 {
        if random.percent(10) {
            let next = random_time(random);
            if !next.is_expired_at(now) {
                now = next;
            }
        }
        let step = match random.below(100) {
            0..20 => {
                let is_root = is_single && random.percent(97) || random.percent(20);
                let count = if is_root { 1 } else { random.below(4) };
                let anchors: Vec<_> = (0..count)
                    .map(|_| {
                        if is_root {
                            ""
                        } else {
                            policy::SCOPES[random.below(6)]
                        }
                    })
                    .collect();
                let maximum = if is_root && is_single || random.percent(30) {
                    Profile::GrantShaped
                } else {
                    Profile::ScopedClaims
                };
                let names: Vec<_> = anchors
                    .iter()
                    .map(|path| {
                        if path.is_empty() {
                            Name::root()
                        } else {
                            path.parse().expect("a name")
                        }
                    })
                    .collect();
                let is_repeated = names
                    .iter()
                    .enumerate()
                    .any(|(i, name)| names[..i].contains(name));
                if !names.is_empty() && !is_repeated && (!is_single || is_root) {
                    if is_single && random.percent(80) {
                        sent.clear();
                    }
                    sent.push(Sent {
                        ticket: dispatched,
                        anchors: names,
                        maximum,
                    });
                    dispatched += 1;
                }
                let maximum = if maximum == Profile::GrantShaped {
                    "PROFILE_GRANT_SHAPED"
                } else {
                    "PROFILE_SCOPED_CLAIMS"
                };
                json!({ "dispatch": { "anchors": anchors, "maximum": maximum } })
            }
            20..45 => {
                // Replies do not come in order, and hardly ever twice.
                let index = random.below(sent.len());
                let Some(query) = sent.get(index) else {
                    continue;
                };
                let mut finish = json!({ "ticket": query.ticket, "now": text(now) });
                let reply = replies.random(random, query);
                if !random.percent(5) {
                    sent.remove(index);
                }
                match reply {
                    _ if random.percent(6) => finish["failed"] = json!(true),
                    _ if random.percent(3) => finish["malformed"] = json!(true),
                    None => finish["failed"] = json!(true),
                    Some(reply) if random.percent(50) => {
                        finish["json"] =
                            json!(String::from_utf8(reply.encode_protojson()).expect("JSON"));
                    }
                    Some(reply) => {
                        let mut bytes = reply.encode_protobuf();
                        if random.percent(6) {
                            disturb(random, &mut bytes);
                        }
                        finish["protobuf"] = json!(base64(&bytes));
                    }
                }
                json!({ "finish": finish })
            }
            45..80 => {
                let rpc = if random.percent(75) {
                    &format!("{SERVICE}{}", METHODS[random.below(METHODS.len())])
                } else {
                    &rpcs[random.below(rpcs.len())]
                };
                let input = &api.schema.rpcs[rpc].input;
                let tree = random_request(api, random, rpc, &books);
                let maximum = if random.percent(20) {
                    "PROFILE_GRANT_SHAPED"
                } else {
                    "PROFILE_SCOPED_CLAIMS"
                };
                let mut offer = json!({ "rpc": rpc, "now": text(now), "ceiling": ceiling(random), "maximum": maximum });
                if random.percent(20) {
                    offer["hints"] = random_hints(random);
                }
                if from == "manifest" || random.percent(50) {
                    offer["json"] = json!(api.schema.json(input, &tree).to_string());
                } else {
                    let mut message = api.schema.binary(input, &tree);
                    if random.percent(8) {
                        disturb(random, &mut message);
                    }
                    offer["protobuf"] = json!(base64(&message));
                }
                if random.percent(10) {
                    let root = Sent {
                        ticket: 0,
                        anchors: vec![Name::root()],
                        maximum: Profile::GrantShaped,
                    };
                    if let Some(reply) = replies.random(random, &root) {
                        offer["reply"] = json!(base64(&reply.encode_protobuf()));
                    }
                }
                json!({ "offer": offer })
            }
            80..84 => json!({ "discover": { "now": text(now), "ceiling": ceiling(random) } }),
            84..88 => {
                json!({ "usableAt": { "now": text(now), "ceiling": ceiling(random), "scope": policy::SCOPES[random.below(policy::SCOPES.len())] } })
            }
            88..92 => {
                json!({ "allowedKeys": { "now": text(now), "target": policy::SCOPES[random.below(policy::SCOPES.len())] } })
            }
            92 => json!({ "signIn": {} }),
            93 => json!({ "invalidate": {} }),
            94 => json!({ "evictExpired": { "now": text(now) } }),
            95 => json!({ "retainSlots": { "count": random.below(3) } }),
            96 => {
                let etag = format!("\"{}\"", 1 + random.below(2));
                json!({ "refresh": { "from": from, "etag": etag } })
            }
            _ => {
                let hints = random_hints(random);
                match hints[0]
                    .as_object()
                    .filter(|hint| hint.contains_key("target"))
                {
                    Some(hint) => json!({ "learnAlias": hint }),
                    None => continue,
                }
            }
        };
        steps.push(step);
    }
    json!({ "session": steps })
}

/// The step as a client gets it, with the API written out.
fn written(api: &Api, step: &Value) -> Value {
    let mut step = step.clone();
    for kind in ["open", "refresh"] {
        let Some(fields) = step.get_mut(kind).and_then(Value::as_object_mut) else {
            continue;
        };
        if fields.remove("from") == Some(json!("manifest")) {
            let manifest = json!(
                api.manifest(
                    fields
                        .get("etag")
                        .and_then(Value::as_str)
                        .unwrap_or_default()
                )
            );
            fields.insert("manifest".into(), manifest);
        } else {
            fields.insert("descriptors".into(), json!(base64(&api.descriptors)));
        }
    }
    step
}

/// Whether every step still has what a client needs to take it. A smaller case
/// may lack it.
pub fn is_complete(case: &Value) -> bool {
    let has =
        |value: &Value, fields: &[&str]| fields.iter().all(|field| value.get(field).is_some());
    let all = |value: &Value, fields: &[&str]| {
        value
            .as_array()
            .into_iter()
            .flatten()
            .all(|one| has(one, fields))
    };
    let steps = case["session"].as_array().into_iter().flatten().enumerate();
    steps.into_iter().all(|(number, step)| {
        let Some((kind, step)) = step.as_object().and_then(|fields| fields.iter().next()) else {
            return false;
        };
        let needed: &[&str] = match kind.as_str() {
            "open" => &["from", "mode"],
            "refresh" => &["from", "etag"],
            "evictExpired" | "discover" => &["now"],
            "retainSlots" => &["count"],
            "learnAlias" => &["supplied", "target"],
            "dispatch" => &["anchors", "maximum"],
            "finish" => &["ticket", "now"],
            "offer" => &["rpc", "now", "maximum"],
            "usableAt" => &["now", "scope"],
            "allowedKeys" => &["now", "target"],
            _ => &[],
        };
        (number == 0) == (kind == "open")
            && has(step, needed)
            && (step["from"] != "manifest" || step.get("etag").is_some())
            && (kind != "offer" || step.get("json").is_some() || step.get("protobuf").is_some())
            && all(&step["hints"], &["supplied"])
            && all(&step["ceiling"], &["resourceType", "accessClass"])
    })
}

pub fn run(api: &Api, peer: &mut dyn Peer, case: &Value, tally: &mut Tally) -> io::Result<Outcome> {
    let mut adviser = Adviser::new(api, advice::Way::Plain);
    for (number, step) in case["session"].as_array().into_iter().flatten().enumerate() {
        let Some(kind) = step
            .as_object()
            .and_then(|fields| fields.keys().next())
            .cloned()
        else {
            continue;
        };
        let written = written(api, step);
        let (wanted, got) = (adviser.ask(&written)?, peer.ask(&written)?);
        let answer = ["receipt", "reason", "offer", "unavailable", "refused"]
            .iter()
            .filter_map(|field| wanted[field].as_str())
            .collect::<Vec<_>>();
        *tally
            .entry(format!("{kind} {}", answer.join(" ")))
            .or_default() += 1;
        // Protobuf libraries find different things wrong with bytes that are no
        // message. What counts is that nothing comes of them.
        let is_damaged =
            wanted["reason"] == "MALFORMED" && step["finish"].get("protobuf").is_some();
        if wanted != got && !(is_damaged && got["receipt"] == "rejected") {
            let kind = format!("{kind} {}", answer.join(" "));
            let found = Difference::new(Boundary::Consumer, &step.to_string(), wanted, got);
            return Ok(Outcome::Differs(Difference {
                step: number + 1,
                kind,
                ..found
            }));
        }
    }
    Ok(Outcome::Passed)
}
