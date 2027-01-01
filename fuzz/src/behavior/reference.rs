//! The crate as a peer. It can also do one thing in another way: something the
//! specification permits, which has to pass, or a mistake, which has to be
//! found. So a comparison that finds nothing has shown that it can.

use super::case::{Api, base64, caller, unbase64};
use super::exam::contents;
use super::library::{Answer, Host, Library, SERVICE, denial, status};
use super::peer::{MESSAGE_BYTES, Peer, SERVER, hello};
use super::query::{RPC, is_everywhere};
use authz::context::{Context, ContextError, KeySet, Kind, Profile, Query, Response, Snapshot};
use authz::freshness::{ReplicaState, Revision, Source, Timestamp};
use authz::request::Call;
use authz::server::Server;
use serde_json::{Value, json};
use std::io;
use std::time::{SystemTime, UNIX_EPOCH};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Way {
    /// What the crate says, and nothing else.
    Plain,
    /// A lower profile than asked for, claims in other pieces, a budget for
    /// exceptions, and a refusal where nothing can be found.
    Alternative,
    /// The request comes back as the response.
    Echo,
    /// Everything is said to be out of scope.
    Unsupported,
    /// Nothing is ever available.
    Unavailable,
    /// Changes are confirmed and not made.
    WrongState,
    /// Who may not read a book is told that there is none.
    HiddenRead,
    /// A refused call has its effect.
    UnsafeEffect,
    /// The index of the rules below an anchor is empty.
    ErasedIndex,
    /// A claim without its holes.
    DroppedHole,
    /// A claim that allows what is not allowed everywhere in it.
    FalseAllow,
    /// Exceptions in the profile that has none.
    MalformedDirect,
    /// The first policy answers queries forever.
    Stale,
    /// A server that lags does not tell.
    IgnoredFloor,
    /// The token is made from the policy, with its private rules.
    LeakingToken,
    /// The answer says that something is left out if that is private.
    LeakingOmission,
    /// Only the policy counts, and not what a caller brings.
    IgnoredGrants,
    /// A caller whose grants replace those of the policy has both.
    KeptAssignments,
    /// A grant that cannot be read is left out, and the others stay.
    DroppedGrant,
    /// The context of a subject is the same whatever the subject can do.
    SharedContext,
}

impl Way {
    pub const PERMITTED: [Self; 2] = [Self::Plain, Self::Alternative];
    pub const MISTAKES: [Self; 18] = [
        Self::Echo,
        Self::Unsupported,
        Self::Unavailable,
        Self::WrongState,
        Self::HiddenRead,
        Self::UnsafeEffect,
        Self::ErasedIndex,
        Self::DroppedHole,
        Self::FalseAllow,
        Self::MalformedDirect,
        Self::Stale,
        Self::IgnoredFloor,
        Self::LeakingToken,
        Self::LeakingOmission,
        Self::IgnoredGrants,
        Self::KeptAssignments,
        Self::DroppedGrant,
        Self::SharedContext,
    ];
}

pub struct Reference<'a> {
    api: &'a Api,
    way: Way,
    server: Server,
    /// What queries are answered from.
    projector: Server,
    policy: Value,
    revision: u64,
    library: Library,
}

impl<'a> Reference<'a> {
    pub fn new(api: &'a Api, way: Way) -> Self {
        let empty = || api.deploy(&json!({})).expect("a policy without grants");
        Self {
            api,
            way,
            server: empty(),
            projector: empty(),
            policy: json!({}),
            revision: 0,
            library: Library::default(),
        }
    }

    fn deploy(&mut self, deploy: &Value) -> Value {
        let policy = &deploy["policy"];
        let server = match self.api.deploy(policy) {
            Ok(server) => server,
            Err(error) => return json!({ "error": format!("{error:?}") }),
        };
        if deploy.get("shelves").is_some() {
            self.library = contents(&json!({ "contents": deploy }));
            self.revision = 0;
        }
        let is_first = self.revision == 0;
        let mut seen = policy.clone();
        if self.way == Way::ErasedIndex
            && let Some(grants) = seen["grants"].as_array_mut()
        {
            grants.retain(|grant| grant["forbid"] != true || grant["scope"] == "");
        }
        let (maximum, budget) = match self.way {
            Way::Alternative
                if deploy["revision"]
                    .as_u64()
                    .is_some_and(|number| number % 3 == 0) =>
            {
                (Profile::GrantShaped, None)
            }
            Way::Alternative => (Profile::ScopedClaims, Some(1)),
            _ => (Profile::ScopedClaims, None),
        };
        if self.way != Way::Stale || is_first {
            let projector = self.api.deploy_with(&seen, maximum, budget);
            self.projector = projector
                .or_else(|_| self.api.deploy(policy))
                .expect("this policy is valid");
        }
        self.server = server;
        self.policy = policy.clone();
        self.revision = deploy["revision"].as_u64().unwrap_or_default();
        json!({})
    }

    /// Who calls, as this peer sees it.
    fn sees(&self, caller: &Value) -> Value {
        let mut seen = caller.clone();
        let Some(fields) = seen.as_object_mut() else {
            return seen;
        };
        match self.way {
            Way::IgnoredGrants => {
                fields.remove("grants");
            }
            Way::KeptAssignments => {
                fields.insert("supplement".into(), json!(true));
            }
            Way::DroppedGrant => {
                if let Some(grants) = fields.get_mut("grants").and_then(Value::as_array_mut) {
                    grants.retain(|grant| {
                        let alone = json!({ "subject": "anyone", "grants": [grant] });
                        super::case::caller(&alone)
                            .is_ok_and(|one| self.server.pin(&one, "r1").is_ok())
                    });
                }
            }
            _ => {}
        }
        seen
    }

    fn call(&mut self, call: &Value) -> Value {
        let who = self.sees(&call["caller"]);
        let rpc = call["rpc"].as_str().unwrap_or_default();
        let message = unbase64(call["message"].as_str().unwrap_or_default());
        if message.len() > MESSAGE_BYTES {
            return json!({ "outOfScope": "a message of this size" });
        }
        let fails = |code: i64| {
            let failure =
                json!({ "code": code, "message": "", "reason": "", "domain": "", "metadata": {} });
            json!({ "status": base64(&self.api.schema.encode("google.rpc.Status", &status(&failure))) })
        };
        match self.way {
            Way::Echo => return json!({ "message": base64(&message) }),
            Way::Unavailable => return fails(14),
            _ => {}
        }
        if rpc == RPC {
            return match self.query(&who, &message) {
                Ok(message) => json!({ "message": base64(&message) }),
                Err(code) => fails(code),
            };
        }
        let Ok(made) = caller(&who) else {
            return fails(13);
        };
        let method = &self.api.schema.rpcs[rpc];
        let tree = self
            .api
            .schema
            .decode(&method.input, &message)
            .unwrap_or(json!({}));
        let parent = tree["parent"].as_str().unwrap_or_default();
        if self.way == Way::Alternative
            && rpc.ends_with("/SearchBooks")
            && let Some(prefix) = parent
                .strip_suffix("/shelves/-")
                .filter(|prefix| !prefix.contains('-'))
            && is_everywhere(
                self.api,
                &self.server,
                &who,
                prefix,
                "books.search",
                Kind::Deny,
            )
        {
            let refused = denial(self.server.domain(), "books.search", parent);
            return json!({ "status": base64(&self.api.schema.encode("google.rpc.Status", &status(&refused))) });
        }
        let subject = who["subject"].as_str().unwrap_or_default();
        let before = self.library.clone();
        let mut host = Host {
            server: &self.server,
            schema: &self.api.schema,
            library: &mut self.library,
        };
        let mut answer = host.call(subject, &made, Call::protobuf(rpc, &message), &tree);
        match (self.way, &answer) {
            (Way::WrongState, _) => self.library = before,
            (Way::HiddenRead, Answer::Refused(refused))
                if rpc.ends_with("/GetBook") && refused["code"] == 7 =>
            {
                let name = tree["name"].as_str().unwrap_or_default();
                if !self.library.books.contains_key(name) {
                    answer = Answer::Refused(json!({
                        "code": 5, "message": "Resource not found.", "reason": "NOT_FOUND",
                        "domain": self.server.domain(), "metadata": {},
                    }));
                }
            }
            (Way::UnsafeEffect, Answer::Refused(_)) if rpc == format!("{SERVICE}DeleteBook") => {
                self.library
                    .books
                    .remove(tree["name"].as_str().unwrap_or_default());
            }
            _ => {}
        }
        match answer {
            Answer::Refused(refused) => {
                json!({ "status": base64(&self.api.schema.encode("google.rpc.Status", &status(&refused))) })
            }
            Answer::Done(mut response) => {
                as_sent(&mut response);
                json!({ "message": base64(&self.api.schema.encode(&method.output, &response)) })
            }
        }
    }

    fn query(&self, who: &Value, message: &[u8]) -> Result<Vec<u8>, i64> {
        let mut query = Query::decode_protobuf(message).map_err(code)?;
        let made = caller(who).map_err(|_| 13)?;
        if self.way == Way::IgnoredFloor {
            query.floor = None;
        }
        let revision = Revision::new("library", 1, self.revision).expect("a small number");
        let source = Source::replica(revision, 1, ReplicaState::Active).expect("the only epoch");
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("after 1970")
            .as_secs();
        let ends = now + who["lifetime"].as_u64().unwrap_or_default();
        let expiry = Timestamp::new(i64::try_from(ends).expect("this century"), 0).expect("a time");
        let snapshot = Snapshot {
            source,
            proof_expiry: expiry,
            session_expiry: expiry,
        };
        let output = self
            .projector
            .query_permission_contexts(&made, &query, &snapshot);
        let mut response = output.map_err(|error| code(error.kind))?.response().clone();
        let has_private = self.policy["grants"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|grant| grant["private"] == true);
        match self.way {
            Way::Alternative => divide(&mut response),
            Way::DroppedHole => each(&mut response, |context| {
                context
                    .claims
                    .iter_mut()
                    .for_each(|claim| claim.holes.clear())
            }),
            Way::FalseAllow => each(&mut response, |context| {
                context
                    .claims
                    .iter_mut()
                    .for_each(|claim| claim.kind = Kind::Allow)
            }),
            Way::MalformedDirect => response.profile = Profile::GrantShaped,
            Way::LeakingToken => {
                response.stamp.token = format!("v1:{}:1:0", self.policy.to_string().len())
            }
            Way::LeakingOmission => each(&mut response, |context| {
                context.descendants_omitted = has_private
            }),
            Way::SharedContext => {
                response.stamp.subject = who["subject"].as_str().unwrap_or_default().into();
            }
            _ => {}
        }
        Ok(response.encode_protobuf())
    }
}

fn each(response: &mut Response, change: impl FnMut(&mut Context)) {
    response.contexts.iter_mut().for_each(change);
}

/// Gives every key claims of its own, in another order.
fn divide(response: &mut Response) {
    let mut sets: Vec<KeySet> = Vec::new();
    for context in &mut response.contexts {
        let mut claims = Vec::new();
        for claim in &context.claims {
            let set = response
                .key_sets
                .iter()
                .find(|set| set.id == claim.key_set)
                .expect("its own set");
            for key in &set.keys {
                let known = sets
                    .iter()
                    .find(|one| one.keys[0] == *key)
                    .map(|one| one.id);
                let id = known.unwrap_or_else(|| {
                    sets.push(KeySet {
                        id: sets.len() as i32 + 7,
                        keys: vec![key.clone()],
                    });
                    sets.len() as i32 + 6
                });
                let mut one = claim.clone();
                one.key_set = id;
                claims.insert(0, one);
            }
        }
        context.claims = claims;
    }
    response.key_sets = sets;
}

fn code(error: ContextError) -> i64 {
    match error {
        ContextError::Fault => 13,
        ContextError::Unavailable => 14,
        _ => 3,
    }
}

/// Turns the failures in an operation into the form in which they are sent.
fn as_sent(response: &mut Value) {
    if let Some(error) = response.get_mut("error") {
        *error = status(error);
    }
    let failed = response["metadata"]
        .get_mut("failedRequests")
        .and_then(Value::as_object_mut);
    for one in failed.into_iter().flat_map(|failed| failed.values_mut()) {
        *one = status(one);
    }
}

impl Peer for Reference<'_> {
    fn ask(&mut self, request: &Value) -> io::Result<Value> {
        if request.get("hello").is_some() {
            return Ok(hello(&format!("{:?}", self.way), &SERVER));
        }
        if let Some(deploy) = request.get("deploy") {
            return Ok(self.deploy(deploy));
        }
        if self.way == Way::Unsupported {
            return Ok(json!({ "outOfScope": "not today" }));
        }
        Ok(self.call(&request["call"]))
    }
}
