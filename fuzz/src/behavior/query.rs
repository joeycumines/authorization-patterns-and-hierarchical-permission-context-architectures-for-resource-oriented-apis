//! What a peer tells callers about their permissions, next to what the crate
//! would tell them.

use super::case::{Api, base64, caller, rights, unbase64};
use super::claims;
use super::http;
use super::policy;
use authz::Name;
use authz::context::{ContextError, Kind, Profile, Query, Response, Snapshot};
use authz::descriptor::Catalog;
use authz::freshness::{Source, Timestamp};
use authz::server::Server;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::time::{SystemTime, UNIX_EPOCH};

pub const RPC: &str = "authz.v1.PermissionContextService/QueryPermissionContexts";
const PATH: &str = "/v1:queryPermissionContexts";

pub enum Answer {
    /// The number of the gRPC code.
    Refused(i64),
    Given(Box<Response>),
}

fn show(response: &Response) -> String {
    String::from_utf8(response.encode_protojson()).expect("JSON")
}

impl fmt::Display for Answer {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(code) => write!(out, "refused with {code}"),
            Self::Given(response) => out.write_str(&show(response)),
        }
    }
}

/// The request that a peer gets, by the port that the query names.
pub fn ask(query: &Value, memory: &Memory) -> Value {
    let anchors: Vec<_> = query["anchors"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect();
    let anchor = |name: &&str| {
        if name.is_empty() {
            json!({ "serviceRoot": {} })
        } else {
            json!({ "resource": name })
        }
    };
    // Only the server's own words for a revision mean something to it.
    let floor = query["floor"]
        .as_u64()
        .map_or(query["floor"].as_str(), |number| {
            memory.tokens.get(&number).map(String::as_str)
        });
    if query["http"] == true {
        let body = json!({
            "service": "library.example",
            "anchors": anchors.iter().map(anchor).collect::<Vec<_>>(),
            "maxProfile": query["maximum"],
            "minSnapshotToken": floor.unwrap_or_default(),
        });
        return json!({ "caller": query["caller"], "verb": "POST", "path": PATH, "body": body.to_string() });
    }
    let mut message = Vec::new();
    let mut field = |number: u8, bytes: &[u8]| {
        let length = bytes.len();
        assert!(length < 1 << 14, "a short text");
        message.push(number << 3 | 2);
        if length >= 0x80 {
            message.push(length as u8 | 0x80);
            message.push((length >> 7) as u8);
        } else {
            message.push(length as u8);
        }
        message.extend(bytes);
    };
    field(1, b"library.example");
    for name in anchors {
        let mut anchor = if name.is_empty() {
            vec![0x0a, 0]
        } else {
            vec![0x12, name.len() as u8]
        };
        anchor.extend(name.as_bytes());
        field(2, &anchor);
    }
    if let Some(floor) = floor {
        field(4, floor.as_bytes());
    }
    message.extend([
        0x18,
        if maximum(query) == Profile::ScopedClaims {
            2
        } else {
            1
        },
    ]);
    json!({ "caller": query["caller"], "rpc": RPC, "message": base64(&message) })
}

fn maximum(query: &Value) -> Profile {
    match query["maximum"].as_str() {
        Some("PROFILE_SCOPED_CLAIMS") => Profile::ScopedClaims,
        _ => Profile::GrantShaped,
    }
}

fn code(error: ContextError) -> i64 {
    match error {
        ContextError::Fault => 13,
        ContextError::Unavailable => 14,
        ContextError::Disabled => 12,
        _ => 3,
    }
}

/// All that the crate says, in both profiles.
fn full(
    server: &Server,
    caller: &Value,
    anchors: Vec<Name>,
    maximum: Profile,
) -> Result<Response, i64> {
    let service = "library.example".into();
    let query = Query {
        service,
        anchors,
        maximum,
        floor: None,
    };
    let later = Timestamp::new(4_000_000_000, 0).expect("a time");
    let source = Source::current("t1").expect("a token");
    let snapshot = Snapshot {
        source,
        proof_expiry: later,
        session_expiry: later,
    };
    let caller = self::caller(caller).map_err(|_| 13)?;
    match server.query_permission_contexts(&caller, &query, &snapshot) {
        Ok(output) => Ok(output.response().clone()),
        Err(error) => Err(code(error.kind)),
    }
}

/// What a server may answer.
pub enum Wanted {
    /// With any of these codes.
    Refused(Vec<i64>),
    Given {
        scoped: Box<Response>,
        plain: Box<Response>,
    },
}

impl fmt::Display for Wanted {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(codes) => write!(out, "refused with one of {codes:?}"),
            Self::Given { scoped, .. } => out.write_str(&show(scoped)),
        }
    }
}

impl Wanted {
    pub fn new(server: &Server, query: &Value) -> Self {
        let anchors = query["anchors"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str);
        let names: Result<Vec<_>, _> = anchors
            .map(|path| {
                if path.is_empty() {
                    Ok(Name::root())
                } else {
                    path.parse()
                }
            })
            .collect();
        let names = names.unwrap_or_default();
        let anyone = json!({ "subject": "anyone" });
        let is_valid = full(server, &anyone, names.clone(), Profile::GrantShaped).is_ok();
        let mut codes = Vec::new();
        // A caller that the policy cannot serve fails whatever it asks.
        let alone = full(
            server,
            &query["caller"],
            vec![Name::root()],
            Profile::ScopedClaims,
        );
        if caller(&query["caller"]).is_err() || matches!(alone, Err(13)) {
            codes.push(13);
        }
        if !is_valid {
            codes.push(3);
        }
        if !codes.is_empty() {
            return Self::Refused(codes);
        }
        let both = [Profile::ScopedClaims, Profile::GrantShaped]
            .map(|profile| full(server, &query["caller"], names.clone(), profile).map(Box::new));
        match both {
            [Ok(scoped), Ok(plain)] => Self::Given { scoped, plain },
            [Err(code), _] | [_, Err(code)] => Self::Refused(vec![code]),
        }
    }

    pub fn kind(&self) -> String {
        match self {
            Self::Refused(codes) => format!("refused with {codes:?}"),
            Self::Given { .. } => "answered".into(),
        }
    }

    /// Whether the caller has seen a later revision than the one in force.
    pub fn is_unavailable(&self, query: &Value, memory: &Memory) -> bool {
        let floor = query["floor"].as_u64();
        floor.is_some_and(|floor| floor > memory.revision && memory.tokens.contains_key(&floor))
    }
}

/// Reads the answer to a query on either port, or says why nobody can.
pub fn read(answer: &Value) -> Result<Answer, String> {
    if let Some(status) = answer["status"].as_str() {
        // The first field of the message is its code.
        let code = unbase64(status)
            .get(1)
            .copied()
            .ok_or("a google.rpc.Status")?;
        return Ok(Answer::Refused(code.into()));
    }
    let read = if let Some(body) = answer["body"].as_str() {
        if answer["code"] != 200 {
            let error: Value =
                serde_json::from_str(body).map_err(|error| format!("JSON: {error}"))?;
            let named = error["error"]["status"].as_str().and_then(http::code);
            return Ok(Answer::Refused(named.ok_or("a status")?.0));
        }
        Response::decode_protojson(body.as_bytes())
    } else {
        Response::decode_protobuf(&unbase64(answer["message"].as_str().unwrap_or_default()))
    };
    let response = read.map_err(|error| error.to_string())?;
    match response.discarded {
        0 => Ok(Answer::Given(Box::new(response))),
        malformed => Err(format!("{malformed} contexts without a mistake")),
    }
}

/// What a peer has said of itself so far. It has to stay with it.
#[derive(Default)]
pub struct Memory {
    /// The number of the policy that is in force.
    pub revision: u64,
    /// The token of each revision.
    pub tokens: BTreeMap<u64, String>,
    etag: Option<String>,
    /// Whom each `subject_context_id` stands for, at every revision.
    subjects: BTreeMap<String, String>,
    /// What the caller could do that got this `subject_context_id` with this
    /// token.
    rights: BTreeMap<(String, String), Value>,
}

fn seconds() -> i64 {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("after 1970");
    i64::try_from(now.as_secs()).expect("this century")
}

impl Memory {
    /// Whether an answer is permitted, and whether it says that it leaves out
    /// claims.
    pub fn judge(
        &self,
        catalog: &Catalog,
        policy: &Value,
        query: &Value,
        wanted: &Wanted,
        got: &Answer,
    ) -> Result<bool, String> {
        let behind = wanted.is_unavailable(query, self);
        let odd_floor = query["floor"].is_string();
        let (scoped, plain, got) = match (wanted, got) {
            // A server that reads one current source need not read the floor.
            (Wanted::Given { .. }, Answer::Refused(3)) if odd_floor => return Ok(false),
            (Wanted::Given { .. }, Answer::Refused(14)) if behind => return Ok(false),
            (Wanted::Refused(codes), Answer::Refused(code)) if codes.contains(code) => {
                return Ok(false);
            }
            (Wanted::Refused(_), Answer::Refused(3)) if odd_floor => return Ok(false),
            (Wanted::Refused(_), Answer::Refused(14)) if behind => return Ok(false),
            (Wanted::Given { scoped, plain }, Answer::Given(got)) if !behind => {
                (scoped, plain, got)
            }
            _ if behind => return Err("the caller has seen a later revision than this one".into()),
            _ => return Err("one is an answer and the other is not".into()),
        };
        let lower = if got.profile == Profile::ScopedClaims {
            scoped
        } else {
            plain
        };
        let rules = policy::disclosable(policy, &query["caller"]);
        let rules: Vec<_> = rules
            .iter()
            .filter_map(|scope| scope.parse().ok())
            .collect();
        claims::compare(catalog, scoped, lower, got, &rules)
    }

    /// What the messages show without the policy: each answer goes with its
    /// request and with the answers before.
    pub fn check(&mut self, query: &Value, got: &Answer) -> Result<(), String> {
        let Answer::Given(got) = got else {
            return Ok(());
        };
        let stamp = &got.stamp;
        if stamp.service != "library.example" {
            return Err(format!("it is about {:?}", stamp.service));
        }
        let etag = self
            .etag
            .get_or_insert_with(|| stamp.descriptor_etag.clone());
        if etag.is_empty() || *etag != stamp.descriptor_etag {
            return Err("the tag of the descriptors is not the one from before".into());
        }
        let caller = &query["caller"];
        let subject = caller["subject"].as_str().unwrap_or_default();
        let known = self
            .subjects
            .entry(stamp.subject.clone())
            .or_insert_with(|| subject.into());
        if stamp.subject.is_empty() || known != subject {
            return Err(format!("{:?} is the context of {known:?}", stamp.subject));
        }
        // A client merges answers that agree in both, so they have to be about
        // the same grants (§3.8).
        let rights = rights(caller);
        let known = self
            .rights
            .entry((stamp.subject.clone(), stamp.token.clone()))
            .or_insert_with(|| rights.clone());
        if *known != rights {
            return Err(format!(
                "{:?} with {:?} was the context of {known}",
                stamp.subject, stamp.token
            ));
        }
        let (now, lifetime) = (seconds(), caller["lifetime"].as_i64().unwrap_or_default());
        if stamp.expires.seconds() < now || stamp.expires.seconds() > now + lifetime {
            return Err(format!(
                "it holds for {} seconds, and the credential for {lifetime}",
                stamp.expires.seconds() - now
            ));
        }
        // One token is one state of the policy, for every caller (§3.6, §3.8).
        if self
            .tokens
            .iter()
            .any(|(number, token)| *token == stamp.token && *number != self.revision)
        {
            return Err(format!(
                "the token {:?} was that of another revision",
                stamp.token
            ));
        }
        let token = self
            .tokens
            .entry(self.revision)
            .or_insert_with(|| stamp.token.clone());
        if *token != stamp.token {
            return Err(format!("the token of the same revision was {token:?}"));
        }
        if got.profile == Profile::ScopedClaims && maximum(query) == Profile::GrantShaped {
            return Err("the caller has not asked for this profile".into());
        }
        Ok(())
    }
}

/// Whether the crate says the same of a key wherever it applies in a place.
pub fn is_everywhere(
    api: &Api,
    server: &Server,
    caller: &Value,
    place: &str,
    key: &str,
    kind: Kind,
) -> bool {
    let place: Name = if place.is_empty() {
        Name::root()
    } else {
        place.parse().expect("a name")
    };
    let Ok(response) = full(server, caller, vec![place.clone()], Profile::ScopedClaims) else {
        return false;
    };
    let said: BTreeSet<_> = claims::kinds(&api.catalog, &response, &place, key)
        .into_iter()
        .map(|kind| format!("{kind:?}"))
        .collect();
    said == BTreeSet::from([format!("{:?}", Some(kind))])
}
