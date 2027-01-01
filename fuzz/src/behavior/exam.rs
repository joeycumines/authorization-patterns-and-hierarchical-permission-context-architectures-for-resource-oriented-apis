//! Goes through a case with a peer and with the crate, and judges each answer
//! of the peer.

use super::case::{Api, base64, caller, unbase64};
use super::http;
use super::library::{Answer, Host, Library, SERVICE, denial, received};
use super::outcome::{Boundary, Difference, Outcome, Tally};
use super::peer::{MESSAGE_BYTES, Peer};
use super::query::{self, Memory};
use super::schema::Schema;
use authz::context::Kind;
use authz::request::Call;
use authz::server::Server;
use serde_json::{Map, Value, json};
use std::io;

/// One peer and the crate, in the same state.
pub struct Exam<'a> {
    api: &'a Api,
    peer: &'a mut dyn Peer,
    server: Server,
    policy: Value,
    library: Library,
    memory: Memory,
    pub tally: Tally,
}

/// The first answer of a case that is not permitted, or not enough.
type Judged = Result<(), Outcome>;

pub fn contents(case: &Value) -> Library {
    let mut library = Library::default();
    for shelf in case["contents"]["shelves"].as_array().into_iter().flatten() {
        library
            .shelves
            .insert(shelf.as_str().unwrap_or_default().into());
    }
    for book in case["contents"]["books"].as_array().into_iter().flatten() {
        let mut book = book.as_object().cloned().unwrap_or_default();
        let name = book.remove("name");
        library.books.insert(
            name.and_then(|name| name.as_str().map(String::from))
                .unwrap_or_default(),
            book,
        );
    }
    library
}

/// The deployment that gives a peer these contents. Its policy is known to be
/// valid, and allows nothing.
pub fn beginning(case: &Value) -> Value {
    let all = |field: &str| {
        case["contents"][field]
            .as_array()
            .cloned()
            .unwrap_or_default()
    };
    json!({ "deploy": { "policy": {}, "revision": 0, "shelves": all("shelves"), "books": all("books") } })
}

/// The steps by which somebody who may read everything looks at the contents.
fn audit(api: &Api) -> [Value; 3] {
    let policy = json!({ "grants": [
        { "subject": "auditor", "scope": "", "selectors": [{ "resourceType": "*", "accessClass": "READ" }] },
    ] });
    let rpc = format!("{SERVICE}ListBooks");
    let look = |branch: &str| {
        let tree = json!({ "parent": format!("branches/{branch}/shelves/-"), "page_size": 1000 });
        let message = base64(&api.schema.binary(&api.schema.rpcs[&rpc].input, &tree));
        json!({ "call": { "caller": { "subject": "auditor", "lifetime": 600 }, "rpc": rpc, "message": message } })
    };
    [
        json!({ "deploy": { "policy": policy, "revision": 1000 } }),
        look("north"),
        look("south"),
    ]
}

impl<'a> Exam<'a> {
    /// Gives the peer the contents of a case.
    pub fn begin(api: &'a Api, peer: &'a mut dyn Peer, case: &Value) -> io::Result<Self> {
        peer.ask(&beginning(case))?;
        let server = api.deploy(&json!({})).expect("a policy without grants");
        let (library, tally) = (contents(case), Tally::new());
        Ok(Self {
            api,
            peer,
            server,
            policy: json!({}),
            library,
            memory: Memory::default(),
            tally,
        })
    }

    pub fn run(&mut self, case: &Value) -> io::Result<Outcome> {
        let steps = case["steps"].as_array().into_iter().flatten().cloned();
        for (number, request) in steps.chain(audit(self.api)).enumerate() {
            if let Err(mut outcome) = self.step(&request)? {
                if let Outcome::Differs(found) | Outcome::InsufficientEvidence(found) = &mut outcome
                {
                    found.step = number + 1;
                }
                return Ok(outcome);
            }
        }
        Ok(Outcome::Passed)
    }

    fn count(&mut self, kind: String) {
        *self.tally.entry(kind).or_default() += 1;
    }

    pub fn step(&mut self, request: &Value) -> io::Result<Judged> {
        if let Some(deploy) = request.get("deploy") {
            self.deploy(deploy)
        } else if let Some(query) = request.get("query") {
            self.query(query)
        } else {
            self.call(&request["call"])
        }
    }

    fn deploy(&mut self, deploy: &Value) -> io::Result<Judged> {
        let deployed = self.api.deploy(&deploy["policy"]);
        let answer = self.peer.ask(&json!({ "deploy": deploy }))?;
        self.count(format!(
            "policy {}",
            if deployed.is_ok() {
                "accepted"
            } else {
                "refused"
            }
        ));
        let revision = deploy["revision"].as_u64().unwrap_or_default();
        Ok(match (deployed, answer["error"].as_str()) {
            _ if answer.get("outOfScope").is_some() => differs("a policy", "an answer", answer),
            (Ok(deployed), None) => {
                self.server = deployed;
                self.policy = deploy["policy"].clone();
                self.memory.revision = revision;
                Ok(())
            }
            (Err(_), Some(_)) => Ok(()),
            (Ok(_), Some(error)) => differs("a policy", "accepted", error),
            (Err(error), None) => differs("a policy", format!("{error:?}"), "accepted"),
        })
    }

    fn query(&mut self, query: &Value) -> io::Result<Judged> {
        let asked = query::ask(query, &self.memory);
        let answer = self.peer.ask(&json!({ "call": asked }))?;
        let about = format!("the query {query}");
        if answer.get("outOfScope").is_some() {
            return Ok(differs(&about, "an answer", answer));
        }
        let got = match query::read(&answer) {
            Ok(got) => got,
            Err(why) => return Ok(misformed(&about, why, answer)),
        };
        if let Err(why) = self.memory.check(query, &got) {
            return Ok(misformed(&about, why, got));
        }
        let wanted = query::Wanted::new(&self.server, query);
        self.count(format!("query {}", wanted.kind()));
        if matches!(got, query::Answer::Refused(14)) && !wanted.is_unavailable(query, &self.memory)
        {
            return Ok(undecided(&about, &wanted, &got));
        }
        Ok(
            match self
                .memory
                .judge(&self.api.catalog, &self.policy, query, &wanted, &got)
            {
                Ok(omits) => {
                    if omits {
                        self.count("query answered in part".into());
                    }
                    Ok(())
                }
                Err(error) => differs(&about, &wanted, format!("{got}\n   because {error}")),
            },
        )
    }

    fn call(&mut self, call: &Value) -> io::Result<Judged> {
        let rpc = call["rpc"].as_str().unwrap_or_default();
        let Some(method) = self.api.schema.rpcs.get(rpc) else {
            return Ok(Ok(()));
        };
        let mut message = unbase64(call["message"].as_str().unwrap_or_default());
        let tree = self
            .api
            .schema
            .decode(&method.input, &message)
            .unwrap_or(json!({}));
        let mut asked = json!({ "caller": call["caller"] });
        if let Some(http) = call.get("http") {
            for (field, value) in http.as_object().into_iter().flatten() {
                asked[field] = value.clone();
            }
        } else {
            // A field that nobody knows, so that the message is as long as this.
            if let Some(length) = call["length"].as_u64() {
                message.resize(message.len().max(length as usize), 0);
            }
            asked["rpc"] = call["rpc"].clone();
            asked["message"] = json!(base64(&message));
        }
        let answer = self.peer.ask(&json!({ "call": asked }))?;
        let port = if call.get("http").is_some() {
            "HTTP"
        } else {
            "gRPC"
        };
        let about = format!("{port} {rpc} {tree} by {}", call["caller"]);
        if answer.get("outOfScope").is_some() {
            if message.len() > MESSAGE_BYTES {
                self.count("out of scope".into());
                return Ok(Ok(()));
            }
            return Ok(differs(&about, "an answer", answer));
        }
        let mut got = match read(&self.api.schema, method.output.as_str(), &answer) {
            Ok(got) => got,
            Err(why) => return Ok(misformed(&about, why, answer)),
        };
        let before = self.library.clone();
        let subject = call["caller"]["subject"].as_str().unwrap_or_default();
        let made_up = caller(&call["caller"]);
        let wanted = match &made_up {
            Err(_) => Answer::Refused(json!("a caller with a ceiling that is not valid")),
            Ok(caller) => {
                let mut host = Host {
                    server: &self.server,
                    schema: &self.api.schema,
                    library: &mut self.library,
                };
                host.call(subject, caller, Call::protobuf(rpc, &message), &tree)
            }
        };
        if rpc.ends_with("/CreateBook") && tree["bookId"].as_str().unwrap_or_default().is_empty() {
            settle_name(&mut got, &wanted, &mut self.library);
        }
        let kind = match &wanted {
            Answer::Refused(status) => status["reason"]
                .as_str()
                .unwrap_or("AUTHORIZATION_ERROR")
                .to_string(),
            Answer::Done(_) => "OK".into(),
        };
        self.count(format!(
            "{} {kind}",
            rpc.rsplit('/').next().unwrap_or_default()
        ));
        let same = match (&wanted, &got) {
            // The crate has no error for what its caller could not build.
            (Answer::Refused(Value::String(_)), Answer::Refused(status)) => status["code"] == 13,
            (wanted, got) => wanted == got,
        };
        let unreadable = port == "HTTP"
            && has_malformed_mask(&tree)
            && matches!(&got, Answer::Refused(status) if status["code"] == 3);
        if same || unreadable || self.may_refuse(rpc, &tree, &call["caller"], &got) {
            return Ok(Ok(()));
        }
        if matches!(&got, Answer::Refused(status) if status["code"] == 14) {
            // Whether it would have been right is not known, and neither is
            // what it has done.
            self.library = before;
            return Ok(undecided(&about, format!("{wanted:?}"), format!("{got:?}")));
        }
        Ok(differs(&about, format!("{wanted:?}"), format!("{got:?}")))
    }

    /// Whether this is a refusal in place of an empty result. A server can
    /// refuse a Search in all shelves of a branch if it is certain, for anyone
    /// who gets the same claims, that none of them can pass (§4.3).
    fn may_refuse(&self, rpc: &str, request: &Value, caller: &Value, got: &Answer) -> bool {
        let parent = request["parent"].as_str().unwrap_or_default();
        let Some(prefix) = parent.strip_suffix("/shelves/-") else {
            return false;
        };
        if !rpc.ends_with("/SearchBooks") || prefix.split('/').any(|part| part == "-") {
            return false;
        }
        let refused = denial(self.server.domain(), "books.search", parent);
        if *got != Answer::Refused(refused) {
            return false;
        }
        query::is_everywhere(
            self.api,
            &self.server,
            caller,
            prefix,
            "books.search",
            Kind::Deny,
        )
    }
}

/// Whether a server can be unable to read the mask of an HTTP request. That
/// tells nobody anything, so it need not ask first who the caller is.
fn has_malformed_mask(request: &Value) -> bool {
    let mut paths = request["updateMask"]["paths"]
        .as_array()
        .into_iter()
        .flatten();
    paths.any(|path| {
        path.as_str()
            .is_some_and(|path| path.split('.').any(str::is_empty))
    })
}

fn differs(about: &str, wanted: impl ToString, got: impl ToString) -> Judged {
    Err(Outcome::Differs(Difference::new(
        Boundary::Producer,
        about,
        wanted,
        got,
    )))
}

fn misformed(about: &str, why: impl ToString, got: impl ToString) -> Judged {
    Err(Outcome::Differs(Difference::new(
        Boundary::Wire,
        about,
        why,
        got,
    )))
}

fn undecided(about: &str, wanted: impl ToString, got: impl ToString) -> Judged {
    Err(Outcome::InsufficientEvidence(Difference::new(
        Boundary::Producer,
        about,
        wanted,
        got,
    )))
}

/// The peer has made up an ID, and from now on the book has it here too.
fn settle_name(got: &mut Answer, wanted: &Answer, library: &mut Library) {
    let (Answer::Done(got), Answer::Done(wanted)) = (got, wanted) else {
        return;
    };
    let (Some(made), Some(ours)) = (
        got["name"].as_str().map(String::from),
        wanted["name"].as_str(),
    ) else {
        return;
    };
    let is_new = !library.books.contains_key(&made) && made.parse::<authz::Name>().is_ok();
    if !is_new
        || made.rsplit_once('/').map(|(parent, _)| parent)
            != ours.rsplit_once('/').map(|(parent, _)| parent)
    {
        return;
    }
    if let Some(book) = library.books.remove(ours) {
        library.books.insert(made, book);
    }
    got["name"] = json!(ours);
}

/// Reads what a client got on either port, or says why nobody can.
pub fn read(schema: &Schema, output: &str, answer: &Value) -> Result<Answer, String> {
    if let Some(status) = answer.get("status") {
        let bytes = unbase64(status.as_str().unwrap_or_default());
        let status = schema
            .decode("google.rpc.Status", &bytes)
            .ok_or("a google.rpc.Status")?;
        return Ok(Answer::Refused(received(&status)));
    }
    let Some(code) = answer["code"].as_i64() else {
        let bytes = answer["message"].as_str().map(unbase64);
        let message = bytes.and_then(|bytes| schema.decode(output, &bytes));
        return Ok(Answer::Done(plain(
            message.ok_or_else(|| output.to_string())?,
        )));
    };
    let body = answer["body"].as_str().unwrap_or_default();
    let mut body: Value = serde_json::from_str(body).map_err(|error| format!("JSON: {error}"))?;
    if code == 200 {
        // A stream wraps each message.
        let message = match body.get_mut("result") {
            Some(result) => result.take(),
            None => body,
        };
        return Ok(Answer::Done(plain(message)));
    }
    // AIP-193: the number in the body is that of HTTP.
    let mut error = body["error"].take();
    let named = error["status"].as_str().and_then(http::code);
    let (number, _) = named
        .filter(|(_, status)| *status == code && error["code"] == code)
        .ok_or("one status")?;
    error["code"] = json!(number);
    Ok(Answer::Refused(received(&error)))
}

/// A response without what no two servers have in common.
fn plain(mut message: Value) -> Value {
    fn clean(value: &mut Value) {
        match value {
            Value::Array(values) => values.iter_mut().for_each(clean),
            Value::Object(fields) => {
                fields.remove("createTime");
                fields.retain(|field, value| field != "owner" || *value != json!(""));
                if fields.contains_key("nextPageToken") {
                    fields.insert("nextPageToken".into(), json!("another"));
                }
                fields.values_mut().for_each(clean);
            }
            _ => {}
        }
    }
    if message.get("done").is_some() {
        if let Some(fields) = message.as_object_mut() {
            fields.remove("name");
        }
        if let Some(error) = message.get_mut("error") {
            *error = received(error);
        }
        let failed = message["metadata"]
            .get_mut("failedRequests")
            .and_then(Value::as_object_mut);
        failed
            .into_iter()
            .flat_map(Map::values_mut)
            .for_each(|status| *status = received(status));
    }
    clean(&mut message);
    message
}
