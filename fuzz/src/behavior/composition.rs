//! A server and a client together. The client loads what the server says about
//! the caller, and what it then offers has to come true (§4.4).
//!
//! Here neither is compared with the crate. If one of them is the crate, the
//! other is to blame for what goes wrong.

use super::case::{Api, Mix, base64, random as random_case, unbase64};
use super::exam::{beginning, read};
use super::library::Answer;
use super::outcome::{Boundary, Difference, Outcome, Tally};
use super::peer::Peer;
use super::query::{self, Memory};
use super::random::Random;
use super::schema::Schema;
use serde_json::{Value, json};
use std::io;
use std::time::{SystemTime, UNIX_EPOCH};

/// The calls of a case, all under its first policy.
pub fn random(api: &Api, random: &mut Random) -> Value {
    let case = random_case(api, random, Mix { http: false });
    let steps = case["steps"].as_array().into_iter().flatten();
    let calls: Vec<_> = steps
        .clone()
        .filter_map(|step| step.get("call"))
        .cloned()
        .collect();
    let policy = steps
        .filter_map(|step| step.get("deploy"))
        .map(|deploy| deploy["policy"].clone())
        .next();
    json!({ "composition": { "policy": policy, "calls": calls }, "contents": case["contents"] })
}

fn now() -> String {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("after 1970")
        .as_nanos()
        .to_string()
}

/// What an offer promises of the answer to a call.
#[derive(Clone, Copy, PartialEq)]
enum Promise {
    Permitted,
    Denied,
    Nothing,
}

fn promise(verdict: &Value) -> Promise {
    match verdict.as_str() {
        Some("ALLOW") => Promise::Permitted,
        Some("DENY_POLICY" | "DENY_CEILING" | "CEILING") => Promise::Denied,
        _ => Promise::Nothing,
    }
}

/// Whether a failure, or none, keeps what was promised.
fn holds(promise: Promise, failure: Option<&Value>) -> bool {
    let is_denied = failure.is_some_and(|failure| failure["code"] == 7);
    match promise {
        Promise::Permitted => !is_denied,
        Promise::Denied => is_denied,
        Promise::Nothing => true,
    }
}

/// Whether every item of a batch was denied, which is how one that reports
/// them separately says that nothing was permitted.
fn denies_all(answer: &Answer) -> bool {
    let Answer::Done(operation) = answer else {
        return false;
    };
    let failed = operation["metadata"]["failedRequests"].as_object();
    operation["error"]["code"] == 10
        && failed.is_some_and(|failed| {
            !failed.is_empty() && failed.values().all(|failure| failure["code"] == 7)
        })
}

/// Whether a permitted call was denied for the name that it wanted to give. If
/// the caller may not see who has it already, that reads like any other denial
/// (§4.3, Name Collisions).
fn is_hidden_collision(
    schema: &Schema,
    input: &str,
    call: &Value,
    answer: &Answer,
    contents: &Value,
) -> bool {
    let Answer::Refused(failure) = answer else {
        return false;
    };
    let Some(request) = schema.decode(
        input,
        &unbase64(call["message"].as_str().unwrap_or_default()),
    ) else {
        return false;
    };
    let text = |field: &str| request[field].as_str().unwrap_or_default().to_string();
    let id = match call["rpc"].as_str().unwrap_or_default().rsplit('/').next() {
        Some("CreateBook") => text("bookId"),
        Some("MoveBook") => text("name").rsplit('/').next().unwrap_or_default().into(),
        _ => return false,
    };
    let parent = failure["metadata"]["resource"].as_str().unwrap_or_default();
    let taken = format!("{parent}/books/{id}");
    failure["metadata"]["permission"] == "books.create"
        && contents["books"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|book| book["name"] == *taken)
}

fn keeps(offer: &Value, answer: &Answer) -> bool {
    let failure = match answer {
        Answer::Refused(failure) => Some(failure),
        Answer::Done(_) => None,
    };
    if let Some(reason) = offer.get("unavailable") {
        return match reason.as_str() {
            Some("UNIMPLEMENTED") => failure.is_some_and(|failure| failure["code"] == 12),
            _ => holds(promise(reason), failure) || denies_all(answer),
        };
    }
    let Some(items) = offer["items"].as_array() else {
        return holds(promise(&offer["offer"]), failure);
    };
    // A refused batch has no items, and an accepted one says what failed.
    if failure.is_some() || promise(&offer["offer"]) == Promise::Denied {
        return holds(promise(&offer["offer"]), failure);
    }
    let Answer::Done(operation) = answer else {
        unreachable!("it is no failure")
    };
    let failed = &operation["metadata"]["failedRequests"];
    items
        .iter()
        .enumerate()
        .all(|(index, verdict)| holds(promise(verdict), failed.get(index.to_string())))
}

pub fn run(
    api: &Api,
    server: &mut dyn Peer,
    client: &mut dyn Peer,
    case: &Value,
    tally: &mut Tally,
) -> io::Result<Outcome> {
    let mut deploy = beginning(case);
    deploy["deploy"]["policy"] = case["composition"]["policy"].clone();
    deploy["deploy"]["revision"] = json!(1);
    for (number, call) in case["composition"]["calls"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
    {
        let rpc = &call["rpc"];
        let Some(method) = api.schema.rpcs.get(rpc.as_str().unwrap_or_default()) else {
            continue;
        };
        // Whatever the calls before this one did is undone.
        if server.ask(&deploy)?.get("error").is_some() {
            return Ok(Outcome::Passed);
        }
        // A new client for each caller, as a browser would have.
        client.ask(
            &json!({ "open": { "descriptors": base64(&api.descriptors), "mode": "multi" } }),
        )?;
        let asked = json!({ "caller": call["caller"], "anchors": [""], "maximum": "PROFILE_SCOPED_CLAIMS" });
        let mut query = query::ask(&asked, &Memory::default());
        let sent = client.ask(&json!({ "dispatch": asked }))?;
        query["message"] = sent["request"].clone();
        let Some(reply) = server
            .ask(&json!({ "call": query }))?
            .get("message")
            .cloned()
        else {
            continue;
        };
        let received =
            client.ask(&json!({ "finish": { "ticket": 0, "protobuf": reply, "now": now() } }))?;
        let offer = client.ask(&json!({ "offer": {
            "rpc": rpc, "protobuf": call["message"], "ceiling": call["caller"]["ceiling"],
            "maximum": "PROFILE_SCOPED_CLAIMS", "now": now(),
        } }))?;
        let verdict = offer["offer"]
            .as_str()
            .or(offer["unavailable"].as_str())
            .unwrap_or("nothing");
        let request = json!({ "caller": call["caller"], "rpc": rpc, "message": call["message"] });
        let answer = server.ask(&json!({ "call": request }))?;
        let differs = |boundary, wanted: String, got: String| {
            let found = Difference::new(boundary, &call.to_string(), wanted, got);
            Ok(Outcome::Differs(Difference {
                step: number + 1,
                kind: format!("{rpc} after {verdict}"),
                ..found
            }))
        };
        let answer = match read(&api.schema, &method.output, &answer) {
            Ok(answer) => answer,
            Err(why) => return differs(Boundary::Wire, why, answer.to_string()),
        };
        *tally
            .entry(format!(
                "offer {verdict}, then {}",
                if matches!(answer, Answer::Done(_)) {
                    "done"
                } else {
                    "refused"
                }
            ))
            .or_default() += 1;
        let is_kept = keeps(&offer, &answer)
            || offer["offer"] == "ALLOW"
                && is_hidden_collision(
                    &api.schema,
                    &method.input,
                    call,
                    &answer,
                    &case["contents"],
                );
        if received["receipt"] != "accepted" || !is_kept {
            return differs(
                Boundary::Composition,
                format!("{offer} after {received}"),
                format!("{answer:?}"),
            );
        }
    }
    Ok(Outcome::Passed)
}
