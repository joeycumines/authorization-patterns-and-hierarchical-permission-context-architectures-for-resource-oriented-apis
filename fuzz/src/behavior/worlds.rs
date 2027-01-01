//! Two deployments that differ in something that a caller may not know. The
//! caller asks both the same, and must not be able to tell them apart (§3.6,
//! §4.3).
//!
//! Nothing here depends on what the crate answers, except to find out what a
//! caller may not know.

use super::case::{Api, Mix, random_call, random_caller, random_contents, random_query, unbase64};
use super::exam::{beginning, read};
use super::outcome::{Boundary, Difference, Outcome};
use super::peer::Peer;
use super::policy;
use super::query::{self, Answer, Memory};
use super::random::Random;
use authz::Pattern;
use authz::context::Kind;
use authz::freshness::Timestamp;
use serde_json::{Value, json};
use std::io;

/// A pair and the steps for both, or nothing if these choices do not make one.
pub fn random(api: &Api, random: &mut Random, mix: Mix) -> Option<Value> {
    let is_valid = |rules: &Value| api.deploy(rules).is_ok();
    let (rules, contents) = (policy::random(random, &is_valid), random_contents(random));
    let mut pair = if random.percent(50) {
        secret_rule(random, &rules, &contents, &is_valid)?
    } else {
        secret_row(api, random, &rules, &contents)?
    };
    mix.apply(pair["steps"].as_array_mut()?);
    Some(pair)
}

/// One of the two policies has a private rule more. Above the level of its key
/// this shows nowhere.
fn secret_rule(
    random: &mut Random,
    rules: &Value,
    contents: &Value,
    is_valid: &dyn Fn(&Value) -> bool,
) -> Option<Value> {
    let [level, grant] = policy::random_secret(random);
    let is_permit = grant.1["forbid"] != true;
    let without = policy::with(rules, [level.clone()]);
    let with = policy::with(&without, [grant]);
    if !is_valid(&without) || !is_valid(&with) {
        return None;
    }
    let level: Pattern = level.1["level"].as_str()?.parse().ok()?;
    let mut steps: Vec<Value> = Vec::new();
    for _ in 0..8 {
        let mut step = random_query(random, 1);
        step["query"].as_object_mut()?.remove("floor");
        // A permit that reaches over a ceiling of the session is a fault, whether
        // or not it is private (§3.3).
        if is_permit {
            let caller = step["query"]["caller"].as_object_mut()?;
            caller.remove("scopedCeilings");
        }
        let mut anchors = step["query"]["anchors"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str);
        // At the level itself, and below, a call would tell the same.
        if anchors.all(|anchor| {
            anchor.split('/').filter(|part| !part.is_empty()).count() < level.atoms().len()
        }) {
            steps.push(step);
        }
    }
    let world = |policy: &Value| json!({ "contents": contents, "policy": policy });
    (!steps.is_empty())
        .then(|| json!({ "worlds": [world(&without), world(&with)], "steps": steps }))
}

/// One of the two libraries lacks a book, and the caller is denied everything
/// on its shelf.
fn secret_row(api: &Api, random: &mut Random, rules: &Value, contents: &Value) -> Option<Value> {
    let books = contents["books"].as_array()?;
    let secret = random.below(books.len());
    let name = books.get(secret)?["name"].as_str()?;
    let shelf = name.rsplitn(3, '/').nth(2)?;
    let server = api.deploy(rules).ok()?;
    let caller = random_caller(random);
    let is_denied = |key: &authz::descriptor::Key| {
        query::is_everywhere(
            api,
            &server,
            &caller,
            shelf,
            key.permission().key(),
            Kind::Deny,
        )
    };
    if !api
        .catalog
        .keys()
        .iter()
        .filter(|key| key.reaches(&shelf.parse().expect("a name")))
        .all(is_denied)
    {
        return None;
    }
    let mut fewer = contents.clone();
    fewer["books"].as_array_mut()?.remove(secret);
    let names: Vec<_> = books
        .iter()
        .filter_map(|book| Some(book["name"].as_str()?.to_string()))
        .collect();
    let mut steps = Vec::new();
    for _ in 0..8 {
        let mut step = if random.percent(10) {
            random_query(random, 1)
        } else {
            random_call(api, random, &names)
        };
        let fields = step.as_object_mut()?.values_mut().next()?;
        fields["caller"] = caller.clone();
        // A server makes up the ID that a caller leaves out, and not the same
        // one twice.
        let message = unbase64(fields["message"].as_str().unwrap_or_default());
        let is_creation = fields["rpc"]
            .as_str()
            .is_some_and(|rpc| rpc.ends_with("/CreateBook"));
        let request = "library.v1.CreateBookRequest";
        if is_creation
            && api
                .schema
                .decode(request, &message)
                .is_some_and(|tree| tree["bookId"].as_str().unwrap_or_default().is_empty())
        {
            continue;
        }
        steps.push(step);
    }
    let world = |contents: &Value| json!({ "contents": contents, "policy": rules });
    Some(json!({ "worlds": [world(contents), world(&fewer)], "steps": steps }))
}

/// What a peer answers in one world, without what no two answers have in
/// common.
fn answers(
    api: &Api,
    peer: &mut dyn Peer,
    world: &Value,
    steps: &Value,
) -> io::Result<Vec<String>> {
    peer.ask(&beginning(world))?;
    // Both policies are the same revision of the store: a private edit is one
    // of many that others have made.
    let deployed = peer.ask(&json!({ "deploy": { "policy": world["policy"], "revision": 1 } }))?;
    let mut all = vec![deployed.to_string()];
    for step in steps.as_array().into_iter().flatten() {
        if let Some(query) = step.get("query") {
            let answer = peer.ask(&json!({ "call": query::ask(query, &Memory::default()) }))?;
            all.push(match query::read(&answer) {
                Ok(Answer::Given(mut response)) => {
                    response.stamp.expires = Timestamp::new(0, 0).expect("a time");
                    Answer::Given(response).to_string()
                }
                Ok(refused) => refused.to_string(),
                Err(why) => format!("{why} in {answer}"),
            });
            continue;
        }
        let call = &step["call"];
        let mut asked = json!({ "caller": call["caller"] });
        match call.get("http").and_then(Value::as_object) {
            Some(http) => http
                .iter()
                .for_each(|(field, value)| asked[field] = value.clone()),
            None => ["rpc", "message"]
                .into_iter()
                .for_each(|field| asked[field] = call[field].clone()),
        }
        let Some(method) = api
            .schema
            .rpcs
            .get(call["rpc"].as_str().unwrap_or_default())
        else {
            continue;
        };
        let answer = read(
            &api.schema,
            &method.output,
            &peer.ask(&json!({ "call": asked }))?,
        );
        all.push(format!("{answer:?}"));
    }
    Ok(all)
}

pub fn run(api: &Api, peer: &mut dyn Peer, pair: &Value) -> io::Result<Outcome> {
    let one = answers(api, peer, &pair["worlds"][0], &pair["steps"])?;
    let other = answers(api, peer, &pair["worlds"][1], &pair["steps"])?;
    let Some(step) = one.iter().zip(&other).position(|(one, other)| one != other) else {
        return Ok(Outcome::Passed);
    };
    let about = if step == 0 {
        "the policy".into()
    } else {
        pair["steps"][step - 1].to_string()
    };
    let kind = pair["steps"][step.saturating_sub(1)]["call"]["rpc"]
        .as_str()
        .unwrap_or("a query");
    let kind = format!(
        "{} in two worlds",
        if step == 0 { "a policy" } else { kind }
    );
    let got = format!("{}, in the other world", other[step]);
    let found = Difference::new(Boundary::Producer, &about, &one[step], got);
    Ok(Outcome::Differs(Difference {
        step,
        kind,
        ..found
    }))
}
