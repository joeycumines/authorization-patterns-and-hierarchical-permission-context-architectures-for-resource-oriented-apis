//! The scenario that every program under `examples/` shares: what the server
//! tells each subject, and what a client makes of that.

use crate::clients::{client, now, published, verdict};
use crate::support::{LIBRARY, POLICY, Running};
use authz::client::{Delivery, Offer, Retention, Unavailable, Verdict};
use authz::context::{Profile, Query};
use authz::policy::{Ceiling, Role, Selector};
use authz::request::{Call, Encoding};
use authz::{Name, descriptor::AccessClass};
use library_server::api::API;
use serde_json::{Map, Value, json};

const SCENARIO: &str = include_str!("../../../../tests/fixtures/library.scenario.json");
const MANIFEST: &str = include_str!("../../../../tests/fixtures/library.manifest.json");

fn scenario() -> Value {
    serde_json::from_str(SCENARIO).unwrap()
}

fn text(value: &Value) -> &str {
    value.as_str().unwrap()
}

fn list(value: &Value) -> &[Value] {
    value.as_array().unwrap()
}

fn class(name: &Value) -> AccessClass {
    match text(name) {
        "READ" => AccessClass::Read,
        "CREATE" => AccessClass::Create,
        "UPDATE" => AccessClass::Update,
        "DELETE" => AccessClass::Delete,
        "ADMIN" => AccessClass::Admin,
        "EXECUTE" => AccessClass::Execute,
        other => panic!("{other} is no access class"),
    }
}

/// What the crate makes of the descriptors, which the client without the crate
/// has to make of them too.
#[test]
fn the_shared_manifest() {
    let ours: Value = serde_json::from_slice(API.manifest()).unwrap();
    assert_eq!(ours, serde_json::from_str::<Value>(MANIFEST).unwrap());
}

#[test]
fn the_shared_roles() {
    let policy: Value = serde_json::from_str(POLICY).unwrap();
    let roles = policy["roles"].as_object().unwrap();
    let keys = scenario()["roles"].clone();
    assert_eq!(roles.len(), keys.as_object().unwrap().len());
    for (name, selectors) in roles {
        let selectors = list(selectors)
            .iter()
            .map(|one| Selector::class(text(&one["resourceType"]), class(&one["accessClass"])))
            .collect();
        let mut expanded = API
            .catalog()
            .expand_role(&Role::new(name, selectors))
            .unwrap();
        expanded.sort();
        assert_eq!(json!(expanded), keys[name], "{name}");
    }
}

fn limits(ceilings: &Value, offer: &Value) -> Ceiling {
    let Some(name) = offer["ceiling"].as_str() else {
        return Ceiling::Unrestricted;
    };
    let limit = |one: &Value| authz::policy::Limit {
        resource: authz::policy::ResourceType::Exact(text(&one["resourceType"]).into()),
        class: class(&one["accessClass"]),
    };
    Ceiling::Restricted(list(&ceilings[name]).iter().map(limit).collect())
}

fn named(verdict: Verdict) -> Value {
    json!(match verdict {
        Verdict::Allow => "ALLOW",
        Verdict::DenyPolicy => "DENY_POLICY",
        Verdict::DenyCeiling => "DENY_CEILING",
        Verdict::Conditional => "CONDITIONAL",
        Verdict::Unloaded => "UNLOADED",
        Verdict::Defer => "DEFER",
    })
}

/// An offer as the scenario writes it.
fn told(offer: Result<Offer, Unavailable>) -> (Value, Option<Value>) {
    match offer {
        Err(Unavailable::Unimplemented) => (json!("UNIMPLEMENTED"), None),
        Err(Unavailable::Ceiling) => (json!("CEILING"), None),
        Err(Unavailable::Effect) => (json!("EFFECT"), None),
        Ok(Offer::Partial { operation, items }) => (
            named(operation),
            Some(items.into_iter().map(named).collect()),
        ),
        Ok(atomic) => (named(verdict(atomic)), None),
    }
}

#[tokio::test]
async fn the_shared_scenario() {
    let server = Running::start().await;
    server.rule(POLICY).unwrap();
    let (descriptors, _) = published(&server).await;
    let scenario = scenario();
    for view in list(&scenario["views"]) {
        let about = text(&view["about"]);
        let token = format!("session-{}", text(&view["subject"]));
        let maximum = match text(&view["reply"]["profile"]) {
            "PROFILE_GRANT_SHAPED" => Profile::GrantShaped,
            _ => Profile::ScopedClaims,
        };
        let query = Query {
            service: "library.example".into(),
            anchors: vec![Name::root()],
            maximum,
            floor: None,
        };
        let query = String::from_utf8(query.encode_protojson()).unwrap();
        let (status, reply) = server
            .http(&token, "POST", "/v1:queryPermissionContexts", &query)
            .await;
        assert_eq!(status, 200, "{about}");
        // The scenario has nothing that only this server and this moment give.
        let mut lasting: Map<String, Value> = reply.as_object().unwrap().clone();
        for field in [
            "service",
            "descriptorEtag",
            "subjectContextId",
            "snapshotToken",
            "expireTime",
        ] {
            assert!(lasting.remove(field).is_some(), "{about}: {field}");
        }
        assert_eq!(Value::Object(lasting), view["reply"], "{about}");

        let mut client = client(&descriptors, Retention::Multi);
        let (_, ticket) = client.dispatch(vec![Name::root()], maximum).unwrap();
        let reply = Delivery::RawBytes {
            encoding: Encoding::ProtoJson,
            bytes: reply.to_string().into_bytes(),
        };
        assert!(client.finish(ticket, reply, now()).accepted(), "{about}");
        let advice = client.at(now());
        for (at, keys) in view["allowedKeys"].as_object().unwrap() {
            let scope = match at.as_str() {
                "" => Name::root(),
                name => name.parse().unwrap(),
            };
            let got = advice.allowed_keys(&scope).unwrap();
            assert_eq!(json!(got), *keys, "{about}: {at}");
        }
        let usable: Vec<_> = advice
            .discover(&Ceiling::Unrestricted)
            .iter()
            .map(|method| method.rpc().rsplit('/').next().unwrap().to_owned())
            .collect();
        assert_eq!(json!(usable), view["discover"], "{about}");
        for offer in list(&view["offers"]) {
            let rpc = match text(&offer["rpc"]) {
                full if full.contains('/') => full.to_owned(),
                method => format!("{LIBRARY}/{method}"),
            };
            let body = offer["request"].to_string();
            let got = advice.offer(
                Call::proto_json(&rpc, body.as_bytes()),
                &limits(&scenario["ceilings"], offer),
            );
            let wanted = (offer["is"].clone(), offer.get("items").cloned());
            assert_eq!(told(got), wanted, "{about}: {offer}");
        }
    }
}
