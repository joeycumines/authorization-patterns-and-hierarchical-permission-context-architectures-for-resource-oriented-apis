//! What callers come to, in the cases that every server of the library is tested
//! with.

use crate::support::{Running, bindings, mapping};
use authz::server::ResolvedGrants;
use authz_tonic::{Caller, digest, document};
use library_server::access::{Bindings, Facts};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::time::SystemTime;

fn caller(wanted: &Value, expiry: SystemTime) -> Caller {
    let list = |field: &str| wanted.get(field).unwrap_or(&json!([])).to_string();
    let mut caller = Caller::new(wanted["subject"].as_str().unwrap(), expiry);
    caller.agent = wanted["agent"].as_str().map(String::from);
    caller.grants = ResolvedGrants::Replace(document::grants(&list("grants")).unwrap());
    if let Some(ceiling) = wanted.get("ceiling") {
        caller.ceiling = document::ceiling(&ceiling.to_string()).unwrap();
    }
    caller.scoped_ceilings = document::scoped_ceilings(&list("scopedCeilings")).unwrap();
    caller
}

#[tokio::test]
async fn callers_come_from_facts() {
    let server = Running::start().await;
    let expiry = SystemTime::now() + crate::support::HOUR;
    let table = mapping();
    let cases = table["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    // A client keeps what it was told for as long as the context is the same, so
    // the same facts have to come to the same rights under the same bindings.
    let mut known = BTreeMap::new();
    for case in cases {
        let about = case["about"].as_str().unwrap();
        let bindings = case.get("bindings").map_or_else(bindings, Value::to_string);
        let facts = Facts::read(&case["facts"].to_string(), expiry).unwrap();
        let got = Bindings::read(&bindings).unwrap().caller(&facts);
        if case["fault"] == true {
            assert!(got.is_err(), "{about}");
            continue;
        }
        let (got, ignored) = got.unwrap_or_else(|error| panic!("{about}: {error}"));
        let wanted = caller(&case["caller"], expiry);
        let count = case["ignored"].as_u64().unwrap_or_default();
        assert_eq!(ignored.len() as u64, count, "{about}: {ignored:?}");
        assert_eq!(got.subject, wanted.subject, "{about}");
        assert_eq!(got.agent, wanted.agent, "{about}");
        assert_eq!(got.expiry, expiry, "{about}");
        let context = digest(&format!(
            "{}{bindings}",
            serde_json::to_string(&facts).unwrap()
        ));
        let rights = server.app.service.rights(got).unwrap();
        assert!(!rights.is_empty(), "{about}");
        assert_eq!(
            rights,
            server.app.service.rights(wanted).unwrap(),
            "{about}"
        );
        assert_eq!(
            known.entry(context).or_insert_with(|| rights.clone()),
            &rights,
            "{about}"
        );
    }
}

/// Bindings that cannot be applied are not published, and those before stay.
#[tokio::test]
async fn invalid_bindings() {
    let server = Running::start().await;
    let before = server.app.service.revision().unwrap();
    for (about, document) in [
        ("not JSON", "{".to_owned()),
        ("nothing", "null".to_owned()),
        ("no object", "[]".to_owned()),
        (
            "an unknown field",
            json!({ "teams": [], "people": [] }).to_string(),
        ),
        ("a field twice", r#"{"teams":[],"teams":[]}"#.to_owned()),
        (
            "a limit that is not known",
            binding(json!({ "until": "2030" })),
        ),
        (
            "no scope",
            json!({ "teams": [{ "team": "inspectors", "role": "reader" }] }).to_string(),
        ),
        ("no such role", binding(json!({ "role": "owner" }))),
        ("no name", binding(json!({ "team": "" }))),
        (
            "a bad scope",
            binding(json!({ "scope": "branches//north" })),
        ),
        (
            "a scope of something else",
            binding(json!({ "scope": "maps/north" })),
        ),
        (
            "lending everywhere",
            binding(json!({ "role": "librarian", "scope": "" })),
        ),
    ] {
        server.app.publish(&document).expect_err(about);
        assert!(
            server.app.service.revision() == Some(before.clone()),
            "{about}"
        );
    }
    server.app.publish(&binding(json!({}))).unwrap();
    assert!(server.app.service.revision() != Some(before));
}

/// A good binding with something changed.
fn binding(change: Value) -> String {
    let mut binding = json!({ "team": "inspectors", "role": "reader", "scope": "branches/north" });
    let fields = change.as_object().unwrap().clone();
    binding.as_object_mut().unwrap().extend(fields);
    json!({ "teams": [binding] }).to_string()
}
