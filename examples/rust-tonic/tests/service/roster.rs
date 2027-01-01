//! A server that lacks something for its API does not start, and a policy that
//! needs more than the server has is not taken.

use crate::library::{Stub, collect, follow, named, refuse, replace, service, stub};
use authz::policy::{Assignment, Grant, Policy, Recipient, Selection, Selector};
use authz::{Name, descriptor::AccessClass};
use authz_tonic::{CONTEXTS, Caller, Roster};
use std::time::SystemTime;

fn why_not(change: impl FnOnce(&mut Roster<Stub>)) -> String {
    service::<()>(change)
        .err()
        .map(|error| error.to_string())
        .unwrap_or_default()
}

#[test]
fn incomplete_rosters() {
    let (get, import, watch) = (named("GetBook"), named("ImportBooks"), named("WatchBook"));
    assert_eq!(why_not(|_| {}), "");
    assert_eq!(
        why_not(|roster| roster.routes.retain(|route| route.rpc() != get)),
        format!("{get} is declared and not served")
    );
    assert_eq!(
        why_not(|roster| roster.routes.push(stub(get))),
        format!("{get} is served twice")
    );
    for unknown in [named("BurnBook"), CONTEXTS] {
        assert_eq!(
            why_not(|roster| roster.routes.push(stub(unknown))),
            format!("{unknown} is served and not declared")
        );
    }
    let wait = "google.longrunning.Operations/WaitOperation";
    assert_eq!(
        why_not(|roster| roster.routes.push(stub(wait))),
        format!("{wait} is declared as unimplemented and served")
    );
    for (rpc, route) in [
        (import, stub(import)),
        (watch, stub(watch)),
        (get, follow(get)),
        (get, collect(get)),
    ] {
        assert_eq!(
            why_not(|roster| replace(roster, route)),
            format!("{rpc} is not served as it is declared")
        );
    }
    let guarded = stub(get).guarded(refuse);
    assert_eq!(
        why_not(|roster| replace(roster, guarded)),
        format!("{get} has a declaration, and another policy as well")
    );
}

/// What a method needs from its handler is known before a policy is in force.
#[test]
fn missing_capabilities() {
    let check = |change: fn(&mut Roster<Stub>)| {
        service::<()>(change)
            .unwrap()
            .check(Policy::new(), Vec::new())
    };
    check(|_| {}).unwrap();
    check(|roster| roster.policies.truncate(1)).expect_err("a named policy is missing");
    check(|roster| replace(roster, stub(named("SearchBooks"))))
        .expect_err("the results of a search are not filtered");
    check(|roster| replace(roster, stub(named("LendBooks"))))
        .expect_err("a partial batch is done as a whole");
}

/// The grants that a mapping uses are checked as those of a policy.
#[test]
fn grants_that_do_not_fit() {
    let service = service::<()>(|_| {}).unwrap();
    let read =
        |resource: &str| Selection::Selectors(vec![Selector::class(resource, AccessClass::Read)]);
    let north = || "branches/north".parse::<Name>().unwrap();
    let book = || Grant::permit(north(), read("library.example/Book"));
    let check = |grant| service.check(Policy::new(), vec![book(), grant]);
    check(book().when("book_owner").unwrap()).unwrap();
    check(book().when("is_monday").unwrap()).expect_err("a predicate that nobody answers");
    check(Grant::permit(north(), read("library.example/Map"))).expect_err("no such type");
    let owner = Selection::Roles(vec!["owner".to_owned()]);
    check(Grant::permit(north(), owner)).expect_err("no such role");
    // Nothing of a check stays.
    assert!(service.revision().is_none());
}

/// Callers hold the same if what they hold reads the same, and nothing of who
/// they are at the moment counts.
#[test]
fn rights_of_callers() {
    let service = service::<()>(|_| {}).unwrap();
    let grant = |scope: &str| {
        let read = Selector::class("library.example/Book", AccessClass::Read);
        Grant::permit(scope.parse().unwrap(), Selection::Selectors(vec![read]))
    };
    let policy = || {
        let mut policy = Policy::new();
        policy.bindings.push(Assignment {
            recipient: Recipient::Subject("ada".to_owned()),
            grant: grant("branches/south"),
        });
        policy
    };
    service
        .deploy(authz_tonic::Deployment {
            policy: policy(),
            caller: Box::new(|()| Err("nobody calls".into())),
            revision: authz::freshness::Revision::new("test", 1, 1).unwrap(),
        })
        .unwrap();
    let rights = |grants: Vec<Grant>, agent: Option<&str>| {
        let mut caller = Caller::new("ada", SystemTime::now());
        caller.grants = authz::server::ResolvedGrants::Replace(grants);
        caller.agent = agent.map(String::from);
        service.rights(caller).unwrap()
    };
    let north = rights(vec![grant("branches/north")], None);
    assert_eq!(north, rights(vec![grant("branches/north")], Some("helper")));
    assert_ne!(north, rights(vec![grant("branches/south")], None));
    assert_ne!(north, rights(Vec::new(), None));
}
