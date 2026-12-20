//! Indirect names: aliases and secondary keys resolved before policy (§3.4),
//! and the zero-match rule when one resolves to nothing (§4.3).

use authz::Name;
use authz::context::{Profile, Projection, encode_response_protobuf};
use authz::policy::{Ceiling, ErrorPolicy, Grant, PolicyError, Selection};
use authz::server::{Alias, Code, Handlers, Server, Status, Step};
use authz::store::{Boundary, Policy};

use crate::support::*;

const WIDGET: &str = "companies/A/teams/B/widgets/w1";

fn alias(supplied: &str, resolved: Option<&str>) -> Alias {
    Alias {
        supplied: nm(supplied),
        resolved: resolved.map(nm),
        own_resource: true,
        readable_now: true,
    }
}

/// `teams/mine` stands for Team B, and `widgets/latest` for a moving row.
fn mine() -> Alias {
    alias("companies/A/teams/mine", Some(TEAM))
}

fn run(server: &Server, rpc: &str, body: Vec<u8>, aliases: &[Alias]) -> Result<Step, Box<Status>> {
    server
        .authorize_with_aliases(&caller(), &call(rpc, body), "r1", aliases)
        .map(|proceed| proceed.begin())
        .map_err(Box::new)
}

fn refused(server: &Server, rpc: &str, body: Vec<u8>, aliases: &[Alias]) -> Option<Code> {
    run(server, rpc, body, aliases)
        .err()
        .map(|status| status.code)
}

fn indexed(policy: Policy) -> Server {
    indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed)
}

#[test]
fn an_alias_prefix_resolves_before_policy() {
    let mut policy = viewer_policy(Name::root());
    policy.assign("alice", forbid(nm(WIDGET), vec![operation_selector("get")]));
    let server = indexed(policy);
    let child = "companies/A/teams/mine/widgets/w1";
    let status = run(
        &server,
        SUITE_GET,
        bytes_field(1, child.as_bytes()),
        &[mine()],
    )
    .err()
    .expect("the forbid on the canonical widget applies");
    assert_eq!(status.code, Code::PermissionDenied);
    assert_eq!(status.resource.as_bytes(), child.as_bytes());

    let sibling = "companies/A/teams/mine/widgets/w2";
    let Ok(Step::Read(read)) = run(
        &server,
        SUITE_GET,
        bytes_field(1, sibling.as_bytes()),
        &[mine()],
    ) else {
        panic!("the sibling is allowed")
    };
    assert!(*read.target() == nm("companies/A/teams/B/widgets/w2"));
}

#[test]
fn prefixes_resolve_from_the_outside_in() {
    let server = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    let aliases = [
        mine(),
        alias("companies/A/teams/B/widgets/latest", Some(WIDGET)),
    ];
    let supplied = "companies/A/teams/mine/widgets/latest";
    let Ok(Step::Read(read)) = run(
        &server,
        SUITE_GET,
        bytes_field(1, supplied.as_bytes()),
        &aliases,
    ) else {
        panic!("both steps resolve")
    };
    assert!(*read.target() == nm(WIDGET));
}

#[test]
fn a_miss_is_reported_only_to_a_caller_who_could_see_every_candidate() {
    let latest = || [alias("companies/A/teams/B/widgets/latest", None)];
    let body = || bytes_field(1, b"companies/A/teams/B/widgets/latest");
    let get = |policy: Policy| refused(&indexed(policy), SUITE_GET, body(), &latest());

    assert_eq!(get(viewer_policy(nm(TEAM))), Some(Code::NotFound));
    assert_eq!(get(Policy::empty()), Some(Code::PermissionDenied));

    // One hidden candidate is enough to withhold the absence. A stored rule
    // like this would need a boundary, so it comes with the request (§3.6).
    let mut partial = Policy::empty();
    partial.assign("alice", permit(nm(TEAM), vec![operation_selector("get")]));
    let mut barred_from_one = caller();
    barred_from_one
        .grants
        .push(forbid(nm(WIDGET), vec![operation_selector("get")]));
    assert_eq!(
        indexed(partial)
            .authorize_with_aliases(&barred_from_one, &call(SUITE_GET, body()), "r1", &latest())
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied)
    );

    // Listing the parent shows which children exist, whatever Get would say.
    let mut lister = viewer_policy(nm(TEAM));
    lister.assign("alice", forbid(nm(WIDGET), vec![operation_selector("get")]));
    assert_eq!(get(lister), Some(Code::NotFound));

    // A forbid over every candidate decides the request without a lookup.
    let mut barred = viewer_policy(nm(TEAM));
    barred.assign("alice", forbid(nm(TEAM), vec![operation_selector("get")]));
    assert_eq!(get(barred), Some(Code::PermissionDenied));
}

#[test]
fn a_miss_does_not_reveal_whether_a_private_rule_exists() {
    let latest = [alias("companies/A/teams/B/widgets/latest", None)];
    let open = || {
        let mut policy = Policy::empty();
        policy.assign("alice", permit(nm(TEAM), vec![operation_selector("get")]));
        policy.boundaries.push(Boundary {
            key: text("widgets.get"),
            level: pattern(&[
                "companies",
                "{company}",
                "teams",
                "{team}",
                "widgets",
                "{widget}",
            ]),
        });
        policy
    };
    let mut hidden = open();
    let mut rule = Grant::forbid(
        nm(WIDGET),
        Selection::Selectors(vec![operation_selector("get")]),
    );
    rule.private = true;
    hidden.assign("alice", rule);
    let body = || bytes_field(1, b"companies/A/teams/B/widgets/latest");
    for policy in [open(), hidden] {
        assert_eq!(
            refused(&indexed(policy), SUITE_GET, body(), &latest),
            Some(Code::PermissionDenied)
        );
    }
}

#[test]
fn an_upsert_through_an_alias_names_only_the_update() {
    let mut policy = Policy::empty();
    policy.assign(
        "alice",
        permit(nm(TEAM), vec![operation_selector("update")]),
    );
    let server = server_with(suite_catalog(), policy);
    let supplied = "companies/A/teams/mine/widgets/w1";
    let status = run(
        &server,
        SUITE_UPDATE,
        update_body(supplied, &[], None, true),
        &[mine()],
    )
    .err()
    .expect("create is missing");
    assert_eq!(status.permission.as_bytes(), b"widgets.update");
    assert_eq!(status.resource.as_bytes(), supplied.as_bytes());

    // Written directly, the denial names the derived parent and its key.
    let status = run(
        &server,
        SUITE_UPDATE,
        update_body(WIDGET, &[], None, true),
        &[],
    )
    .err()
    .expect("create is missing");
    assert_eq!(status.permission.as_bytes(), b"widgets.create");
    assert_eq!(status.resource.as_bytes(), TEAM.as_bytes());
}

#[test]
fn an_anchor_below_an_alias_is_canonical_and_needs_every_step_visible() {
    let server = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    let supplied = "companies/A/teams/mine/widgets/w1";
    let ask = |own_resource| {
        let mut team = mine();
        team.own_resource = own_resource;
        team.readable_now = false;
        server
            .query_permission_contexts(
                &caller(),
                &query_for(&[supplied], Profile::GrantShaped),
                &snapshot_current("v1:auth:1:1", 100),
                &[team],
            )
            .ok()
            .expect("the query is valid")
            .contexts
    };
    let contexts = ask(true);
    assert_eq!(contexts.len(), 1);
    assert_eq!(contexts[0].anchor.to_bytes(), WIDGET.as_bytes());
    assert_eq!(
        contexts[0].requested_anchors[0].to_bytes(),
        supplied.as_bytes()
    );
    assert!(ask(false).is_empty());
}

#[test]
fn a_conditional_rule_its_subject_cannot_name_shows_nowhere() {
    let updater = || {
        let mut policy = Policy::empty();
        policy.assign(
            "alice",
            permit(Name::root(), vec![operation_selector("update")]),
        );
        policy
    };
    let suspended = || {
        let mut rule = Grant::forbid(
            nm("companies/A"),
            Selection::Selectors(vec![operation_selector("update")]),
        );
        rule.predicate = Some(text("suspended"));
        rule
    };
    // A policy write refuses the rule: its condition would reveal it (§3.6).
    let mut stored = updater();
    stored.assign("alice", suspended());
    assert_eq!(
        Server::register(
            suite_catalog(),
            stored,
            Projection::Indexed {
                maximum: Profile::ScopedClaims,
                descendant_budget: None,
            },
            Handlers::none(),
            ErrorPolicy::FailClosed,
        )
        .err(),
        Some(PolicyError::InvalidPrivacy)
    );
    // One that comes with the request is withheld instead.
    let answer = |hidden: bool| {
        let mut caller = caller();
        if hidden {
            caller.grants.push(suspended());
        }
        let response = indexed(updater())
            .query_permission_contexts(
                &caller,
                &query_for(&["companies/A/teams/B/widgets/w1"], Profile::ScopedClaims),
                &snapshot_current("v1:auth:1:1", 100),
                &[],
            )
            .ok()
            .expect("the query is valid");
        let _ = encode_response_protobuf(&response);
        response
            .key_sets
            .iter()
            .flat_map(|set| set.keys.iter())
            .any(|key| key.as_bytes() == b"widgets.update")
    };
    assert!(answer(false));
    assert!(!answer(true), "a CONDITIONAL claim would reveal the rule");
}

#[test]
fn a_client_never_advises_an_unresolved_alias_from_its_spelling() {
    use authz::client::{Offer, Verdict};
    let latest = [alias("companies/A/teams/B/widgets/latest", None)];
    let request = call(
        SUITE_GET,
        bytes_field(1, b"companies/A/teams/B/widgets/latest"),
    );
    let advise = |policy: Policy| {
        let client = client_with_root_snapshot(&indexed(policy));
        client
            .offer_with_aliases(&request, &Ceiling::Unrestricted, ts(1_000, 0), &latest)
            .ok()
    };
    assert!(matches!(
        advise(viewer_policy(Name::root())),
        Some(Offer::Atomic(Verdict::Allow))
    ));
    let mut partial = viewer_policy(Name::root());
    partial.assign("alice", forbid(nm(WIDGET), vec![operation_selector("get")]));
    assert!(matches!(
        advise(partial),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));
}

/// A client holding the server's own root snapshot.
fn client_with_root_snapshot(server: &Server) -> authz::client::Client {
    let mut client = client_for(suite_catalog(), authz::client::Retention::Multi);
    let (query, ticket) = client
        .dispatch(vec![Name::root()], Profile::ScopedClaims)
        .ok()
        .expect("dispatch");
    let response = server
        .query_permission_contexts(
            &caller(),
            &query,
            &snapshot_current("v1:auth:1:1", 2_000),
            &[],
        )
        .ok()
        .expect("root snapshot");
    assert!(client.receive(ticket, &response, ts(1_000, 0)).accepted);
    client
}
