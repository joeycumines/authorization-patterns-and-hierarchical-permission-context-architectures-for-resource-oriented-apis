//! Indirect names: aliases and secondary keys resolved before policy (§3.4),
//! and the zero-match rule when one resolves to nothing (§4.3).

use authz::Name;
use authz::context::{Profile, Projection};
use authz::policy::{Boundary, Policy};
use authz::policy::{Ceiling, ErrorPolicy, Grant, PolicyError, Selection};
use authz::server::{Alias, Code, Handlers, Server, Status, Step, Visibility};

use crate::support::*;

const WIDGET: &str = "companies/A/teams/B/widgets/w1";

fn alias(supplied: &str, resolved: Option<&str>) -> Alias {
    let supplied = nm(supplied);
    match resolved {
        Some(target) => Alias::Resolved {
            supplied,
            target: nm(target),
            visibility: Visibility::OwnResource,
        },
        None => Alias::Missing { supplied },
    }
}

/// `teams/mine` stands for Team B, and `widgets/latest` for a moving row.
fn mine() -> Alias {
    alias("companies/A/teams/mine", Some(TEAM))
}

fn run(server: &Server, rpc: &str, body: Vec<u8>, aliases: &[Alias]) -> Result<Step, Box<Status>> {
    server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize_with_aliases(call(rpc, body).as_call(), aliases))
        .map_err(Box::new)
}

fn refused(server: &Server, rpc: &str, body: Vec<u8>, aliases: &[Alias]) -> Option<Code> {
    run(server, rpc, body, aliases)
        .err()
        .map(|status| status.code())
}

fn indexed(policy: Policy) -> Server {
    indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed)
}

#[test]
fn an_alias_prefix_resolves_before_policy() {
    let mut policy = viewer_policy(Name::root());
    policy.assign_subject("alice", forbid(nm(WIDGET), vec![operation_selector("get")]));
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
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(status.resource().as_bytes(), child.as_bytes());

    let sibling = "companies/A/teams/mine/widgets/w2";
    let Ok(Step::Pending(read)) = run(
        &server,
        SUITE_GET,
        bytes_field(1, sibling.as_bytes()),
        &[mine()],
    ) else {
        panic!("the sibling is allowed")
    };
    assert!(*row_demand(&read).target() == nm("companies/A/teams/B/widgets/w2"));
}

#[test]
fn prefixes_resolve_from_the_outside_in() {
    let server = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    let aliases = [
        mine(),
        alias("companies/A/teams/B/widgets/latest", Some(WIDGET)),
    ];
    let supplied = "companies/A/teams/mine/widgets/latest";
    let Ok(Step::Pending(read)) = run(
        &server,
        SUITE_GET,
        bytes_field(1, supplied.as_bytes()),
        &aliases,
    ) else {
        panic!("both steps resolve")
    };
    assert!(*row_demand(&read).target() == nm(WIDGET));
}

/// The host may list a prefix in either spelling. If it lists both, one
/// lookup has to decide, whatever the other says.
#[test]
fn the_first_entry_for_a_prefix_counts_and_its_target_is_final() {
    let server = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    let read = |aliases: &[Alias]| {
        let supplied = b"companies/A/teams/mine/widgets/latest";
        match run(&server, SUITE_GET, bytes_field(1, supplied), aliases) {
            Ok(Step::Pending(read)) => text(row_demand(&read).target().as_str()),
            _ => panic!("the caller reads all of Team B"),
        }
    };
    let second = "companies/A/teams/B/widgets/w2";
    let written = || alias("companies/A/teams/mine/widgets/latest", Some(WIDGET));
    let canonical = || alias("companies/A/teams/B/widgets/latest", Some(second));
    assert_eq!(read(&[mine(), written(), canonical()]), WIDGET);
    assert_eq!(read(&[mine(), canonical(), written()]), second);
    assert_eq!(read(&[canonical(), written(), mine()]), second);

    // No entry applies to a target, or to a name that is not in the request.
    let chained = alias(WIDGET, Some(second));
    let elsewhere = alias("companies/A/teams/D", None);
    assert_eq!(read(&[mine(), written(), chained, elsewhere]), WIDGET);
}

#[test]
fn a_miss_is_reported_only_to_a_caller_who_could_see_every_candidate() {
    let latest = || [alias("companies/A/teams/B/widgets/latest", None)];
    let body = || bytes_field(1, b"companies/A/teams/B/widgets/latest");
    let get = |policy: Policy| refused(&indexed(policy), SUITE_GET, body(), &latest());

    assert_eq!(get(viewer_policy(nm(TEAM))), Some(Code::NotFound));
    assert_eq!(get(Policy::new()), Some(Code::PermissionDenied));

    // One hidden candidate is enough to withhold the absence. A stored rule
    // like this would need a boundary, so it comes with the request (§3.6).
    let mut partial = Policy::new();
    partial.assign_subject("alice", permit(nm(TEAM), vec![operation_selector("get")]));
    let mut barred_from_one = caller();
    barred_from_one =
        barred_from_one.with_grants(authz::server::ResolvedGrants::Supplement(vec![forbid(
            nm(WIDGET),
            vec![operation_selector("get")],
        )]));
    assert_eq!(
        indexed(partial)
            .pin(&barred_from_one, "r1").and_then(|pin| pin.authorize_with_aliases(call(SUITE_GET, body()).as_call(), &latest()))
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied)
    );

    // Listing the parent shows which children exist, whatever Get would say.
    let mut lister = viewer_policy(nm(TEAM));
    lister.assign_subject("alice", forbid(nm(WIDGET), vec![operation_selector("get")]));
    assert_eq!(get(lister), Some(Code::NotFound));

    // A forbid over every candidate decides the request without a lookup.
    let mut barred = viewer_policy(nm(TEAM));
    barred.assign_subject("alice", forbid(nm(TEAM), vec![operation_selector("get")]));
    assert_eq!(get(barred), Some(Code::PermissionDenied));
}

#[test]
fn a_filtered_search_reports_a_missing_parent_like_any_other_read() {
    let gone = || [alias("companies/A/teams/gone", None)];
    let search = |policy: Policy| {
        refused(
            &indexed(policy),
            SUITE_SEARCH,
            bytes_field(1, b"companies/A/teams/gone"),
            &gone(),
        )
    };
    let only = |scope: Name| {
        let mut policy = Policy::new();
        policy.assign_subject("alice", permit(scope, vec![operation_selector("search")]));
        policy
    };

    // The item filter hides rows. A caller who may search every candidate
    // parent has the permission, so the parent's absence is plain (AIP-193).
    assert_eq!(search(only(nm("companies/A"))), Some(Code::NotFound));

    // Searching one team proves nothing about the others.
    assert_eq!(search(only(nm(TEAM))), Some(Code::PermissionDenied));
    assert_eq!(search(Policy::new()), Some(Code::PermissionDenied));

    let mut barred = only(nm("companies/A"));
    barred.assign_subject(
        "alice",
        forbid(nm("companies/A"), vec![operation_selector("search")]),
    );
    assert_eq!(search(barred), Some(Code::PermissionDenied));
}

#[test]
fn a_miss_does_not_reveal_whether_a_private_rule_exists() {
    let latest = [alias("companies/A/teams/B/widgets/latest", None)];
    let open = || {
        let mut policy = Policy::new();
        policy.assign_subject("alice", permit(nm(TEAM), vec![operation_selector("get")]));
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
    rule = rule.private();
    hidden.assign_subject("alice", rule);
    let body = || bytes_field(1, b"companies/A/teams/B/widgets/latest");
    for policy in [open(), hidden] {
        assert_eq!(
            refused(&indexed(policy), SUITE_GET, body(), &latest),
            Some(Code::PermissionDenied)
        );
    }
}

/// §4.3: rules that settle the invoked key at every candidate decide a miss as
/// they decide a match. At or below the key's boundary that includes private
/// ones, which every concrete call there already obeys (§3.6).
#[test]
fn a_private_rule_at_its_boundary_settles_a_miss_as_it_settles_a_match() {
    let latest = [alias("companies/A/teams/B/widgets/latest", None)];
    let body = |name: &str| bytes_field(1, name.as_bytes());
    let policy = |rule: Grant, visible: &[&str]| {
        let mut policy = Policy::new();
        policy.boundaries.push(Boundary {
            key: text("widgets.get"),
            level: pattern(&["companies", "{company}", "teams", "{team}"]),
        });
        let selectors = visible.iter().map(|name| operation_selector(name));
        policy.assign_subject("alice", permit(nm(TEAM), selectors.collect()));
        policy.assign_subject("alice", rule.private());
        indexed(policy)
    };
    let get = || vec![operation_selector("get")];
    let absent = "companies/A/teams/B/widgets/latest";

    let barred = policy(forbid(nm(TEAM), get()), &["get", "list"]);
    assert_eq!(
        refused(&barred, SUITE_GET, body(WIDGET), &[]),
        Some(Code::PermissionDenied)
    );
    assert_eq!(
        refused(&barred, SUITE_GET, body(absent), &latest),
        Some(Code::PermissionDenied)
    );

    let granted = policy(permit(nm(TEAM), get()), &["update"]);
    assert_eq!(refused(&granted, SUITE_GET, body(WIDGET), &[]), None);
    assert_eq!(
        refused(&granted, SUITE_GET, body(absent), &latest),
        Some(Code::NotFound)
    );
}

#[test]
fn an_upsert_through_an_alias_names_only_the_update() {
    let mut policy = Policy::new();
    policy.assign_subject(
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
    assert_eq!(status.permission().as_bytes(), b"widgets.update");
    assert_eq!(status.resource().as_bytes(), supplied.as_bytes());

    // Written directly, the denial names the derived parent and its key.
    let status = run(
        &server,
        SUITE_UPDATE,
        update_body(WIDGET, &[], None, true),
        &[],
    )
    .err()
    .expect("create is missing");
    assert_eq!(status.permission().as_bytes(), b"widgets.create");
    assert_eq!(status.resource().as_bytes(), TEAM.as_bytes());
}

/// §3.4: an anchor is answered under its canonical name, and only when the
/// caller may see what each prefix led to. One visible step hides nothing.
#[test]
fn an_anchor_below_an_alias_is_canonical_and_needs_every_step_visible() {
    let server = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    let ask = |supplied: &str, [team, widget]: [Visibility; 2]| {
        let led = |supplied, target, visibility| Alias::Resolved {
            supplied: nm(supplied),
            target: nm(target),
            visibility,
        };
        let contexts = server
            .pin(&caller(), "r1")
            .unwrap()
            .query_with_aliases(
                &query_for(&[supplied], Profile::GrantShaped),
                &snapshot_current("v1:auth:1:1", 100),
                &[
                    led("companies/A/teams/mine", TEAM, team),
                    led("companies/A/teams/B/widgets/latest", WIDGET, widget),
                ],
            )
            .expect("the query is valid")
            .into_parts()
            .0
            .contexts;
        contexts.first().map(|context| {
            assert_eq!(context.requested_anchors[0].as_str(), supplied);
            context.anchor.as_str().to_owned()
        })
    };
    let below = "companies/A/teams/mine/widgets/w1";
    let nested = "companies/A/teams/mine/widgets/latest";
    let shown = [Visibility::OwnResource, Visibility::Readable];
    for team in shown {
        assert_eq!(
            ask(below, [team, Visibility::Hidden]).as_deref(),
            Some(WIDGET)
        );
        for widget in shown {
            assert_eq!(ask(nested, [team, widget]).as_deref(), Some(WIDGET));
        }
        assert_eq!(ask(nested, [team, Visibility::Hidden]), None);
        assert_eq!(ask(nested, [Visibility::Hidden, team]), None);
        assert_eq!(ask(below, [Visibility::Hidden, team]), None);
    }
    assert_eq!(ask(nested, [Visibility::Hidden; 2]), None);
}

#[test]
fn a_conditional_rule_its_subject_cannot_name_shows_nowhere() {
    let updater = || {
        let mut policy = Policy::new();
        policy.assign_subject(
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
        rule = rule.when("suspended").unwrap();
        rule
    };
    // A policy write refuses the rule: its condition would reveal it (§3.6).
    let mut stored = updater();
    stored.assign_subject("alice", suspended());
    assert_eq!(
        authz::store::Store::new(
            suite_catalog(),
            stored,
            Projection::Indexed {
                maximum: Profile::ScopedClaims,
                descendant_budget: None,
            }
        )
        .and_then(|store| Server::register(store, Handlers::none(), ErrorPolicy::FailClosed))
        .err(),
        Some(PolicyError::InvalidPrivacy)
    );
    // One that comes with the request is withheld instead.
    let answer = |hidden: bool| {
        let mut caller = caller();
        if hidden {
            caller =
                caller.with_grants(authz::server::ResolvedGrants::Supplement(vec![suspended()]));
        }
        let output = indexed(updater())
            .query_permission_contexts(
                &caller,
                &query_for(&["companies/A/teams/B/widgets/w1"], Profile::ScopedClaims),
                &snapshot_current("v1:auth:1:1", 100),
            )
            .expect("the query is valid");
        assert_eq!(output.alerts().len(), usize::from(hidden));
        let response = output.into_parts().0;
        let _ = response.encode_protobuf();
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
fn operator_diagnostics_survive_both_stages_but_are_not_wire_data() {
    let mut actor = caller();
    let mut hidden = forbid(nm("companies/A/teams/C"), vec![operation_selector("get")]);
    hidden = hidden.when("suspended").unwrap();
    actor = actor.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        hidden.clone(),
    ]));
    let server = indexed(viewer_policy(nm(TEAM)));
    let check = |alerts: &[authz::policy::Alert]| {
        assert_eq!(alerts.len(), 1);
        assert_eq!(alerts[0].key(), "widgets.get");
        assert_eq!(alerts[0].scope().as_str(), "companies/A/teams/C");
    };
    let query = |actor: &authz::server::Caller| {
        server.query_permission_contexts(
            actor,
            &query_for(&[TEAM], Profile::GrantShaped),
            &snapshot_current("v1:auth:1:1", 100),
        )
    };
    let output = query(&actor).unwrap();
    check(output.alerts());
    let control = query(&caller()).unwrap();
    assert!(control.alerts().is_empty());
    assert_eq!(
        output.response().encode_protobuf(),
        control.response().encode_protobuf()
    );

    let get = |actor: &authz::server::Caller, target| {
        server
            .pin(actor, "r1")
            .and_then(|pin| pin.authorize(call(SUITE_GET, bytes_field(1, target)).as_call()))
    };
    let denial = get(&actor, OTHER.as_bytes()).err().unwrap();
    check(denial.alerts());
    assert!(denial.wire_eq(&get(&caller(), OTHER.as_bytes()).err().unwrap()));
    for row in [member(), authz::server::Presence::Absent] {
        let step = get(&actor, WIDGET.as_bytes()).unwrap();
        check(step.alerts());
        let Step::Pending(read) = step else {
            panic!("expected a read")
        };
        check(read.alerts());
        match read.resume(authz::server::Evidence::Row(observation(
            &nm(WIDGET),
            "r1",
            row,
        ))) {
            Ok(outcome) => check(outcome.alerts()),
            Err(status) => {
                assert_eq!(status.code(), Code::NotFound);
                check(status.alerts());
            }
        }
    }
    actor = actor.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        hidden,
        permit(nm("undeclared/x"), vec![read_selector()]),
    ]));
    let fault = query(&actor).err().unwrap();
    check(&fault.alerts);
    assert_eq!(fault.kind, authz::context::ContextError::Fault);
    check(get(&actor, WIDGET.as_bytes()).err().unwrap().alerts());
}

#[test]
fn in_place_hints_preserve_the_parent_but_cannot_repair_an_unmatched_path() {
    use authz::client::{AliasHint, Offer, Verdict};
    let mut policy = viewer_policy(Name::root());
    policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("update")]),
    );
    let client = client_with_root_snapshot(&indexed(policy));
    let advice = client.at(ts(1_000, 0));
    let latest = "companies/A/teams/B/widgets/latest";
    assert!(matches!(
        advice.offer_with_aliases(
            call(SUITE_UPDATE, update_body(latest, &[], None, true)).as_call(),
            &Ceiling::Unrestricted,
            &[AliasHint::InPlace(nm(latest))],
        ),
        Ok(Offer::Atomic(Verdict::DenyPolicy))
    ));
    let path = "companies/A/teams/mine/gadgets/w1";
    assert!(matches!(
        advice.offer_with_aliases(
            call(SUITE_GET, bytes_field(1, path.as_bytes())).as_call(),
            &Ceiling::Unrestricted,
            &[AliasHint::InPlace(nm("companies/A/teams/mine"))],
        ),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
}

#[test]
fn a_client_never_advises_an_unresolved_alias_from_its_spelling() {
    use authz::client::{AliasHint, Offer, Verdict};
    let latest = [AliasHint::InPlace(nm("companies/A/teams/B/widgets/latest"))];
    let request = call(
        SUITE_GET,
        bytes_field(1, b"companies/A/teams/B/widgets/latest"),
    );
    let advise = |policy: Policy| {
        let client = client_with_root_snapshot(&indexed(policy));
        client
            .at(ts(1_000, 0))
            .offer_with_aliases(request.as_call(), &Ceiling::Unrestricted, &latest)
            .ok()
    };
    assert!(matches!(
        advise(viewer_policy(Name::root())),
        Some(Offer::Atomic(Verdict::Allow))
    ));
    let mut partial = viewer_policy(Name::root());
    partial.assign_subject("alice", forbid(nm(WIDGET), vec![operation_selector("get")]));
    assert!(matches!(
        advise(partial),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));

    // Even a root allow cannot justify guessing the range.
    let client = client_with_root_snapshot(&indexed(viewer_policy(Name::root())));
    let unknown = [AliasHint::Unknown(nm("companies/A/teams/B/widgets/latest"))];
    assert!(matches!(
        client.at(ts(1_000, 0)).offer_with_aliases(
            request.as_call(),
            &Ceiling::Unrestricted,
            &unknown
        ),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));

    // Both IDs must widen: a forbid on w1 under a different team matters.
    let mut policy = viewer_policy(Name::root());
    policy.assign_subject(
        "alice",
        forbid(
            nm("companies/A/teams/C/widgets/w1"),
            vec![operation_selector("get")],
        ),
    );
    let client = client_with_root_snapshot(&indexed(policy));
    let both = [
        AliasHint::InPlace(nm("companies/A/teams/mine")),
        AliasHint::InPlace(nm("companies/A/teams/mine/widgets/latest")),
    ];
    assert!(matches!(
        client.at(ts(1_000, 0)).offer_with_aliases(
            call(
                SUITE_GET,
                bytes_field(1, b"companies/A/teams/mine/widgets/latest")
            )
            .as_call(),
            &Ceiling::Unrestricted,
            &both
        ),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
}

/// An application can keep one list of hints for all of its calls.
#[test]
fn a_hint_says_nothing_about_another_name() {
    use authz::client::{AliasHint, Offer, Verdict};
    let mut policy = viewer_policy(Name::root());
    let other = "companies/A/teams/B/widgets/w2";
    policy.assign_subject("alice", forbid(nm(other), vec![operation_selector("get")]));
    let client = client_with_root_snapshot(&indexed(policy));
    let latest = || nm("companies/A/teams/B/widgets/latest");
    let resolved = AliasHint::Resolved {
        supplied: latest(),
        target: nm(other),
    };
    for (hint, own) in [
        (AliasHint::Unknown(latest()), Verdict::Unloaded),
        (AliasHint::InPlace(latest()), Verdict::Unloaded),
        (resolved, Verdict::DenyPolicy),
    ] {
        let hints = [hint];
        for (name, expected) in [(latest(), own), (nm(WIDGET), Verdict::Allow)] {
            let request = call(SUITE_GET, bytes_field(1, name.as_str().as_bytes()));
            let offer = client.at(ts(1_000, 0)).offer_with_aliases(
                request.as_call(),
                &Ceiling::Unrestricted,
                &hints,
            );
            let Ok(Offer::Atomic(verdict)) = offer else {
                panic!("a Get is one check");
            };
            assert_eq!(verdict, expected, "{name}");
        }
    }
}

/// A client holding the server's own root snapshot.
fn client_with_root_snapshot(server: &Server) -> authz::client::Client {
    let mut client = client_for(suite_catalog(), authz::client::Retention::Multi);
    let (query, ticket) = client
        .dispatch(vec![Name::root()], Profile::ScopedClaims)
        .expect("dispatch");
    let response = server
        .query_permission_contexts(&caller(), &query, &snapshot_current("v1:auth:1:1", 2_000))
        .expect("root snapshot")
        .into_parts()
        .0;
    assert!(client.receive(ticket, &response, ts(1_000, 0)).accepted());
    client
}
