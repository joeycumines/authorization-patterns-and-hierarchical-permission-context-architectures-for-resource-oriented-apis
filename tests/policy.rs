use authz::client::{Client, Offer, Retention, Verdict};
use authz::context::{Profile, Projection, Response, Snapshot};
use authz::descriptor::{AccessClass, Catalog};
use authz::freshness::{Source, Timestamp};
use authz::policy::{Boundary, Policy, Role, VisibleParent};
use authz::policy::{
    Ceiling, ErrorPolicy, Facts, Fault, Grant, Limit, PolicyError, ResourceType, Selection,
    Selector, SelectorIssue,
};
use authz::request::{EncodedCall, Encoding};
use authz::server::{Caller, Code, Effect, Handlers, Observation, Pending, Presence, Server, Step};
use authz::store::Store;
use authz::{Name, Pattern};

const API: &[u8] = include_bytes!("fixtures/get.pb");
const WIDGETS: &[u8] = include_bytes!("fixtures/widgets.pb");
const SERVICE: &str = "widgets.v1.WidgetService";
const GET: &str = "widgets.v1.WidgetService/GetWidget";
const LIST: &str = "widgets.v1.WidgetService/ListWidgets";
const TYPE: &str = "widgets.example/Widget";
const TEAM: &str = "companies/A/teams/B";
const CHILD: &str = "companies/A/teams/B/widgets/w1";
const OTHER: &str = "companies/A/teams/B2/widgets/w1";

fn name(value: &str) -> Name {
    Name::parse(value).unwrap()
}

fn call(rpc: &str, target: &str) -> EncodedCall {
    // GetWidgetRequest.name and ListWidgetsRequest.parent are both field 1.
    assert!(target.len() < 128);
    let mut body = vec![10, target.len() as u8];
    body.extend_from_slice(target.as_bytes());
    EncodedCall {
        rpc: (rpc).into(),
        encoding: Encoding::Protobuf,
        body,
    }
}

fn alice() -> Caller {
    Caller::new(authz::server::CallerIdentity {
        subject: "alice",
        subject_context_id: "alice/session-1",
    })
    .unwrap()
}

fn viewer(scope: Name) -> Policy {
    let mut policy = Policy::new();
    policy.roles.push(Role::new(
        "viewer",
        vec![Selector::class(TYPE, AccessClass::Read)],
    ));
    policy.assign_subject(
        "alice",
        Grant::permit(scope, Selection::Roles(vec!["viewer".into()])),
    );
    policy
}

fn read(server: &Server) -> Pending {
    let proceed = server
        .pin(&alice(), "r1")
        .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
        .unwrap();
    let Step::Pending(read) = proceed else {
        panic!("A Get cannot serve a row without checking membership");
    };
    read
}

fn observation(row: Presence) -> Observation {
    Observation {
        name: name(CHILD),
        revision: "r1".into(),
        row,
    }
}

#[test]
fn one_role_covers_exactly_its_scope() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(name(TEAM)),
    )
    .unwrap();
    let load = read(&server);
    assert!(row_demand(&load).target() == &name(CHILD));
    assert_eq!(load.subject_context().as_bytes(), b"alice/session-1");
    assert_eq!(load.revision().as_bytes(), b"r1");
    assert!(row_demand(&load).predicates().is_empty());
    assert!(row_demand(&load).evaluations().is_empty());
    let done = load
        .resume(authz::server::Evidence::Row(observation(Presence::Member(
            Facts::unknown(),
        ))))
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(done.effects(), [Effect::Read(n)] if *n == name(CHILD)));
    assert!(done.failed_requests().is_empty());

    let status = server
        .pin(&alice(), "r1")
        .and_then(|pin| pin.authorize(call(GET, OTHER).as_call()))
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(status.domain().as_bytes(), b"widgets.example");
    assert_eq!(status.reason().as_bytes(), b"PERMISSION_DENIED");
    assert_eq!(status.permission().as_bytes(), b"widgets.get");
    assert_eq!(status.resource().as_bytes(), OTHER.as_bytes());
    assert_eq!(status.message().as_bytes(), b"Permission 'widgets.get' denied on resource 'companies/A/teams/B2/widgets/w1' (or it might not exist).");
    assert!(
        server
            .pin(
                &Caller::new(authz::server::CallerIdentity {
                    subject: "bob",
                    subject_context_id: "b"
                })
                .unwrap(),
                "r1"
            )
            .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
            .is_err()
    );
    let root = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(Name::root()),
    )
    .unwrap();
    assert!(
        root.pin(&alice(), "r1")
            .and_then(|pin| pin.authorize(call(GET, OTHER).as_call()))
            .is_ok()
    );
}

#[test]
fn only_top_level_name_occurrences_bind_get() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(name(TEAM)),
    )
    .unwrap();
    fn field(value: &str) -> Vec<u8> {
        let mut out = vec![10, value.len() as u8];
        out.extend_from_slice(value.as_bytes());
        out
    }
    let invoke = |body: Vec<u8>| {
        server.pin(&alice(), "r1").and_then(|pin| {
            pin.authorize(
                EncodedCall {
                    rpc: (GET).into(),
                    encoding: Encoding::Protobuf,
                    body,
                }
                .as_call(),
            )
        })
    };
    // Unknown group 2 has a field 1 of its own. A flat scan would let that
    // occurrence replace the name on the request itself.
    let nested = |s: &str| [vec![19], field(s), vec![20]].concat();
    let gate = invoke([field(CHILD), nested(OTHER), vec![8, 1]].concat()).unwrap();
    let Step::Pending(demand) = gate else {
        panic!("Get requires a read")
    };
    assert!(row_demand(&demand).target() == &name(CHILD));
    for body in [
        nested(CHILD),
        [field(OTHER), nested(CHILD)].concat(),
        [field(CHILD), field(OTHER)].concat(),
        [field(CHILD), vec![19, 28]].concat(),
        [field(CHILD), vec![19, 10, 3, 20]].concat(),
        [vec![10, 1, 255], field(CHILD)].concat(),
    ] {
        assert_eq!(invoke(body).err().unwrap().code(), Code::PermissionDenied);
    }
}

#[test]
fn an_earlier_proceed_is_not_an_observation() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(name(TEAM)),
    )
    .unwrap();
    for row in [Presence::Absent, Presence::NonMember] {
        let status = read(&server)
            .resume(authz::server::Evidence::Row(observation(row)))
            .err()
            .unwrap();
        assert_eq!(status.code(), Code::NotFound);
        assert!(status.resource().is_empty());
    }
    let mut response = observation(Presence::Member(Facts::unknown()));
    response.revision = "r2".into();
    assert_eq!(
        read(&server)
            .resume(authz::server::Evidence::Row(response))
            .err()
            .unwrap()
            .code(),
        Code::ServerFault
    );
    let mut response = observation(Presence::Member(Facts::unknown()));
    response.name = name(OTHER);
    assert_eq!(
        read(&server)
            .resume(authz::server::Evidence::Row(response))
            .err()
            .unwrap()
            .code(),
        Code::ServerFault
    );
}

#[test]
fn refuse_before_a_read_even_under_a_root_grant() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(Name::root()),
    )
    .unwrap();
    let cases = [
        call(GET, "companies/A/teams/../widgets/w1"),
        call(GET, "companies/A/teams/B/widgets/%2F"),
        call(GET, "companies/A/teams/-/widgets/w1"),
        call(GET, TEAM),
        call(GET, ""),
        call(LIST, TEAM),
        EncodedCall {
            rpc: (GET).into(),
            encoding: Encoding::Protobuf,
            body: vec![10, 5, 1],
        },
        EncodedCall {
            rpc: (GET).into(),
            encoding: Encoding::Protobuf,
            body: vec![10, 1, 0xff],
        },
    ];
    for request in cases {
        let refusal = server
            .pin(&alice(), "r1")
            .and_then(|pin| pin.authorize(request.as_call()))
            .err()
            .unwrap();
        assert_eq!(refusal.code(), Code::PermissionDenied);
    }
    let mut caller = alice();
    caller = caller.with_ceiling(Ceiling::Restricted(vec![]));
    let status = server
        .pin(&caller, "r1")
        .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
}

fn deny_get() -> Grant {
    Grant::forbid(
        name(TEAM),
        Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
    )
}

/// The service has no Get or List for teams, so the deployment says who may
/// name one (§3.6).
fn team_visible_to_alice() -> VisibleParent {
    VisibleParent {
        subject: String::from("alice"),
        scope: name(TEAM),
    }
}

fn widget_level() -> Pattern {
    Pattern::parse("companies/{company}/teams/{team}/widgets/{widget}").unwrap()
}

#[test]
fn a_forbid_that_hides_its_own_scope_needs_a_boundary() {
    // Alice can name a widget only by reading it, and this rule stops that.
    let policy = |level: Option<Pattern>, may_error: bool| {
        let mut policy = viewer(Name::root());
        let mut forbid = Grant::forbid(
            name(CHILD),
            Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
        );
        if may_error {
            forbid = forbid.fallible();
        }
        policy.assign_subject("alice", forbid);
        if let Some(level) = level {
            policy.boundaries.push(Boundary {
                key: String::from("widgets.get"),
                level,
            });
        }
        policy
    };
    let register = |policy| {
        authz::store::Store::new(
            Catalog::interpret(API, SERVICE).unwrap(),
            policy,
            Projection::Indexed {
                maximum: Profile::GrantShaped,
                descendant_budget: None,
            },
        )
        .and_then(|store| Server::register(store, Handlers::none(), ErrorPolicy::FailClosed))
        .err()
    };
    assert_eq!(
        register(policy(None, false)),
        Some(PolicyError::InvalidPrivacy)
    );
    assert_eq!(register(policy(Some(widget_level()), false)), None);
    // A rule that can fail would show itself, so no boundary admits it.
    assert_eq!(
        register(policy(Some(widget_level()), true)),
        Some(PolicyError::InvalidPrivacy)
    );
}

#[test]
fn a_foreign_limit_is_not_an_undeclared_selector() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(Name::root()),
    )
    .unwrap();
    let limit = |name: &str| Limit {
        resource: ResourceType::Exact(String::from(name)),
        class: AccessClass::Read,
    };
    let get = call(GET, CHILD);
    let mut actor = alice();
    for name in ["b.io/Widget", "b.io/service", "b.io/Service"] {
        actor = actor.with_ceiling(Ceiling::Restricted(vec![limit(name)]));
        let refusal = server
            .pin(&actor, "r1")
            .and_then(|pin| pin.authorize(get.as_call()))
            .err()
            .unwrap();
        assert_eq!(refusal.code(), Code::PermissionDenied);
        actor = actor.with_ceiling(Ceiling::Restricted(vec![limit(name), limit(TYPE)]));
        assert!(
            server
                .pin(&actor, "r1")
                .and_then(|pin| pin.authorize(get.as_call()))
                .is_ok()
        );
    }
    for name in ["Widget", "b.io/", "b.io/widget", "B.io/K", "a-/X", "a/P/Q"] {
        actor = actor.with_ceiling(Ceiling::Restricted(vec![limit(TYPE), limit(name)]));
        let refusal = server
            .pin(&actor, "r1")
            .and_then(|pin| pin.authorize(get.as_call()))
            .err()
            .unwrap();
        assert_eq!(refusal.code(), Code::ServerFault);
    }
    actor = actor.with_ceiling(Ceiling::Unrestricted);
    actor = actor.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        Grant::permit(
            Name::root(),
            Selection::Selectors(vec![Selector::class("b.io/Widget", AccessClass::Read)]),
        ),
    ]));
    let refusal = server
        .pin(&actor, "r1")
        .and_then(|pin| pin.authorize(get.as_call()))
        .err()
        .unwrap();
    assert_eq!(refusal.code(), Code::ServerFault);
}

fn indexed(policy: Policy, errors: ErrorPolicy) -> Server {
    authz::store::Store::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        policy,
        Projection::Indexed {
            maximum: Profile::GrantShaped,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, Handlers::none(), errors))
    .unwrap()
}

#[test]
fn a_late_forbid_blocks_a_root_permit_and_cannot_enter_direct_mode() {
    let policy = || {
        let mut grants = viewer(Name::root());
        grants.visible_parents.push(team_visible_to_alice());
        grants.assign_subject("alice", deny_get());
        grants
    };
    assert_eq!(
        Server::new(Catalog::interpret(API, SERVICE).unwrap(), policy()).err(),
        Some(PolicyError::NotAdditive)
    );
    for errors in [ErrorPolicy::SkipErrors, ErrorPolicy::FailClosed] {
        let server = indexed(policy(), errors);
        let status = server
            .pin(&alice(), "r1")
            .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
            .err()
            .unwrap();
        assert_eq!(status.code(), Code::PermissionDenied);
    }
}

#[test]
fn only_a_reported_failure_can_be_skipped() {
    let policy = || {
        let mut grants = viewer(Name::root());
        let mut forbid = deny_get();
        forbid = forbid.fallible();
        grants.visible_parents.push(team_visible_to_alice());
        grants.assign_subject("alice", forbid);
        grants
    };
    let strict = indexed(policy(), ErrorPolicy::FailClosed);
    assert!(
        strict
            .pin(&alice(), "r1")
            .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
            .is_err()
    );
    let skip = indexed(policy(), ErrorPolicy::SkipErrors);
    for fault in [None, Some(Fault::Succeeded), Some(Fault::Failed)] {
        let proceed = skip
            .pin(&alice(), "r1")
            .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
            .unwrap();
        let Step::Pending(load) = proceed else {
            panic!("missing pending check")
        };
        assert_eq!(row_demand(&load).evaluations().len(), 1);
        let mut facts = Facts::unknown();
        if let Some(outcome) = fault {
            facts.evaluation_result(&row_demand(&load).evaluations()[0], outcome);
        }
        let result = load.resume(authz::server::Evidence::Row(observation(Presence::Member(
            facts,
        ))));
        assert_eq!(result.is_ok(), fault == Some(Fault::Failed));
    }
}

#[test]
fn review_the_list_annotation_before_deployment() {
    let get = Catalog::interpret(API, SERVICE).unwrap();
    let with_list = Catalog::interpret(WIDGETS, SERVICE).unwrap();
    let mut roles = viewer(Name::root()).roles;
    roles.push(Role::new("fixed", vec![Selector::operation(TYPE, "get")]));
    roles.push(Role::new(
        "preview",
        vec![
            Selector::operation(TYPE, "get"),
            Selector::operation(TYPE, "list"),
            Selector::operation(TYPE, "retired"),
        ],
    ));
    roles.push(Role::new(
        "unusable",
        vec![
            Selector::class(TYPE, AccessClass::Read),
            Selector::class("other.example/Widget", AccessClass::Read),
        ],
    ));
    roles.push(Role::new("empty", vec![]));
    let diff = with_list.capability_diff(Some(&get), &roles);
    assert!(diff.effects.is_empty());
    assert_eq!(diff.roles.len(), 5);
    assert!(diff.roles.iter().all(|r| r.lost.is_empty()));
    let viewer = &diff.roles[0];
    assert_eq!(viewer.role.as_bytes(), b"viewer");
    assert!(matches!(&*viewer.gained, [key] if key.as_bytes() == b"widgets.list"));
    assert!(viewer.issues.is_empty());
    assert!(diff.roles[1].gained.is_empty());
    assert!(matches!(&*diff.roles[2].gained, [key] if key.as_bytes() == b"widgets.list"));
    assert!(matches!(
        &*diff.roles[2].issues,
        [SelectorIssue::Invalid {
            index: 2,
            reason: PolicyError::InvalidOperation
        }]
    ));
    assert!(diff.roles[3].gained.is_empty());
    assert!(matches!(
        &*diff.roles[3].issues,
        [SelectorIssue::Invalid {
            index: 1,
            reason: PolicyError::InvalidResourceType
        }]
    ));
    assert!(matches!(
        &*diff.roles[4].issues,
        [SelectorIssue::EmptySelection]
    ));
    let rollback = get.capability_diff(Some(&with_list), &roles);
    assert!(matches!(&*rollback.roles[0].lost, [key] if key.as_bytes() == b"widgets.list"));
    assert_eq!(rollback.roles[2].issues.len(), 2);
    assert_eq!(
        get.validate_selectors(&roles[2].selectors),
        Err(PolicyError::InvalidOperation)
    );
}

#[test]
fn one_annotation_extends_the_existing_role() {
    let server = Server::new(
        Catalog::interpret(WIDGETS, SERVICE).unwrap(),
        viewer(name(TEAM)),
    )
    .unwrap();
    let gate = server
        .pin(&alice(), "r1")
        .and_then(|pin| pin.authorize(call(LIST, TEAM).as_call()))
        .unwrap();
    let Step::Ready(outcome) = gate else {
        panic!("List is uniform")
    };
    assert!(matches!(outcome.effects(), [Effect::List(n)] if *n == name(TEAM)));
    assert!(
        server
            .pin(&alice(), "r1")
            .and_then(|pin| pin.authorize(call(LIST, "companies/A/teams/-").as_call()))
            .is_err()
    );

    let mut caller = alice();
    caller = caller.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        Grant::permit(
            Name::root(),
            Selection::Selectors(vec![Selector::operation(TYPE, "futureMethod")]),
        ),
    ]));
    assert!(
        server
            .pin(&caller, "r1")
            .and_then(|pin| pin.authorize(call(GET, OTHER).as_call()))
            .is_err()
    );
    caller = caller.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        Grant::permit(Name::root(), Selection::Roles(vec![String::from("viewer")])),
    ]));
    assert!(
        server
            .pin(&caller, "r1")
            .and_then(|pin| pin.authorize(call(LIST, "companies/A/teams/-").as_call()))
            .is_ok()
    );
}

#[test]
fn late_known_denial_short_circuits_before_any_row_read() {
    let policy = viewer(Name::root());
    let mut caller = alice();
    let conditional = Grant::permit(
        Name::root(),
        Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
    )
    .when("owner")
    .unwrap();
    caller = caller.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        conditional,
        deny_get(),
    ]));
    let server = indexed(policy, ErrorPolicy::FailClosed);
    let status = server
        .pin(&caller, "r1")
        .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
}

#[test]
fn exact_status_message_keeps_supplied_aliases_verbatim() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(name(TEAM)),
    )
    .unwrap();
    let supplied = "companies/A/teams/../widgets/w1";
    let status = server
        .pin(&alice(), "r1")
        .and_then(|pin| pin.authorize(call(GET, supplied).as_call()))
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(status.permission().as_bytes(), b"widgets.get");
    assert_eq!(status.resource().as_bytes(), supplied.as_bytes());
    assert_eq!(status.domain().as_bytes(), b"widgets.example");
    assert_eq!(status.reason().as_bytes(), b"PERMISSION_DENIED");
    assert_eq!(
        status.message().as_bytes(),
        format!(
            "Permission 'widgets.get' denied on resource '{supplied}' (or it might not exist)."
        )
        .as_bytes()
    );
}

#[test]
fn row_dependent_rules_request_facts_only_after_static_screening() {
    let mut policy = viewer(Name::root());
    let mut predicate_forbid = Grant::forbid(
        Name::root(),
        Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
    );
    predicate_forbid = predicate_forbid.when("owner").unwrap();
    policy.assign_subject("alice", predicate_forbid);
    let mut handlers = Handlers::none();
    handlers.predicates.push(String::from("owner"));
    let server = authz::store::Store::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        policy,
        Projection::Indexed {
            maximum: Profile::GrantShaped,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
    .unwrap();
    let gate = server
        .pin(&alice(), "r1")
        .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
        .unwrap();
    let Step::Pending(read) = gate else {
        panic!("predicate requires a read demand");
    };
    assert_eq!(row_demand(&read).predicates().len(), 1);
    assert_eq!(row_demand(&read).predicates()[0].as_bytes(), b"owner");
}

#[test]
fn unbindable_and_malformed_requests_never_emit_a_row_read() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(Name::root()),
    )
    .unwrap();
    for request in [
        EncodedCall {
            rpc: (GET).into(),
            encoding: Encoding::Protobuf,
            body: vec![10, 255],
        },
        EncodedCall {
            rpc: (GET).into(),
            encoding: Encoding::Protobuf,
            body: vec![10, 0],
        },
        call(GET, "companies/A/teams/B/widgets/-"),
        call(GET, "companies/A/teams/B/widgets/%2F"),
    ] {
        let status = server
            .pin(&alice(), "r1")
            .and_then(|pin| pin.authorize(request.as_call()))
            .err()
            .unwrap();
        assert_eq!(status.code(), Code::PermissionDenied);
    }
}

#[test]
fn status_codes_have_stable_reason_and_empty_resource() {
    let domain = String::from("widgets.example");
    for (code, reason) in [
        (Code::InvalidArgument, "INVALID_ARGUMENT"),
        (Code::NotFound, "NOT_FOUND"),
        (Code::AlreadyExists, "ALREADY_EXISTS"),
        (Code::FailedPrecondition, "FAILED_PRECONDITION"),
        (Code::Aborted, "ABORTED"),
        (Code::Unimplemented, "UNIMPLEMENTED"),
        (Code::Unavailable, "UNAVAILABLE"),
    ] {
        let status = match code {
            Code::InvalidArgument => authz::server::Status::invalid_argument(&domain),
            Code::NotFound => authz::server::Status::not_found(&domain),
            Code::AlreadyExists => authz::server::Status::already_exists(&domain),
            Code::FailedPrecondition => authz::server::Status::failed_precondition(&domain),
            Code::Aborted => authz::server::Status::aborted(&domain),
            Code::Unimplemented => authz::server::Status::unimplemented(&domain),
            Code::Unavailable => authz::server::Status::unavailable(&domain),
            _ => unreachable!(),
        };
        assert_eq!(status.code(), code);
        assert_eq!(status.reason().as_bytes(), reason.as_bytes());
        assert_eq!(status.domain().as_bytes(), domain.as_bytes());
        assert!(status.permission().is_empty());
        assert!(status.resource().is_empty());
        assert!(!status.message().is_empty());
    }
}

#[test]
fn alice_end_to_end_walkthrough_from_descriptors_to_revocation() {
    // 1. Descriptor interpretation, canonical ETag, and upgrade capability diff (§§3.7, 4.1, 4.6).
    let v1 = Catalog::interpret(API, SERVICE).unwrap();
    let v2 = Catalog::interpret(WIDGETS, SERVICE).unwrap();
    assert_ne!(
        authz::server::descriptor_etag(&v1).as_bytes(),
        authz::server::descriptor_etag(&v2).as_bytes()
    );
    let policy = viewer(name(TEAM));
    let diff = v2.capability_diff(Some(&v1), &policy.roles);
    assert_eq!(diff.roles.len(), 1);
    assert_eq!(diff.roles[0].gained.len(), 1);
    assert_eq!(diff.roles[0].gained[0].as_bytes(), b"widgets.list");
    assert!(diff.roles[0].lost.is_empty());

    // 2. Transactional policy store validation and revision monotonicity (§3.6).
    let mut store = Store::new(
        Catalog::interpret(WIDGETS, SERVICE).unwrap(),
        policy,
        Projection::Direct,
    )
    .unwrap();
    assert_eq!(store.revision(), 0);
    let rev1 = store.replace(viewer(name(TEAM))).unwrap();
    assert_eq!(rev1, 1);

    // 3. Server registration and enforcement for GetWidget and ListWidgets (§4.3).
    let server = authz::store::Store::new(
        Catalog::interpret(WIDGETS, SERVICE).unwrap(),
        viewer(name(TEAM)),
        Projection::Direct,
    )
    .and_then(|store| Server::register(store, Handlers::none(), ErrorPolicy::FailClosed))
    .unwrap();
    let get_read = read(&server);
    let get_out = get_read
        .resume(authz::server::Evidence::Row(observation(Presence::Member(
            Facts::unknown(),
        ))))
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(get_out.effects(), [Effect::Read(n)] if *n == name(CHILD)));

    let list_proceed = server
        .pin(&alice(), "r1")
        .and_then(|pin| pin.authorize(call(LIST, TEAM).as_call()))
        .unwrap();
    let Step::Ready(list_out) = list_proceed else {
        panic!("expected direct completion for ListWidgets on permitted parent");
    };
    assert!(matches!(list_out.effects(), [Effect::List(n)] if *n == name(TEAM)));

    // 4. Permission context projection + protobuf/ProtoJSON wire round-trip (§§3.5, 3.8).
    let mut client = Client::new(
        Catalog::interpret(WIDGETS, SERVICE).unwrap(),
        "session-1",
        Retention::Multi,
    )
    .unwrap();
    let (query, ticket) = client
        .dispatch(vec![name(TEAM)], Profile::GrantShaped)
        .expect("dispatch");
    let now = Timestamp::new(1_700_000_000, 0).unwrap();
    let exp = Timestamp::new(1_700_000_300, 0).unwrap();
    let snapshot = Snapshot {
        source: Source::current("v1:widgets:1:1").unwrap(),
        proof_expiry: exp,
        session_expiry: exp,
    };
    let resp = server
        .query_permission_contexts(&alice(), &query, &snapshot)
        .expect("query_permission_contexts")
        .into_parts()
        .0;
    assert_eq!(
        resp.stamp.descriptor_etag.as_bytes(),
        authz::server::descriptor_etag(&v2).as_bytes()
    );
    let pb = resp.encode_protobuf();
    let decoded_pb = Response::decode_protobuf(&pb).expect("decode pb");
    assert_eq!(
        decoded_pb.stamp.token.as_bytes(),
        resp.stamp.token.as_bytes()
    );
    let pj = resp.encode_protojson();
    let decoded_pj = Response::decode_protojson(&pj).expect("decode pj");
    assert_eq!(
        decoded_pj.stamp.token.as_bytes(),
        resp.stamp.token.as_bytes()
    );

    // 5. Advisory client receipt, offer evaluation, and allowed_keys (§4.4).
    let receipt = client.receive(ticket, &decoded_pb, now);
    assert!(receipt.accepted());
    let offer_ok = client
        .at(now)
        .offer(call(GET, CHILD).as_call(), &Ceiling::Unrestricted)
        .expect("offer_ok");
    assert!(matches!(offer_ok, Offer::Atomic(Verdict::Allow)));
    let offer_other = client
        .at(now)
        .offer(call(GET, OTHER).as_call(), &Ceiling::Unrestricted)
        .expect("offer_other");
    assert!(matches!(offer_other, Offer::Atomic(Verdict::Unloaded)));
    let keys = client.at(now).allowed_keys(&name(CHILD)).unwrap();
    assert!(keys.iter().any(|k| k.as_bytes() == b"widgets.get"));

    // 6. Revocation: empty grants deny on server; client evicts cached history while preserving floor.
    let mut revoked_policy = Policy::new();
    revoked_policy.roles.push(Role::new(
        "viewer",
        vec![Selector::class(TYPE, AccessClass::Read)],
    ));
    let rev2 = store.replace(revoked_policy).unwrap();
    assert_eq!(rev2, 2);
    let mut revoked_for_server = Policy::new();
    revoked_for_server.roles.push(Role::new(
        "viewer",
        vec![Selector::class(TYPE, AccessClass::Read)],
    ));
    let revoked_server = Server::new(v2, revoked_for_server).unwrap();
    let denied = revoked_server
        .pin(&alice(), "r2")
        .and_then(|pin| pin.authorize(call(GET, CHILD).as_call()))
        .err()
        .unwrap();
    assert_eq!(denied.code(), Code::PermissionDenied);

    client.invalidate();
    assert!(matches!(
        client
            .at(now)
            .offer(call(GET, CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));
    let (next_query, _next_ticket) = client
        .dispatch(vec![name(TEAM)], Profile::GrantShaped)
        .expect("post-denial dispatch");
    assert_eq!(
        next_query.floor.as_ref().map(|t| t.as_bytes()),
        Some(b"v1:widgets:1:1".as_slice())
    );
}

fn row_demand(pending: &authz::server::Pending) -> &authz::server::Demand {
    let authz::server::Obligation::Read(demand) = pending.obligation() else {
        panic!("expected a row demand")
    };
    demand
}
