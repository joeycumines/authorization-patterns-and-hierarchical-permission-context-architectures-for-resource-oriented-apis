#![allow(clippy::result_large_err)]

use authz::client::{Client, Offer, Retention, Verdict};
use authz::context::{
    Profile, Projection, Snapshot, decode_response_protobuf, decode_response_protojson,
    encode_response_protobuf, encode_response_protojson,
};
use authz::descriptor::{AccessClass, Catalog};
use authz::freshness::{Source, Timestamp};
use authz::policy::{
    Ceiling, ErrorPolicy, Facts, Fault, Grant, Limit, PolicyError, ResourceType, Selection,
    Selector, SelectorIssue,
};
use authz::request::Call;
use authz::server::{Caller, Code, Effect, Handlers, Observation, Presence, Read, Server, Step};
use authz::store::{Boundary, Policy, Role, Store, VisibleParent};
use authz::{Atom, Name, Pattern, Text};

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
    Name::parse(value.as_bytes()).unwrap()
}

fn call(rpc: &str, target: &str) -> Call {
    // GetWidgetRequest.name and ListWidgetsRequest.parent are both field 1.
    assert!(target.len() < 128);
    let mut body = vec![10, target.len() as u8];
    body.extend_from_slice(target.as_bytes());
    Call::protobuf(rpc, body)
}

fn alice() -> Caller {
    Caller::new("alice", "alice/session-1")
}

fn viewer(scope: Name) -> Policy {
    let mut policy = Policy::empty();
    policy.roles.push(Role::new(
        "viewer",
        vec![Selector::class(TYPE, AccessClass::Read)],
    ));
    policy.assign(
        "alice",
        Grant::permit(scope, Selection::Roles(vec!["viewer".into()])),
    );
    policy
}

fn read(server: &Server) -> Read {
    let proceed = server.authorize(&alice(), &call(GET, CHILD), "r1").unwrap();
    let Step::Read(read) = proceed.begin() else {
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
    assert!(load.target() == &name(CHILD));
    assert_eq!(load.subject_context().as_bytes(), b"alice/session-1");
    assert_eq!(load.revision().as_bytes(), b"r1");
    assert!(load.predicates().is_empty());
    assert!(load.evaluations().is_empty());
    let done = load
        .finish(observation(Presence::Member(Facts::unknown())))
        .unwrap();
    assert!(matches!(done.effects(), [Effect::Read(n)] if *n == name(CHILD)));
    assert!(done.failed_requests().is_empty());

    let status = server
        .authorize(&alice(), &call(GET, OTHER), "r1")
        .err()
        .unwrap();
    assert_eq!(status.code, Code::PermissionDenied);
    assert_eq!(status.domain.as_bytes(), b"widgets.example");
    assert_eq!(status.reason.as_bytes(), b"PERMISSION_DENIED");
    assert_eq!(status.permission.as_bytes(), b"widgets.get");
    assert_eq!(status.resource.as_bytes(), OTHER.as_bytes());
    assert_eq!(status.message.as_bytes(), b"Permission 'widgets.get' denied on resource 'companies/A/teams/B2/widgets/w1' (or it might not exist).");
    assert!(
        server
            .authorize(&Caller::new("bob", "b"), &call(GET, CHILD), "r1")
            .is_err()
    );
    let root = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(Name::root()),
    )
    .unwrap();
    assert!(root.authorize(&alice(), &call(GET, OTHER), "r1").is_ok());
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
    let invoke = |body: Vec<u8>| server.authorize(&alice(), &Call::protobuf(GET, body), "r1");
    // Unknown group 2 has a field 1 of its own. A flat scan would let that
    // occurrence replace the name on the request itself.
    let nested = |s: &str| [vec![19], field(s), vec![20]].concat();
    let gate = invoke([field(CHILD), nested(OTHER), vec![8, 1]].concat()).unwrap();
    let Step::Read(demand) = gate.begin() else {
        panic!("Get requires a read")
    };
    assert!(demand.target() == &name(CHILD));
    for body in [
        nested(CHILD),
        [field(OTHER), nested(CHILD)].concat(),
        [field(CHILD), field(OTHER)].concat(),
        [field(CHILD), vec![19, 28]].concat(),
        [field(CHILD), vec![19, 10, 3, 20]].concat(),
        [vec![10, 1, 255], field(CHILD)].concat(),
    ] {
        assert_eq!(invoke(body).err().unwrap().code, Code::PermissionDenied);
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
        let status = read(&server).finish(observation(row)).err().unwrap();
        assert_eq!(status.code, Code::NotFound);
        assert!(status.resource.is_empty());
    }
    let mut response = observation(Presence::Member(Facts::unknown()));
    response.revision = "r2".into();
    assert_eq!(
        read(&server).finish(response).err().unwrap().code,
        Code::ServerFault
    );
    let mut response = observation(Presence::Member(Facts::unknown()));
    response.name = name(OTHER);
    assert_eq!(
        read(&server).finish(response).err().unwrap().code,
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
        Call::protobuf(GET, vec![10, 5, 1]),
        Call::protobuf(GET, vec![10, 1, 0xff]),
    ];
    for request in cases {
        let refusal = server.authorize(&alice(), &request, "r1").err().unwrap();
        assert_eq!(refusal.code, Code::PermissionDenied);
    }
    let mut caller = alice();
    caller.credential = Ceiling::Restricted(vec![]);
    let status = server
        .authorize(&caller, &call(GET, CHILD), "r1")
        .err()
        .unwrap();
    assert_eq!(status.code, Code::PermissionDenied);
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
        subject: Text::from("alice"),
        scope: name(TEAM),
    }
}

fn widget_level() -> Pattern {
    let mut atoms = Vec::new();
    for (collection, id) in [
        ("companies", "company"),
        ("teams", "team"),
        ("widgets", "widget"),
    ] {
        atoms.push(Atom::Literal(Text::from(collection)));
        atoms.push(Atom::Id(Text::from(id)));
    }
    Pattern { atoms }
}

#[test]
fn a_forbid_that_hides_its_own_scope_needs_a_boundary() {
    // Alice can name a widget only by reading it, and this rule stops that.
    let policy = |level: Option<Pattern>, may_error: bool| {
        let mut policy = viewer(Name::root());
        let mut forbid = deny_get();
        forbid.scope = name(CHILD);
        forbid.may_error = may_error;
        policy.assign("alice", forbid);
        if let Some(level) = level {
            policy.boundaries.push(Boundary {
                key: Text::from("widgets.get"),
                level,
            });
        }
        policy
    };
    let register = |policy| {
        Server::register(
            Catalog::interpret(API, SERVICE).unwrap(),
            policy,
            Projection::Indexed {
                maximum: Profile::GrantShaped,
                descendant_budget: None,
            },
            Handlers::none(),
            ErrorPolicy::FailClosed,
        )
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
        resource: ResourceType::Exact(Text::from(name)),
        class: AccessClass::Read,
    };
    let get = call(GET, CHILD);
    let mut actor = alice();
    for name in ["b.io/Widget", "b.io/service", "b.io/Service"] {
        actor.credential = Ceiling::Restricted(vec![limit(name)]);
        let refusal = server.authorize(&actor, &get, "r1").err().unwrap();
        assert_eq!(refusal.code, Code::PermissionDenied);
        actor.credential = Ceiling::Restricted(vec![limit(name), limit(TYPE)]);
        assert!(server.authorize(&actor, &get, "r1").is_ok());
    }
    for name in ["Widget", "b.io/", "b.io/widget", "B.io/K", "a-/X", "a/P/Q"] {
        actor.credential = Ceiling::Restricted(vec![limit(TYPE), limit(name)]);
        let refusal = server.authorize(&actor, &get, "r1").err().unwrap();
        assert_eq!(refusal.code, Code::ServerFault);
    }
    actor.credential = Ceiling::Unrestricted;
    actor.grants.push(Grant::permit(
        Name::root(),
        Selection::Selectors(vec![Selector::class("b.io/Widget", AccessClass::Read)]),
    ));
    let refusal = server.authorize(&actor, &get, "r1").err().unwrap();
    assert_eq!(refusal.code, Code::ServerFault);
}

fn indexed(policy: Policy, errors: ErrorPolicy) -> Server {
    Server::register(
        Catalog::interpret(API, SERVICE).unwrap(),
        policy,
        Projection::Indexed {
            maximum: Profile::GrantShaped,
            descendant_budget: None,
        },
        Handlers::none(),
        errors,
    )
    .unwrap()
}

#[test]
fn a_late_forbid_blocks_a_root_permit_and_cannot_enter_direct_mode() {
    let policy = || {
        let mut grants = viewer(Name::root());
        grants.visible_parents.push(team_visible_to_alice());
        grants.assign("alice", deny_get());
        grants
    };
    assert_eq!(
        Server::new(Catalog::interpret(API, SERVICE).unwrap(), policy()).err(),
        Some(PolicyError::NotAdditive)
    );
    for errors in [ErrorPolicy::SkipErrors, ErrorPolicy::FailClosed] {
        let server = indexed(policy(), errors);
        let status = server
            .authorize(&alice(), &call(GET, CHILD), "r1")
            .err()
            .unwrap();
        assert_eq!(status.code, Code::PermissionDenied);
    }
}

#[test]
fn only_a_reported_failure_can_be_skipped() {
    let policy = || {
        let mut grants = viewer(Name::root());
        let mut forbid = deny_get();
        forbid.may_error = true;
        grants.visible_parents.push(team_visible_to_alice());
        grants.assign("alice", forbid);
        grants
    };
    let strict = indexed(policy(), ErrorPolicy::FailClosed);
    assert!(strict.authorize(&alice(), &call(GET, CHILD), "r1").is_err());
    let skip = indexed(policy(), ErrorPolicy::SkipErrors);
    for fault in [None, Some(Fault::Succeeded), Some(Fault::Failed)] {
        let proceed = skip.authorize(&alice(), &call(GET, CHILD), "r1").unwrap();
        assert_eq!(proceed.obligations().len(), 1);
        let Step::Read(load) = proceed.begin() else {
            panic!("missing pending check")
        };
        assert_eq!(load.evaluations().len(), 1);
        let mut facts = Facts::unknown();
        if let Some(outcome) = fault {
            facts.evaluation_result(&load.evaluations()[0], outcome);
        }
        let result = load.finish(observation(Presence::Member(facts)));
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
    let diff = with_list.capability_diff(&get, &roles);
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
    let rollback = get.capability_diff(&with_list, &roles);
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
    let gate = server.authorize(&alice(), &call(LIST, TEAM), "r1").unwrap();
    let Step::Complete(outcome) = gate.begin() else {
        panic!("List is uniform")
    };
    assert!(matches!(outcome.effects(), [Effect::List(n)] if *n == name(TEAM)));
    assert!(
        server
            .authorize(&alice(), &call(LIST, "companies/A/teams/-"), "r1")
            .is_err()
    );

    let mut caller = alice();
    caller.grants.push(Grant::permit(
        Name::root(),
        Selection::Selectors(vec![Selector::operation(TYPE, "futureMethod")]),
    ));
    assert!(server.authorize(&caller, &call(GET, OTHER), "r1").is_err());
    caller.grants.push(Grant::permit(
        Name::root(),
        Selection::Roles(vec![Text::from("viewer")]),
    ));
    assert!(
        server
            .authorize(&caller, &call(LIST, "companies/A/teams/-"), "r1")
            .is_ok()
    );
}

#[test]
fn late_known_denial_short_circuits_before_any_row_read() {
    let policy = viewer(Name::root());
    let mut caller = alice();
    caller.grants.push(Grant {
        predicate: Some(Text::from("owner")),
        ..Grant::permit(
            Name::root(),
            Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
        )
    });
    let deny = deny_get();
    caller.grants.push(deny);
    let server = indexed(policy, ErrorPolicy::FailClosed);
    let status = server
        .authorize(&caller, &call(GET, CHILD), "r1")
        .err()
        .unwrap();
    assert_eq!(status.code, Code::PermissionDenied);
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
        .authorize(&alice(), &call(GET, supplied), "r1")
        .err()
        .unwrap();
    assert_eq!(status.code, Code::PermissionDenied);
    assert_eq!(status.permission.as_bytes(), b"widgets.get");
    assert_eq!(status.resource.as_bytes(), supplied.as_bytes());
    assert_eq!(status.domain.as_bytes(), b"widgets.example");
    assert_eq!(status.reason.as_bytes(), b"PERMISSION_DENIED");
    assert_eq!(
        status.message.as_bytes(),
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
    predicate_forbid.predicate = Some(Text::from("owner"));
    policy.assign("alice", predicate_forbid);
    let mut handlers = Handlers::none();
    handlers.predicates.push(Text::from("owner"));
    let server = Server::register(
        Catalog::interpret(API, SERVICE).unwrap(),
        policy,
        Projection::Indexed {
            maximum: Profile::GrantShaped,
            descendant_budget: None,
        },
        handlers,
        ErrorPolicy::FailClosed,
    )
    .unwrap();
    let gate = server.authorize(&alice(), &call(GET, CHILD), "r1").unwrap();
    assert_eq!(gate.obligations().len(), 1);
    let Step::Read(read) = gate.begin() else {
        panic!("predicate requires a read demand");
    };
    assert_eq!(read.predicates().len(), 1);
    assert_eq!(read.predicates()[0].as_bytes(), b"owner");
}

#[test]
fn unbindable_and_malformed_requests_never_emit_a_row_read() {
    let server = Server::new(
        Catalog::interpret(API, SERVICE).unwrap(),
        viewer(Name::root()),
    )
    .unwrap();
    for request in [
        Call::protobuf(GET, vec![10, 255]),
        Call::protobuf(GET, vec![10, 0]),
        call(GET, "companies/A/teams/B/widgets/-"),
        call(GET, "companies/A/teams/B/widgets/%2F"),
    ] {
        let status = server.authorize(&alice(), &request, "r1").err().unwrap();
        assert_eq!(status.code, Code::PermissionDenied);
    }
}

#[test]
fn status_codes_have_stable_reason_and_empty_resource() {
    let domain = Text::from("widgets.example");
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
        assert_eq!(status.code, code);
        assert_eq!(status.reason.as_bytes(), reason.as_bytes());
        assert_eq!(status.domain.as_bytes(), domain.as_bytes());
        assert!(status.permission.is_empty());
        assert!(status.resource.is_empty());
        assert!(!status.message.is_empty());
    }
}

#[test]
fn alice_end_to_end_walkthrough_from_descriptors_to_revocation() {
    // 1. Descriptor interpretation, canonical ETag, and upgrade capability diff (§§3.7, 4.1, 4.6).
    let v1 = Catalog::interpret(API, SERVICE).unwrap();
    let v2 = Catalog::interpret(WIDGETS, SERVICE).unwrap();
    assert_ne!(v1.etag().as_bytes(), v2.etag().as_bytes());
    let policy = viewer(name(TEAM));
    let diff = v2.capability_diff(&v1, &policy.roles);
    assert_eq!(diff.roles.len(), 1);
    assert_eq!(diff.roles[0].gained.len(), 1);
    assert_eq!(diff.roles[0].gained[0].as_bytes(), b"widgets.list");
    assert!(diff.roles[0].lost.is_empty());

    // 2. Transactional policy store validation and revision monotonicity (§3.6).
    let mut store = Store::new(&v2, policy, Projection::Direct).unwrap();
    assert_eq!(store.revision(), 0);
    let rev1 = store.replace(&v2, viewer(name(TEAM))).unwrap();
    assert_eq!(rev1, 1);

    // 3. Server registration and enforcement for GetWidget and ListWidgets (§4.3).
    let server = Server::register(
        Catalog::interpret(WIDGETS, SERVICE).unwrap(),
        viewer(name(TEAM)),
        Projection::Direct,
        Handlers::none(),
        ErrorPolicy::FailClosed,
    )
    .unwrap();
    let get_read = read(&server);
    let get_out = get_read
        .finish(observation(Presence::Member(Facts::unknown())))
        .unwrap();
    assert!(matches!(get_out.effects(), [Effect::Read(n)] if *n == name(CHILD)));

    let list_proceed = server.authorize(&alice(), &call(LIST, TEAM), "r1").unwrap();
    let Step::Complete(list_out) = list_proceed.begin() else {
        panic!("expected direct completion for ListWidgets on permitted parent");
    };
    assert!(matches!(list_out.effects(), [Effect::List(n)] if *n == name(TEAM)));

    // 4. Permission context projection + protobuf/ProtoJSON wire round-trip (§§3.5, 3.8).
    let mut client = Client::new(
        Catalog::interpret(WIDGETS, SERVICE).unwrap(),
        Text::from("session-1"),
        Retention::Multi,
    );
    let (query, ticket) = client
        .dispatch(vec![name(TEAM)], Profile::GrantShaped)
        .ok()
        .expect("dispatch");
    let now = Timestamp::new(1_700_000_000, 0).unwrap();
    let exp = Timestamp::new(1_700_000_300, 0).unwrap();
    let snapshot = Snapshot {
        source: Source::Current {
            token: Text::from("v1:widgets:1:1"),
        },
        proof_expiry: exp,
        session_expiry: exp,
    };
    let resp = server
        .query_permission_contexts(&alice(), &query, &snapshot, &[])
        .ok()
        .expect("query_permission_contexts");
    assert_eq!(resp.stamp.descriptor_etag.as_bytes(), v2.etag().as_bytes());
    let pb = encode_response_protobuf(&resp);
    let decoded_pb = decode_response_protobuf(&pb).ok().expect("decode pb");
    assert_eq!(
        decoded_pb.stamp.token.as_bytes(),
        resp.stamp.token.as_bytes()
    );
    let pj = encode_response_protojson(&resp);
    let decoded_pj = decode_response_protojson(&pj).ok().expect("decode pj");
    assert_eq!(
        decoded_pj.stamp.token.as_bytes(),
        resp.stamp.token.as_bytes()
    );

    // 5. Advisory client receipt, offer evaluation, and allowed_keys (§4.4).
    let receipt = client.receive(ticket, &decoded_pb, now);
    assert!(receipt.accepted && receipt.completed);
    let offer_ok = client
        .offer(&call(GET, CHILD), &Ceiling::Unrestricted, now)
        .ok()
        .expect("offer_ok");
    assert!(matches!(offer_ok, Offer::Atomic(Verdict::Allow)));
    let offer_other = client
        .offer(&call(GET, OTHER), &Ceiling::Unrestricted, now)
        .ok()
        .expect("offer_other");
    assert!(matches!(offer_other, Offer::Atomic(Verdict::Unloaded)));
    let keys = client.allowed_keys(&name(CHILD), now);
    assert!(keys.iter().any(|k| k.as_bytes() == b"widgets.get"));

    // 6. Revocation: empty grants deny on server; client evicts cached history while preserving floor.
    let mut revoked_policy = Policy::empty();
    revoked_policy.roles.push(Role::new(
        "viewer",
        vec![Selector::class(TYPE, AccessClass::Read)],
    ));
    let rev2 = store.replace(&v2, revoked_policy).unwrap();
    assert_eq!(rev2, 2);
    let mut revoked_for_server = Policy::empty();
    revoked_for_server.roles.push(Role::new(
        "viewer",
        vec![Selector::class(TYPE, AccessClass::Read)],
    ));
    let revoked_server = Server::new(v2, revoked_for_server).unwrap();
    let denied = revoked_server
        .authorize(&alice(), &call(GET, CHILD), "r2")
        .err()
        .unwrap();
    assert_eq!(denied.code, Code::PermissionDenied);

    client.note_authoritative_denial(Some(&name(TEAM)));
    assert!(matches!(
        client
            .offer(&call(GET, CHILD), &Ceiling::Unrestricted, now)
            .ok(),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));
    let (next_query, _next_ticket) = client
        .dispatch(vec![name(TEAM)], Profile::GrantShaped)
        .ok()
        .expect("post-denial dispatch");
    assert_eq!(
        next_query.floor.as_ref().map(|t| t.as_bytes()),
        Some(b"v1:widgets:1:1".as_slice())
    );
}
