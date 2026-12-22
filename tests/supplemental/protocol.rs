//! End-to-end tests at the application boundary, not direct policy fixtures.

use crate::support::*;
use authz::Name;
use authz::context::{ContextError, Profile, Projection};
use authz::policy::{Ceiling, ErrorPolicy, Facts, Policy, PolicyError, ScopedCeiling};
use authz::request::{Address, Call};
use authz::server::{
    Code, Effect, Evidence, Handlers, Obligation, Pending, Point, Presence, ResolvedGrants, Server,
    Step,
};
use authz::store::Store;

fn pending(step: Step) -> Pending {
    let Step::Pending(pending) = step else {
        panic!("effects escaped before evidence")
    };
    pending
}

fn observed(name: &str, owner: bool) -> Evidence {
    let mut facts = Facts::unknown();
    facts.predicate_result("owner", owner);
    Evidence::Row(observation(&nm(name), "r1", Presence::Member(facts)))
}

#[test]
fn disclosed_absence_waits_for_independent_requirements() {
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("list")]),
    );
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![operation_selector("inspect"), operation_selector("compare")],
        )
        .when("owner")
        .unwrap(),
    );
    let server = indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed);
    let pin = server.pin(&caller(), "r1").unwrap();
    let body = concat(&[
        message_field(2, &bytes_field(1, CHILD.as_bytes())),
        bytes_field(3, OTHER.as_bytes()),
    ]);
    let second = || {
        let first = pending(pin.authorize(Call::protobuf(SUITE_INSPECT, &body)).unwrap());
        pending(
            first
                .resume(Evidence::Row(observation(
                    &nm(CHILD),
                    "r1",
                    Presence::Absent,
                )))
                .unwrap(),
        )
    };
    let denial = second().resume(observed(OTHER, false)).err().unwrap();
    assert_eq!(denial.code(), Code::PermissionDenied);
    assert_eq!(denial.permission(), "widgets.compare");
    assert_eq!(denial.resource(), OTHER);
    assert_eq!(
        second().resume(observed(OTHER, true)).err().unwrap().code(),
        Code::NotFound
    );
}

#[test]
fn grant_evidence_is_local_to_its_pin_and_row_not_a_slot_number() {
    use authz::policy::Fault;
    let server = indexed_server_with(suite_catalog(), Policy::new(), ErrorPolicy::FailClosed);
    let read = |operation: &str, name: &str, revision: &str| {
        let actor = caller().with_grants(ResolvedGrants::Replace(vec![
            permit(Name::root(), vec![operation_selector(operation)]).fallible(),
        ]));
        let pin = server.pin(&actor, revision).unwrap();
        let Point::NeedsFacts(read) = pin.check(&format!("widgets.{operation}"), Some(&nm(name)))
        else {
            panic!("fallible permit must be evaluated");
        };
        read
    };
    let original = read("get", CHILD, "r1");
    for (operation, target, revision) in [
        ("get", CHILD, "r2"),
        ("update", CHILD, "r2"),
        ("get", OTHER, "r1"),
        ("update", CHILD, "r1"),
    ] {
        let mut facts = Facts::unknown();
        facts.evaluation_result(&original.demand().evaluations()[0], Fault::Succeeded);
        let result = read(operation, target, revision)
            .finish(observation(&nm(target), revision, Presence::Member(facts)))
            .unwrap();
        assert!(matches!(result, Point::Denied(_)));
    }
    let mut facts = Facts::unknown();
    facts.evaluation_result(&original.demand().evaluations()[0], Fault::Succeeded);
    assert!(matches!(
        original.finish(observation(&nm(CHILD), "r1", Presence::Member(facts))),
        Ok(Point::Allowed { .. })
    ));
}

#[test]
fn upsert_orders_policy_and_ceiling_denials_by_requirement() {
    use authz::policy::{Limit, ResourceType};
    let server = server_with(suite_catalog(), Policy::new());
    let actor = caller().with_ceiling(Ceiling::Restricted(vec![Limit {
        resource: ResourceType::Exact(TYPE.into()),
        class: authz::descriptor::AccessClass::Update,
    }]));
    let body = update_body(CHILD, &[], None, true);
    let denial = server
        .authorize(&actor, Call::protobuf(SUITE_UPDATE, &body))
        .err()
        .unwrap();
    assert_eq!(denial.permission(), "widgets.update");
    assert_eq!(denial.resource(), CHILD);
}

fn archetypes(policy: Policy) -> Server {
    let catalog = catalog(include_bytes!("../fixtures/archetypes.pb"), SERVICE);
    let store = Store::new(catalog, policy, Projection::Declarations).unwrap();
    let mut handlers = Handlers::none();
    handlers
        .item_filters
        .push(format!("{SERVICE}/SearchWidgets"));
    handlers
        .partial_batches
        .push(format!("{SERVICE}/BatchUpdateWidgets"));
    handlers.policies.push("operation_creator_recheck".into());
    handlers.predicates.push("owner".into());
    Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap()
}

#[test]
fn admin_read_and_move_release_only_the_declared_effect() {
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![
                authz::policy::Selector::operation("widgets.example/Team", "inspectAccessPolicy"),
                operation_selector("delete"),
                operation_selector("create"),
            ],
        ),
    );
    let server = archetypes(policy);
    let pin = server.pin(&caller(), "r1").unwrap();
    let inspect = bytes_field(1, TEAM.as_bytes());
    let read = pending(
        pin.authorize(Call::protobuf(
            "widgets.v1.WidgetService/InspectAccessPolicy",
            &inspect,
        ))
        .unwrap(),
    );
    let ready = read
        .resume(observed(TEAM, true))
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(ready.effects(), [Effect::Read(n)] if n == &nm(TEAM)));
    let body = concat(&[
        bytes_field(1, CHILD.as_bytes()),
        bytes_field(2, b"companies/A/teams/B2"),
    ]);
    let source = pending(
        pin.authorize(Call::protobuf("widgets.v1.WidgetService/MoveWidget", &body))
            .unwrap(),
    );
    let dest = pending(source.resume(observed(CHILD, true)).unwrap());
    let ready = dest
        .resume(Evidence::Destination(observation(
            &nm(OTHER),
            "r1",
            Presence::Absent,
        )))
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(
        matches!(ready.effects(), [Effect::Move { source, destination }] if source == &nm(CHILD) && destination == &nm(OTHER))
    );
}

#[test]
fn child_upsert_requires_permission_even_when_the_missing_row_could_be_disclosed() {
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![operation_selector("list"), operation_selector("create")],
        ),
    );
    policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("update")])
            .when("owner")
            .unwrap(),
    );
    let service = archetypes(policy);
    let pin = service.pin(&caller(), "r1").unwrap();
    let update = update_body(CHILD, &[], None, true);
    let absent = || Evidence::Row(observation(&nm(CHILD), "r1", Presence::Absent));
    let singular = pending(
        pin.authorize(Call::protobuf(
            "widgets.v1.WidgetService/UpdateWidget",
            &update,
        ))
        .unwrap(),
    )
    .resume(absent())
    .err()
    .unwrap();
    assert_eq!(singular.code(), Code::PermissionDenied);
    for partial in [false, true] {
        let batch = concat(&[message_field(2, &update), int_field(3, u64::from(partial))]);
        let check = pending(
            pin.authorize(Call::protobuf(
                "widgets.v1.WidgetService/BatchUpdateWidgets",
                &batch,
            ))
            .unwrap(),
        );
        let error = check.resume(absent()).err().unwrap();
        if partial {
            assert_eq!(error.code(), Code::Aborted);
            assert!(matches!(&error.failed_requests()[..], [(0, item)] if singular.wire_eq(item)));
        } else {
            assert_eq!(error.code(), Code::PermissionDenied);
            assert!(error.resource().is_empty());
            assert!(error.failed_requests().is_empty());
        }
    }
}

#[test]
fn no_storage_or_revision_needed_to_list_and_the_same_pin_checks_points() {
    let server = Server::new(widgets_catalog(), viewer_policy(nm("companies/A"))).unwrap();
    let alice = caller();
    let call = Call::protobuf(LIST, b"\x0a\x13companies/A/teams/B");
    let ready = server
        .authorize(&alice, call)
        .unwrap()
        .require_ready()
        .unwrap();
    assert_eq!(ready.list_parent(), Some(&nm(TEAM)));
    let pin = server.pin(&alice, "r1").unwrap();
    assert!(matches!(
        pin.check("widgets.list", Some(&nm(TEAM))),
        Point::Allowed { .. }
    ));
    assert!(matches!(
        pin.check("widgets.unknown", Some(&nm(TEAM))),
        Point::UnknownKey { .. }
    ));
    // A named handler failed to bind a canonical company from an opaque ID.
    assert!(Name::parse("companies/a%2fb").is_err());
    for target in [None, Some(nm(CHILD))] {
        let Point::Denied(denial) = pin.check("widgets.list", target.as_ref()) else {
            panic!("invalid binding")
        };
        assert_eq!(denial.code(), Code::PermissionDenied);
        assert_eq!(denial.resource(), "");
        assert_eq!(denial.permission(), "widgets.list");
    }
    let other = Call::protobuf(LIST, b"\x0a\x13companies/Z/teams/B");
    let outside = nm("companies/Z/teams/B");
    let Point::Denied(denial) = pin.check("widgets.list", Some(&outside)) else {
        panic!("outside A")
    };
    assert!(pin.authorize(other).err().unwrap().wire_eq(&denial));
    assert_eq!(
        server
            .authorize(&alice, get_call(CHILD).as_call())
            .err()
            .unwrap()
            .code(),
        Code::FailedPrecondition
    );
}

#[test]
fn declarations_only_has_no_endpoint_and_publishing_checks_predicates_atomically() {
    let store = Store::new(get_catalog(), Policy::new(), Projection::Declarations).unwrap();
    let mut server = Server::register(store, suite_handlers(), ErrorPolicy::FailClosed).unwrap();
    let policy = |predicate| {
        let mut policy = Policy::new();
        policy.assign_subject(
            "alice",
            permit(Name::root(), vec![read_selector()])
                .when(predicate)
                .unwrap(),
        );
        policy
    };
    assert_eq!(server.replace_policy(policy("owner")), Ok(1));
    assert_eq!(
        server.replace_policy(policy("unregistered")),
        Err(PolicyError::MissingHandler)
    );
    assert_eq!(server.store().revision(), 1);
    let scope = server.pin(&caller(), "r1").unwrap();
    let Point::NeedsFacts(read) = scope.check("widgets.get", Some(&nm(CHILD))) else {
        panic!("conditional")
    };
    assert_eq!(read.demand().predicates(), ["owner"]);
    let Evidence::Row(row) = observed(CHILD, true) else {
        unreachable!()
    };
    assert!(matches!(read.finish(row), Ok(Point::Allowed { .. })));
    let q = query_for(&[TEAM], Profile::GrantShaped);
    assert_eq!(
        scope
            .query_permission_contexts(&q, &snapshot_current("one", 200))
            .err()
            .unwrap()
            .kind,
        ContextError::Disabled
    );
    assert!(Server::new(suite_catalog(), Policy::new()).is_err());
    let mut handlers = Handlers::none();
    handlers.item_filters.push("SearchWidgets".into());
    assert!(
        Server::register(
            Store::new(suite_catalog(), Policy::new(), Projection::Direct).unwrap(),
            handlers,
            ErrorPolicy::FailClosed
        )
        .is_err()
    );
}

#[test]
fn replacing_grants_drops_stored_access_but_keeps_ceilings_and_visibility_rules() {
    let mut policy = viewer_policy(Name::root());
    policy.ceilings.push(ScopedCeiling {
        scope: nm("companies/A"),
        ceiling: read_only_ceiling(),
    });
    let server = server_with(suite_catalog(), policy);
    let supplement = caller().with_grants(ResolvedGrants::Supplement(vec![]));
    let replace = caller().with_grants(ResolvedGrants::Replace(vec![]));
    let query = query_for(&[TEAM], Profile::GrantShaped);
    let snap = snapshot_current("one", 1000);
    for (alice, expected) in [(supplement, true), (replace, false)] {
        let pin = server.pin(&alice, "r1").unwrap();
        assert_eq!(
            pin.authorize(suite_get_call(CHILD).as_call()).is_ok(),
            expected
        );
        let reply = pin.query_permission_contexts(&query, &snap).unwrap();
        assert_eq!(!reply.response().contexts[0].claims.is_empty(), expected);
    }
    let writer = || {
        caller().with_grants(ResolvedGrants::Replace(vec![permit(
            Name::root(),
            vec![operation_selector("update")],
        )]))
    };
    let outside = Call::protobuf(SUITE_LIST, b"\x0a\x13companies/Z/teams/B");
    assert_eq!(
        server.authorize(&writer(), outside).err().unwrap().code(),
        Code::ServerFault
    );
    assert_eq!(
        server
            .query_permission_contexts(&writer(), &query, &snap)
            .err()
            .unwrap()
            .kind,
        ContextError::Fault
    );
    assert!(
        server
            .pin(&writer().with_ceiling(read_only_ceiling()), "r1")
            .is_ok()
    );

    let mut policy = Policy::new();
    policy.as_written_types.push(TYPE.into());
    let server = server_with(suite_catalog(), policy);
    let mapped = caller().with_grants(ResolvedGrants::Replace(vec![permit(
        nm(CHILD),
        vec![read_selector()],
    )]));
    assert_eq!(
        server.pin(&mapped, "r1").err().unwrap().code(),
        Code::ServerFault
    );
}

#[test]
fn one_row_supplies_two_checks_but_two_rows_need_two_observations() {
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![operation_selector("inspect"), operation_selector("compare")],
        )
        .when("owner")
        .unwrap(),
    );
    let server = indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed);
    let pin = server.pin(&caller(), "r1").unwrap();
    let start = |other: &str| {
        let body = concat(&[
            message_field(2, &bytes_field(1, CHILD.as_bytes())),
            bytes_field(3, other.as_bytes()),
        ]);
        pending(pin.authorize(Call::protobuf(SUITE_INSPECT, &body)).unwrap())
    };
    let same = start(CHILD);
    assert_eq!(same.plan().unwrap().checks().len(), 2);
    assert_eq!(row_demand(&same).predicates(), ["owner"]);
    let ready = same
        .resume(observed(CHILD, true))
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(ready.effects(),[Effect::Read(name)] if *name==nm(CHILD)));
    let separate = start(OTHER);
    let later = pending(separate.resume(observed(CHILD, true)).unwrap());
    assert_eq!(row_demand(&later).target(), &nm(OTHER));
    let denied = later.resume(observed(OTHER, false)).err().unwrap();
    assert_eq!(denied.permission(), "widgets.compare");
    assert_eq!(denied.resource(), OTHER);
    assert_eq!(
        start(OTHER)
            .resume(observed(OTHER, true))
            .err()
            .unwrap()
            .code(),
        Code::ServerFault
    );
    assert_eq!(
        start(OTHER)
            .resume(Evidence::Policy {
                name: "owner".into(),
                allowed: true
            })
            .err()
            .unwrap()
            .code(),
        Code::ServerFault
    );
}

#[test]
fn conditional_atomic_batch_does_not_disclose_a_failing_index() {
    let mut p = Policy::new();
    p.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("get")])
            .when("owner")
            .unwrap(),
    );
    let server = indexed_server_with(suite_catalog(), p, ErrorPolicy::FailClosed);
    let pin = server.pin(&caller(), "r1").unwrap();
    let body = batch_get_body(&[CHILD, OTHER]);
    let start = || {
        pending(
            pin.authorize(Call::protobuf(SUITE_BATCH_GET, &body))
                .unwrap(),
        )
    };
    let first = start().resume(observed(CHILD, false)).err().unwrap();
    let next = pending(start().resume(observed(CHILD, true)).unwrap());
    let second = next.resume(observed(OTHER, false)).err().unwrap();
    assert!(first.wire_eq(&second));
    assert_eq!(second.code(), Code::PermissionDenied);
    assert_eq!(second.resource(), "");
    let next = pending(start().resume(observed(CHILD, true)).unwrap());
    let ready = next
        .resume(observed(OTHER, true))
        .unwrap()
        .require_ready()
        .unwrap();
    assert_eq!(ready.effects().len(), 2);
    assert!(
        matches!(ready.plan().unwrap().item_target(1),Some(Address::Concrete(n)) if n==&nm(OTHER))
    );
}

#[test]
fn a_search_does_not_release_a_page_until_items_have_passed() {
    let mut p = viewer_policy(Name::root());
    p.assign_subject("alice", forbid(nm(CHILD), vec![operation_selector("get")]));
    let server = indexed_server_with(suite_catalog(), p, ErrorPolicy::FailClosed);
    let pin = server.pin(&caller(), "r1").unwrap();
    let search = || {
        pin.authorize(Call::protobuf(SUITE_SEARCH, b"\x0a\x13companies/A/teams/B"))
            .unwrap()
    };
    assert!(matches!(
        pending(search()).obligation(),
        Obligation::FilterItems { .. }
    ));
    assert_eq!(
        search().require_ready().err().unwrap().code(),
        Code::PermissionDenied
    );
    let visible = nm("companies/A/teams/B/widgets/ok");
    let rows = vec![
        observation(&nm(CHILD), "r1", member()),
        observation(&visible, "r1", member()),
        observation(&nm(OTHER), "r1", member()),
    ];
    let ready = pending(search())
        .resume(Evidence::Items {
            revision: "r1".into(),
            rows,
        })
        .unwrap()
        .require_ready()
        .unwrap();
    assert_eq!(ready.selected(), [visible]);
}

#[test]
fn collisions_use_served_reads_but_the_creation_diagnostic() {
    let create = Call::protobuf(SUITE_CREATE, b"\x0a\x13companies/A/teams/B");
    let check = |ops: &[&str], name: &str, row| {
        let mut policy = Policy::new();
        policy.assign_subject(
            "alice",
            permit(
                Name::root(),
                ops.iter().map(|s| operation_selector(s)).collect(),
            ),
        );
        let server = server_with(suite_catalog(), policy);
        let pin = server.pin(&caller(), "r1").unwrap();
        let work = pending(pin.authorize(create)?);
        assert!(
            matches!(work.obligation(),Obligation::Destination {parent,..} if parent==&nm(TEAM))
        );
        work.resume(Evidence::Destination(observation(&nm(name), "r1", row)))?
            .require_ready()
    };
    let ordinary = check(&["get"], CHILD, member()).err().unwrap();
    let hidden = check(&["create"], CHILD, member()).err().unwrap();
    assert!(ordinary.wire_eq(&hidden));
    for read in ["get", "list"] {
        let visible = check(&["create", read], CHILD, member()).err().unwrap();
        assert_eq!(visible.code(), Code::AlreadyExists);
    }
    assert_eq!(
        check(&["create"], OTHER, Presence::Absent)
            .err()
            .unwrap()
            .code(),
        Code::ServerFault
    );
    let ready = check(&["create"], CHILD, Presence::Absent).unwrap();
    assert!(matches!(ready.effects(),[Effect::Write(name)] if name==&nm(CHILD)));
}

#[test]
fn empty_ceiling_cannot_remove_a_forbid() {
    let mut policy = viewer_policy(Name::root());
    policy.assign_subject(
        "alice",
        forbid(Name::root(), vec![read_selector()]).with_ceiling(Ceiling::Restricted(vec![])),
    );
    let service = indexed_server_with(widgets_catalog(), policy, ErrorPolicy::FailClosed);
    let point = service
        .pin(&caller(), "r1")
        .unwrap()
        .check("widgets.get", Some(&nm(CHILD)));
    assert!(matches!(point, Point::Denied(_)));
}
