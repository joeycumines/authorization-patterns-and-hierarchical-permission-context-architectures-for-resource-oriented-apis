//! End-to-end tests at the application boundary, not direct policy fixtures.

use crate::support::*;
use authz::Name;
use authz::context::{ContextError, Profile, Projection};
use authz::policy::{Ceiling, ErrorPolicy, Facts, Policy, PolicyError, ScopedCeiling};
use authz::request::{Address, Call};
use authz::server::{
    Code, Effect, Evidence, Handlers, Obligation, Pending, Point, PolicyOutcome, Presence,
    ResolvedGrants, Server, Step,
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
            assert_eq!(
                error.message(),
                "None of the requests succeeded, refer to the \
                 widgets.v1.BatchUpdateWidgetsOperationMetadata.failed_requests \
                 for individual error details"
            );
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
    // Naming the other field would show that the addressed row exists (§4.3).
    let denied = later.resume(observed(OTHER, false)).err().unwrap();
    assert_eq!(denied.permission(), "widgets.inspect");
    assert_eq!(denied.resource(), CHILD);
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
                revision: "r1".into(),
                outcome: PolicyOutcome::Allowed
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

#[test]
fn bulk_and_collision_obligations_expose_demands_for_conditional_and_fallible_rules() {
    use authz::descriptor::Catalog;
    use authz::policy::{Facts, Fault};
    let search_req = Call::protobuf(SUITE_SEARCH, b"\x0a\x13companies/A/teams/B");

    // 1. FilterItems under SkipErrors with a fallible forbid matches Pin::check.
    let mut skip_policy = Policy::new();
    skip_policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![operation_selector("search"), operation_selector("get")],
        ),
    );
    skip_policy.assign_subject(
        "alice",
        forbid(Name::root(), vec![operation_selector("get")]).fallible(),
    );
    let skip_server = indexed_server_with(suite_catalog(), skip_policy, ErrorPolicy::SkipErrors);
    let skip_pin = skip_server.pin(&caller(), "r1").unwrap();
    let Point::NeedsFacts(point_read) = skip_pin.check("widgets.get", Some(&nm(CHILD))) else {
        panic!("expected point check to require fallible evaluation")
    };
    assert_eq!(point_read.demand().evaluations().len(), 1);
    let mut point_facts = Facts::unknown();
    point_facts.evaluation_result(&point_read.demand().evaluations()[0], Fault::Failed);
    assert!(matches!(
        point_read
            .finish(observation(&nm(CHILD), "r1", Presence::Member(point_facts)))
            .unwrap(),
        Point::Allowed { .. }
    ));

    let work = pending(skip_pin.authorize(search_req).unwrap());
    assert!(matches!(work.obligation(), Obligation::FilterItems { .. }));
    assert!(work.demand_for(&nm(TEAM)).is_none());
    let demand = work.demand_for(&nm(CHILD)).unwrap();
    assert_eq!(demand.evaluations().len(), 1);
    assert_eq!(demand.evaluations()[0].keys(), ["widgets.get"]);
    let mut failed_facts = Facts::unknown();
    failed_facts.evaluation_result(&demand.evaluations()[0], Fault::Failed);
    let ready = work
        .resume(Evidence::Items {
            revision: "r1".into(),
            rows: vec![observation(
                &nm(CHILD),
                "r1",
                Presence::Member(failed_facts),
            )],
        })
        .unwrap()
        .require_ready()
        .unwrap();
    assert_eq!(ready.selected(), [nm(CHILD)]);

    let work2 = pending(skip_pin.authorize(search_req).unwrap());
    let demand2 = work2.demand_for(&nm(CHILD)).unwrap();
    let mut ok_facts = Facts::unknown();
    ok_facts.evaluation_result(&demand2.evaluations()[0], Fault::Succeeded);
    let ready2 = work2
        .resume(Evidence::Items {
            revision: "r1".into(),
            rows: vec![observation(&nm(CHILD), "r1", Presence::Member(ok_facts))],
        })
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(ready2.selected().is_empty());

    // 2. FilterItems under FailClosed with conditional + fallible permit.
    let mut fc_policy = Policy::new();
    fc_policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("search")]),
    );
    fc_policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("get")])
            .when("owner")
            .unwrap()
            .fallible(),
    );
    let fc_server = indexed_server_with(suite_catalog(), fc_policy, ErrorPolicy::FailClosed);
    let fc_pin = fc_server.pin(&caller(), "r1").unwrap();
    let fc_work = pending(fc_pin.authorize(search_req).unwrap());
    assert_eq!(fc_work.predicates(), ["owner"]);
    let fc_demand = fc_work.demand_for(&nm(CHILD)).unwrap();
    assert_eq!(fc_demand.predicates(), ["owner"]);
    assert_eq!(fc_demand.evaluations().len(), 1);
    let mut fc_facts = Facts::unknown();
    fc_facts.predicate_result("owner", true);
    fc_facts.evaluation_result(&fc_demand.evaluations()[0], Fault::Succeeded);
    let fc_ready = fc_work
        .resume(Evidence::Items {
            revision: "r1".into(),
            rows: vec![observation(&nm(CHILD), "r1", Presence::Member(fc_facts))],
        })
        .unwrap()
        .require_ready()
        .unwrap();
    assert_eq!(fc_ready.selected(), [nm(CHILD)]);

    // 3. FilterParents (wildcard Search) under SkipErrors with conditional + fallible forbid.
    let wildcard_search_response = desc::message_def(
        "SearchWidgetsResponse",
        &[desc::repeated_field_def(
            "widgets",
            1,
            11,
            &[desc::str_field(6, ".etag.v1.Widget")],
        )],
        &[],
    );
    let wildcard_search_bytes = desc::build_service(
        "SearchWidgets",
        concat(&[
            desc::requirements(&[
                desc::requirement(
                    1,
                    "search",
                    Some("parent"),
                    None,
                    &[desc::str_field(8, "team")],
                ),
                desc::requirement(
                    1,
                    "get",
                    Some("sample"),
                    None,
                    &[desc::str_field(6, "with_sample")],
                ),
            ]),
            desc::item_filter("get"),
        ]),
        &[
            desc::parent_request_field(),
            desc::field_def(
                "sample",
                2,
                9,
                &[desc::rec(8, &desc::resource_reference(TYPE))],
            ),
            desc::field_def("with_sample", 3, 8, &[]),
        ],
        "SearchWidgetsResponse",
        &[wildcard_search_response],
        &[],
        vec![],
        &[],
    );
    let wildcard_search_catalog =
        Catalog::interpret(&wildcard_search_bytes, "etag.v1.WidgetService").unwrap();
    let mut parent_policy = Policy::new();
    parent_policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("search")]),
    );
    parent_policy.assign_subject(
        "alice",
        forbid(Name::root(), vec![operation_selector("search")])
            .when("owner")
            .unwrap()
            .fallible(),
    );
    let mut parent_handlers = Handlers::none();
    parent_handlers
        .item_filters
        .push("etag.v1.WidgetService/SearchWidgets".into());
    parent_handlers.predicates.push("owner".into());
    let parent_server = Store::new(
        wildcard_search_catalog,
        parent_policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, parent_handlers, ErrorPolicy::SkipErrors))
    .unwrap();
    let parent_pin = parent_server.pin(&caller(), "r1").unwrap();
    let wildcard_search_call = Call::protobuf(
        "etag.v1.WidgetService/SearchWidgets",
        b"\x0a\x13companies/A/teams/-",
    );
    let p_work = pending(parent_pin.authorize(wildcard_search_call).unwrap());
    assert!(matches!(
        p_work.obligation(),
        Obligation::FilterParents { .. }
    ));
    assert_eq!(p_work.predicates(), ["owner"]);
    assert!(p_work.demand_for(&nm(CHILD)).is_none());
    let p_demand = p_work.demand_for(&nm(TEAM)).unwrap();
    assert_eq!(p_demand.predicates(), ["owner"]);
    assert_eq!(p_demand.evaluations().len(), 1);
    let mut p_facts = Facts::unknown();
    p_facts.predicate_result("owner", true);
    p_facts.evaluation_result(&p_demand.evaluations()[0], Fault::Failed);
    let items_step = pending(
        p_work
            .resume(Evidence::Parents {
                revision: "r1".into(),
                rows: vec![observation(&nm(TEAM), "r1", Presence::Member(p_facts))],
            })
            .unwrap(),
    );
    assert_eq!(items_step.selected_parents(), Some(&[nm(TEAM)][..]));

    // 4. Resolve (wildcard Get) under SkipErrors with conditional + fallible forbid.
    let wildcard_get_bytes = desc::build_service(
        "GetWidget",
        desc::msg(&[desc::standard(&["team"])]),
        &[desc::name_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    let wildcard_catalog =
        Catalog::interpret(&wildcard_get_bytes, "etag.v1.WidgetService").unwrap();
    let mut w_policy = Policy::new();
    w_policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("get")]),
    );
    w_policy.assign_subject(
        "alice",
        forbid(Name::root(), vec![operation_selector("get")])
            .when("owner")
            .unwrap()
            .fallible(),
    );
    let mut w_handlers = Handlers::none();
    w_handlers
        .wildcard_gets
        .push("etag.v1.WidgetService/GetWidget".into());
    w_handlers.predicates.push("owner".into());
    let w_server = Store::new(
        wildcard_catalog,
        w_policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, w_handlers, ErrorPolicy::SkipErrors))
    .unwrap();
    let w_pin = w_server.pin(&caller(), "r1").unwrap();
    let w_call = call(
        "etag.v1.WidgetService/GetWidget",
        bytes_field(1, b"companies/A/teams/-/widgets/w1"),
    );
    let r_work = pending(w_pin.authorize(w_call.as_call()).unwrap());
    assert!(matches!(r_work.obligation(), Obligation::Resolve { .. }));
    assert_eq!(r_work.predicates(), ["owner"]);
    assert!(r_work.demand_for(&nm(TEAM)).is_none());
    let r_demand = r_work.demand_for(&nm(CHILD)).unwrap();
    assert_eq!(r_demand.predicates(), ["owner"]);
    assert_eq!(r_demand.evaluations().len(), 1);
    let mut r_facts = Facts::unknown();
    r_facts.predicate_result("owner", true);
    r_facts.evaluation_result(&r_demand.evaluations()[0], Fault::Failed);
    let r_ready = r_work
        .resume(Evidence::Matches {
            revision: "r1".into(),
            rows: vec![observation(&nm(CHILD), "r1", Presence::Member(r_facts))],
        })
        .unwrap()
        .require_ready()
        .unwrap();
    assert!(matches!(r_ready.effects(), [Effect::Read(n)] if n == &nm(CHILD)));

    // 5. Destination (Create collision) exposes predicates and handles without inferring keys.
    let mut d_policy = Policy::new();
    d_policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![operation_selector("create"), operation_selector("get")],
        ),
    );
    d_policy.assign_subject(
        "alice",
        forbid(Name::root(), vec![operation_selector("get")])
            .when("owner")
            .unwrap()
            .fallible(),
    );
    let d_server = indexed_server_with(suite_catalog(), d_policy, ErrorPolicy::SkipErrors);
    let d_pin = d_server.pin(&caller(), "r1").unwrap();
    let create = Call::protobuf(SUITE_CREATE, b"\x0a\x13companies/A/teams/B");
    let d_work = pending(d_pin.authorize(create).unwrap());
    assert!(matches!(
        d_work.obligation(),
        Obligation::Destination { .. }
    ));
    assert_eq!(d_work.predicates(), ["owner"]);
    assert!(d_work.demand_for(&nm(OTHER)).is_none());
    let d_demand = d_work.demand_for(&nm(CHILD)).unwrap();
    assert_eq!(d_demand.predicates(), ["owner"]);
    assert_eq!(d_demand.evaluations().len(), 1);
    assert_eq!(d_demand.evaluations()[0].keys(), ["widgets.get"]);
    let mut visible_facts = Facts::unknown();
    visible_facts.predicate_result("owner", true);
    visible_facts.evaluation_result(&d_demand.evaluations()[0], Fault::Failed);
    assert_eq!(
        d_work
            .resume(Evidence::Destination(observation(
                &nm(CHILD),
                "r1",
                Presence::Member(visible_facts),
            )))
            .err()
            .unwrap()
            .code(),
        Code::AlreadyExists
    );

    let d_work2 = pending(d_pin.authorize(create).unwrap());
    let d_demand2 = d_work2.demand_for(&nm(CHILD)).unwrap();
    let mut hidden_facts = Facts::unknown();
    hidden_facts.predicate_result("owner", true);
    hidden_facts.evaluation_result(&d_demand2.evaluations()[0], Fault::Succeeded);
    let denied = d_work2
        .resume(Evidence::Destination(observation(
            &nm(CHILD),
            "r1",
            Presence::Member(hidden_facts),
        )))
        .err()
        .unwrap();
    assert_eq!(denied.code(), Code::PermissionDenied);
    assert_eq!(denied.permission(), "widgets.create");

    // When a served List already exposes the parent statically, Destination needs no row facts.
    let mut list_policy = Policy::new();
    list_policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![
                operation_selector("create"),
                operation_selector("list"),
                operation_selector("get"),
            ],
        ),
    );
    list_policy.assign_subject(
        "alice",
        forbid(Name::root(), vec![operation_selector("get")])
            .when("owner")
            .unwrap()
            .fallible(),
    );
    let list_server = indexed_server_with(suite_catalog(), list_policy, ErrorPolicy::SkipErrors);
    let list_pin = list_server.pin(&caller(), "r1").unwrap();
    let list_work = pending(list_pin.authorize(create).unwrap());
    assert!(list_work.predicates().is_empty());
    let list_demand = list_work.demand_for(&nm(CHILD)).unwrap();
    assert!(list_demand.predicates().is_empty());
    assert!(list_demand.evaluations().is_empty());
    assert_eq!(
        list_work
            .resume(Evidence::Destination(observation(
                &nm(CHILD),
                "r1",
                Presence::Member(Facts::unknown()),
            )))
            .err()
            .unwrap()
            .code(),
        Code::AlreadyExists
    );
}
