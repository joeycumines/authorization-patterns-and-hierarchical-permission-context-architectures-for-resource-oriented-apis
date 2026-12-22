//! §4.3 cases where logical checks share physical inputs, or the
//! permissions for one call differ from the method's static description.

use crate::support::{desc::*, *};
use authz::Name;
use authz::client::{AliasHint, Offer, Retention, Verdict};
use authz::context::{Profile, Projection};
use authz::descriptor::Catalog;
use authz::policy::{Ceiling, ErrorPolicy, Facts, Policy};
use authz::server::*;
use authz::store::Store;

const TEST_SERVICE: &str = "etag.v1.WidgetService";
const GET_WIDGET: &str = "etag.v1.WidgetService/GetWidget";
const ALIAS: &str = "companies/A/teams/B/widgets/latest";
const STAR: &str = "companies/A/teams/-/widgets/w1";
const MOVE: &str = "etag.v1.WidgetService/MoveWidget";
const DEST: &str = "companies/A/teams/B2";

fn grants(plain: &[&str], cond: &[&str]) -> Policy {
    let mut p = Policy::new();
    if !plain.is_empty() {
        p.assign_subject(
            "alice",
            permit(
                Name::root(),
                plain.iter().map(|op| operation_selector(op)).collect(),
            ),
        );
    }
    if !cond.is_empty() {
        p.assign_subject(
            "alice",
            permit(
                Name::root(),
                cond.iter().map(|op| operation_selector(op)).collect(),
            )
            .when("owner")
            .unwrap(),
        );
    }
    p
}

fn registered(c: Catalog, p: Policy) -> Server {
    let mut h = suite_handlers();
    h.wildcard_gets.push(GET_WIDGET.into());
    h.predicates.push("allowed".into());
    h.item_filters
        .push("widgets.v1.WidgetService/SearchWidgets".into());
    h.partial_batches
        .push("widgets.v1.WidgetService/BatchUpdateWidgets".into());
    h.policies.push("operation_creator_recheck".into());
    Server::register(
        Store::new(
            c,
            p,
            Projection::Indexed {
                maximum: Profile::ScopedClaims,
                descendant_budget: None,
            },
        )
        .unwrap(),
        h,
        ErrorPolicy::FailClosed,
    )
    .unwrap()
}

fn row(name: &str, state: Option<bool>) -> Evidence {
    let pres = if let Some(owner) = state {
        let mut f = Facts::unknown();
        f.predicate_result("owner", owner);
        f.predicate_result("allowed", false);
        Presence::Member(f)
    } else {
        Presence::Absent
    };
    Evidence::Row(observation(&nm(name), "r1", pres))
}

fn pending(s: Step) -> Pending {
    match s {
        Step::Pending(p) => p,
        _ => panic!("unexpected Ready"),
    }
}

fn show(s: &Status) -> String {
    format!("{:?} {} {}", s.code(), s.permission(), s.resource())
}

fn invoke(s: &Server, rpc: &str, body: Vec<u8>) -> Result<Step, Status> {
    s.pin(&caller(), "r1")
        .unwrap()
        .authorize(call(rpc, body).as_call())
}

fn widget_field(name: &str, n: u64) -> Vec<u8> {
    field_def(name, n, 9, &[rec(8, &resource_reference(TYPE))])
}

fn explicit_method(rpc: &str, rs: &[Vec<u8>], fields: &[Vec<u8>]) -> Catalog {
    catalog(
        &build_service(
            rpc,
            requirements(rs),
            fields,
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ),
        TEST_SERVICE,
    )
}

fn get_with_compare(other_first: bool, wild: bool) -> Catalog {
    let vars = if wild {
        vec![str_field(8, "team")]
    } else {
        vec![]
    };
    let mut rs = vec![
        requirement(1, "get", Some("name"), None, &vars),
        requirement(1, "compare", Some("other"), None, &[]),
    ];
    if other_first {
        rs.reverse();
    }
    explicit_method(
        "GetWidget",
        &rs,
        &[name_request_field(), widget_field("other", 2)],
    )
}

#[test]
fn uniform_denial_of_get_takes_precedence_over_list_on_alias_miss() {
    let s = registered(suite_catalog(), grants(&["list"], &[]));
    let e = s
        .pin(&caller(), "r1")
        .unwrap()
        .authorize_with_aliases(
            suite_get_call(ALIAS).as_call(),
            &[Alias::Missing {
                supplied: nm(ALIAS),
            }],
        )
        .err()
        .unwrap();
    assert_eq!(e.code(), Code::PermissionDenied, "{}", show(&e))
}

#[test]
fn wildcard_miss_still_requires_independent_permission() {
    let s = registered(
        get_with_compare(false, true),
        grants(&["get"], &["compare"]),
    );
    let p = pending(
        invoke(
            &s,
            GET_WIDGET,
            concat(&[str_field(1, STAR), str_field(2, OTHER)]),
        )
        .unwrap(),
    );
    assert!(matches!(p.obligation(), Obligation::Resolve { .. }));
    let other = pending(
        p.resume(Evidence::Matches {
            revision: "r1".into(),
            rows: vec![],
        })
        .unwrap(),
    );
    let e = other.resume(row(OTHER, Some(false))).err().unwrap();
    assert_eq!(e.permission(), "widgets.compare");
}

#[test]
fn impossible_get_is_denied_before_wildcard_lookup() {
    let s = registered(get_with_compare(false, true), grants(&["compare"], &[]));
    let e = invoke(
        &s,
        GET_WIDGET,
        concat(&[str_field(1, STAR), str_field(2, OTHER)]),
    )
    .err()
    .expect("no permit anywhere for get; expected denial before lookup");
    assert_eq!(e.permission(), "widgets.get");
}

#[test]
fn missing_alias_waits_for_the_other_field() {
    let s = registered(
        get_with_compare(false, false),
        grants(&["get"], &["compare"]),
    );
    let o = s.pin(&caller(), "r1").unwrap().authorize_with_aliases(
        call(
            GET_WIDGET,
            concat(&[str_field(1, ALIAS), str_field(2, OTHER)]),
        )
        .as_call(),
        &[Alias::Missing {
            supplied: nm(ALIAS),
        }],
    );
    let p = pending(o.unwrap_or_else(|e| panic!("premature {}", show(&e))));
    assert_eq!(
        p.resume(row(OTHER, Some(true))).err().unwrap().code(),
        Code::NotFound
    );
}

#[test]
fn opaque_row_uses_the_addressed_field_even_when_declared_second() {
    let s = registered(
        get_with_compare(true, false),
        grants(&[], &["compare", "get"]),
    );
    let get = |state| {
        let p = pending(
            invoke(
                &s,
                GET_WIDGET,
                concat(&[str_field(1, CHILD), str_field(2, CHILD)]),
            )
            .unwrap(),
        );
        p.resume(row(CHILD, state)).err().unwrap()
    };
    let absent = get(None);
    let hidden = get(Some(false));
    assert_eq!(
        (absent.permission(), hidden.permission()),
        ("widgets.get", "widgets.get")
    );
}

#[test]
fn independent_predicate_cannot_distinguish_absence_from_a_hidden_row() {
    let mut p = grants(&[], &["compare"]);
    p.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("get")])
            .when("allowed")
            .unwrap(),
    );
    let s = registered(get_with_compare(true, false), p);
    let get = |state| {
        let p = pending(
            invoke(
                &s,
                GET_WIDGET,
                concat(&[str_field(1, CHILD), str_field(2, CHILD)]),
            )
            .unwrap(),
        );
        p.resume(row(CHILD, state)).err().unwrap()
    };
    let absent = get(None);
    let hidden = get(Some(true));
    assert!(
        absent.wire_eq(&hidden),
        "{} vs {}",
        show(&absent),
        show(&hidden)
    );
}

#[test]
fn a_shared_row_cannot_short_circuit_an_outer_check() {
    let c = explicit_method(
        "RunWidgets",
        &[
            requirement(1, "inspect", Some("first"), None, &[]),
            requirement(1, "approve", Some("second"), None, &[]),
            requirement(1, "get", Some("names[]"), None, &[]),
        ],
        &[
            widget_field("first", 1),
            widget_field("second", 2),
            repeated_field_def("names", 3, 9, &[rec(8, &resource_reference(TYPE))]),
        ],
    );
    let mut p = grants(&[], &["inspect", "approve"]);
    p.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("get")])
            .when("allowed")
            .unwrap(),
    );
    let s = registered(c, p);
    let step = pending(
        invoke(
            &s,
            "etag.v1.WidgetService/RunWidgets",
            concat(&[
                str_field(1, CHILD),
                str_field(2, OTHER),
                str_field(3, CHILD),
            ]),
        )
        .unwrap(),
    );
    let o = step.resume(row(CHILD, Some(true)));
    let next = pending(o.unwrap_or_else(|e| panic!("before second outer: {}", show(&e))));
    let e = next.resume(row(OTHER, Some(false))).err().unwrap();
    assert_eq!(e.permission(), "widgets.approve");
}

fn move_shape(class: u64, reverse: bool) {
    let mut rs = vec![
        requirement(class, "move", Some("name"), None, &[]),
        requirement(2, "create", Some("destination_parent"), None, &[]),
    ];
    if reverse {
        rs.reverse()
    }
    let c = explicit_method(
        "MoveWidget",
        &rs,
        &[
            name_request_field(),
            field_def(
                "destination_parent",
                2,
                9,
                &[rec(8, &child_reference(TYPE))],
            ),
        ],
    );
    let s = registered(c, grants(&["move", "create"], &[]));
    let step =
        pending(invoke(&s, MOVE, concat(&[str_field(1, CHILD), str_field(2, DEST)])).unwrap());
    assert_eq!(row_demand(&step).target().as_str(), CHILD);
    let next = pending(step.resume(row(CHILD, Some(true))).unwrap());
    let r = next
        .resume(Evidence::Destination(observation(
            &nm(OTHER),
            "r1",
            Presence::Absent,
        )))
        .unwrap()
        .require_ready()
        .unwrap();
    match r.effects() {
        [
            Effect::Move {
                source,
                destination,
            },
        ] => assert_eq!((source.as_str(), destination.as_str()), (CHILD, OTHER)),
        [Effect::Write(n)] => panic!("single independent write {}", n.as_str()),
        _ => panic!("unexpected"),
    }
}

#[test]
fn update_and_create_can_authorize_a_move() {
    move_shape(3, false)
}

#[test]
fn move_source_does_not_depend_on_requirement_order() {
    move_shape(4, true)
}

#[test]
fn a_custom_flag_does_not_authorize_writing_an_absent_resource() {
    let c = explicit_method(
        "PublishWidget",
        &[requirement(3, "publish", Some("name"), None, &[])],
        &[name_request_field(), field_def("allow_missing", 2, 8, &[])],
    );
    let s = registered(c, grants(&["publish"], &[]));
    let step = pending(
        invoke(
            &s,
            "etag.v1.WidgetService/PublishWidget",
            concat(&[str_field(1, CHILD), num(2, 1)]),
        )
        .unwrap(),
    );
    let error = step.resume(row(CHILD, None)).err().unwrap();
    assert_eq!(error.code(), Code::NotFound);
}

#[test]
fn explicit_create_checks_collisions_even_with_an_admin_key() {
    let c = explicit_method(
        "CreateWidget",
        &[requirement(5, "provision", Some("parent"), None, &[])],
        &[
            parent_request_field(),
            field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
            field_def("widget_id", 3, 9, &[]),
        ],
    );
    let s = registered(c, grants(&["provision"], &[]));
    let destination = pending(
        invoke(
            &s,
            "etag.v1.WidgetService/CreateWidget",
            concat(&[str_field(1, TEAM), rec(2, &[]), str_field(3, "w1")]),
        )
        .unwrap(),
    );
    assert!(
        matches!(destination.obligation(), Obligation::Destination { parent, id, .. }
        if parent.as_str() == TEAM && id == "w1")
    );
    let hidden = destination
        .resume(Evidence::Destination(observation(
            &nm(CHILD),
            "r1",
            member(),
        )))
        .err()
        .unwrap();
    assert_eq!(hidden.code(), Code::PermissionDenied);
    assert_eq!(hidden.permission(), "widgets.provision");
    assert_eq!(hidden.resource(), TEAM);
}

#[test]
fn an_in_place_hint_does_not_erase_the_rpc_wildcard() {
    let bytes = api_with_method_custom(standard(&["team"]), vec![], &[]);
    let c = || catalog(&bytes, TEST_SERVICE);
    let s = registered(c(), grants(&["get"], &[]));
    let mut cl = client_for(c(), Retention::Multi);
    let (q, t) = cl
        .dispatch(vec![Name::root()], Profile::ScopedClaims)
        .unwrap();
    let r = s
        .query_permission_contexts(&caller(), &q, &snapshot_current("v1:auth:1:1", 2000))
        .unwrap();
    assert!(cl.receive(t, r.response(), ts(1000, 0)).accepted());
    let ask = call(GET_WIDGET, str_field(1, "companies/me/teams/-/widgets/w1"));
    let advice = cl.at(ts(1000, 0));
    assert!(matches!(
        advice.offer(ask.as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Defer))
    ));
    match advice.offer_with_aliases(
        ask.as_call(),
        &Ceiling::Unrestricted,
        &[AliasHint::InPlace(nm("companies/me"))],
    ) {
        Ok(Offer::Atomic(v)) => assert_eq!(v, Verdict::Defer),
        _ => panic!("unexpected"),
    }
}

#[test]
fn a_shared_parent_does_not_change_singular_item_diagnostics() {
    let c = catalog(include_bytes!("../fixtures/archetypes.pb"), SERVICE);
    let s = registered(c, grants(&[], &["create", "update"]));
    let second = "companies/A/teams/B/widgets/w2";
    let a = update_body(CHILD, &[], None, true);
    let b = update_body(second, &[], None, true);
    let single = pending(invoke(&s, "widgets.v1.WidgetService/UpdateWidget", b.clone()).unwrap())
        .resume(row(second, Some(false)))
        .err()
        .unwrap();
    assert_eq!(single.permission(), "widgets.update");
    let mut step = invoke(
        &s,
        "widgets.v1.WidgetService/BatchUpdateWidgets",
        concat(&[rec(2, &a), rec(2, &b), num(3, 1)]),
    )
    .unwrap();
    let mut requested = Vec::new();
    let e = loop {
        let p = pending(step);
        let name = row_demand(&p).target().as_str().to_string();
        requested.push(name.clone());
        match p.resume(row(&name, Some(name == CHILD))) {
            Err(e) => break e,
            Ok(next) => step = next,
        }
    };
    assert_eq!(e.code(), Code::Aborted);
    assert_eq!(requested, [CHILD, TEAM, second]);
    let v = e.failed_requests();
    assert!(
        v[1].1.wire_eq(&single),
        "requested {:?}, batch[1] {} single {}",
        requested,
        show(&v[1].1),
        show(&single)
    )
}

#[test]
fn unknown_imported_options_degrade_only_one_method() {
    use authz::client::{Client, Features};
    use authz::descriptor::AuthzExtensions;
    let rpc = "ops.v1.Operations/GetOperation";
    let f = proto3_file(
        "ops.proto",
        "ops.v1",
        &[],
        &[
            rec(4, &message_def("Input", &[], &[])),
            rec(4, &message_def("Output", &[], &[])),
            rec(
                6,
                &service_def(
                    "Operations",
                    &[],
                    &[rpc_def(
                        "GetOperation",
                        ".ops.v1.Input",
                        ".ops.v1.Output",
                        &[],
                        &[],
                    )],
                ),
            ),
        ],
    );
    let opt = service_imported(
        DOMAIN,
        &[(
            rpc,
            Some(msg(&[handler_policy("inspect"), num(6, 1)])),
            true,
            false,
        )],
    );
    let db = build_service_with_options(
        "GetWidget",
        standard(&[]),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![f],
        &["ops.proto"],
        rec(3, &opt),
    );
    assert!(Catalog::interpret(&db, TEST_SERVICE).is_err());
    let client = Client::from_descriptors(
        &db,
        TEST_SERVICE,
        AuthzExtensions::REFERENCE,
        Features::Core,
        "s",
        Retention::Multi,
    )
    .unwrap();
    assert!(
        client
            .catalog()
            .method(GET_WIDGET)
            .unwrap()
            .availability(&read_only_ceiling())
            .is_ok()
    );
    assert!(matches!(
        client
            .at(ts(100, 0))
            .offer(call(rpc, vec![]).as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Defer))
    ));
}

#[test]
fn bulk_evidence_cannot_satisfy_an_unregistered_predicate() {
    let s = registered(suite_catalog(), grants(&["search"], &[]));
    let actor = caller().with_grants(ResolvedGrants::Supplement(vec![
        permit(Name::root(), vec![operation_selector("get")])
            .when("other")
            .unwrap(),
    ]));
    let pin = s.pin(&actor, "r1").unwrap();
    assert!(matches!(
        pin.check("widgets.get", Some(&nm(CHILD))),
        Point::Denied(_)
    ));
    let step = pin
        .authorize(call(SUITE_SEARCH, str_field(1, TEAM)).as_call())
        .unwrap();
    let mut f = Facts::unknown();
    f.predicate_result("other", true);
    let next = pending(step).resume(Evidence::Items {
        revision: "r1".into(),
        rows: vec![observation(&nm(CHILD), "r1", Presence::Member(f))],
    });
    let ready = next.unwrap().require_ready().unwrap();
    assert!(
        ready.selected().is_empty(),
        "unregistered conditional get selected a row"
    );
}

#[test]
fn an_inactive_delete_cannot_authorize_a_destructive_effect() {
    let c = explicit_method(
        "InspectWidget",
        &[
            requirement(1, "inspect", Some("name"), None, &[]),
            requirement(4, "delete", Some("name"), None, &[str_field(6, "purge")]),
        ],
        &[name_request_field(), field_def("purge", 2, 8, &[])],
    );
    let s = registered(c, grants(&["inspect"], &[]));
    let r = pending(
        invoke(
            &s,
            "etag.v1.WidgetService/InspectWidget",
            str_field(1, CHILD),
        )
        .unwrap(),
    )
    .resume(row(CHILD, Some(true)))
    .unwrap()
    .require_ready()
    .unwrap();
    assert_eq!(r.plan().unwrap().checks().len(), 1);
    assert!(matches!(r.effects(), [Effect::Read(n)] if n.as_str() == CHILD));
    let denied = invoke(
        &s,
        "etag.v1.WidgetService/InspectWidget",
        concat(&[str_field(1, CHILD), num(2, 1)]),
    )
    .err()
    .unwrap();
    assert_eq!(denied.permission(), "widgets.delete");
}

#[test]
fn a_batch_authorized_at_root_still_observes_missing_aliases() {
    let db = build_service(
        "BatchGetWidgets",
        requirements(&[requirement(1, "readInventory", None, None, &[rec(4, &[])])]),
        &[
            parent_request_field(),
            repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]),
        ],
        "BatchGetWidgetsResponse",
        &[message_def(
            "BatchGetWidgetsResponse",
            &[repeated_field_def(
                "widgets",
                1,
                11,
                &[str_field(6, ".etag.v1.Widget")],
            )],
            &[],
        )],
        &[],
        vec![],
        &[],
    );
    let c = catalog(&db, TEST_SERVICE);
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![authz::policy::Selector::operation(
                "widgets.example/service",
                "readInventory",
            )],
        ),
    );
    let s = registered(c, policy);
    let pin = s.pin(&caller(), "r1").unwrap();
    let result = pin.authorize_with_aliases(
        call("etag.v1.WidgetService/BatchGetWidgets", str_field(2, ALIAS)).as_call(),
        &[Alias::Missing {
            supplied: nm(ALIAS),
        }],
    );
    assert_eq!(result.err().unwrap().code(), Code::NotFound);
}

#[test]
fn a_get_requiring_another_field_cannot_disclose_a_collision() {
    let mut files = base_files();
    files.push(proto3_file(
        "api.proto",
        "etag.v1",
        &["authz/v1/annotations.proto", "google/api/resource.proto"],
        &[
            rec(4, &widget_message()),
            rec(
                4,
                &message_def(
                    "GetWidgetRequest",
                    &[name_request_field(), widget_field("other", 2)],
                    &[],
                ),
            ),
            rec(
                4,
                &message_def(
                    "CreateWidgetRequest",
                    &[
                        parent_request_field(),
                        field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
                        field_def("widget_id", 3, 9, &[]),
                    ],
                    &[],
                ),
            ),
            rec(
                6,
                &service_def(
                    "WidgetService",
                    &[rec(3, &service_options(DOMAIN, true))],
                    &[
                        rpc_def(
                            "GetWidget",
                            ".etag.v1.GetWidgetRequest",
                            ".etag.v1.Widget",
                            &[rec(
                                4,
                                &method_options(requirements(&[
                                    requirement(1, "get", Some("name"), None, &[]),
                                    requirement(1, "compare", Some("other"), None, &[]),
                                ])),
                            )],
                            &[],
                        ),
                        rpc_def(
                            "CreateWidget",
                            ".etag.v1.CreateWidgetRequest",
                            ".etag.v1.Widget",
                            &[rec(4, &method_options(standard(&[])))],
                            &[],
                        ),
                    ],
                ),
            ),
        ],
    ));
    let s = registered(
        catalog(&file_set(&files), TEST_SERVICE),
        grants(&["get", "compare", "create"], &[]),
    );
    let single = invoke(&s, GET_WIDGET, str_field(1, CHILD)).err().unwrap();
    assert_eq!(single.permission(), "widgets.compare");
    let step = pending(
        invoke(
            &s,
            "etag.v1.WidgetService/CreateWidget",
            concat(&[str_field(1, TEAM), rec(2, &[]), str_field(3, "w1")]),
        )
        .unwrap(),
    );
    let e = step
        .resume(Evidence::Destination(observation(
            &nm(CHILD),
            "r1",
            member(),
        )))
        .err()
        .unwrap();
    assert_eq!(e.code(), Code::PermissionDenied);
}

fn outer_wildcard_batch(names: &[&str], permitted: bool) -> Result<Step, Status> {
    let c = explicit_method(
        "RunWidgets",
        &[
            requirement(1, "inspect", Some("first"), None, &[str_field(8, "team")]),
            requirement(1, "get", Some("names[]"), None, &[]),
        ],
        &[
            widget_field("first", 1),
            repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]),
        ],
    );
    let rpc = "etag.v1.WidgetService/RunWidgets";
    let mut h = suite_handlers();
    h.wildcard_gets.push(rpc.into());
    let p = if permitted {
        grants(&["inspect", "get"], &[])
    } else {
        grants(&["inspect"], &[])
    };
    let s = Server::register(
        Store::new(c, p, Projection::Direct).unwrap(),
        h,
        ErrorPolicy::FailClosed,
    )
    .unwrap();
    let mut body = str_field(1, STAR);
    for name in names {
        body.extend(str_field(2, name))
    }
    let step = pending(invoke(&s, rpc, body).unwrap());
    assert!(matches!(step.obligation(), Obligation::Resolve { .. }));
    step.resume(Evidence::Matches {
        revision: "r1".into(),
        rows: vec![observation(&nm(CHILD), "r1", member())],
    })
}

#[test]
fn resolving_an_outer_wildcard_cannot_clear_an_atomic_refusal() {
    assert_eq!(
        outer_wildcard_batch(&[OTHER], false).err().unwrap().code(),
        Code::PermissionDenied
    )
}

#[test]
fn resolving_an_outer_wildcard_does_not_require_an_item_slot() {
    assert_eq!(
        outer_wildcard_batch(&[], true).err().unwrap().code(),
        Code::PermissionDenied
    )
}

#[test]
fn a_wildcard_on_the_operation_does_not_retarget_the_first_item() {
    let r = outer_wildcard_batch(&[OTHER], true)
        .unwrap()
        .require_ready()
        .unwrap();
    match r.effects() {
        [Effect::Read(n)] => assert_eq!(n.as_str(), OTHER),
        _ => panic!("unexpected"),
    }
}
