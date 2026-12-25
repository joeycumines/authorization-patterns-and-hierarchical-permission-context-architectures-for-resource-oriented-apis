//! §4.3 cases where logical checks share physical inputs, or the
//! permissions for one call differ from the method's static description.

use crate::support::{desc::*, *};
use authz::Name;
use authz::client::{AliasHint, Offer, Retention, Verdict};
use authz::context::{Profile, Projection};
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{Ceiling, ErrorPolicy, Facts, Policy, Selector};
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
    // The refusal comes from `second`, but naming `approve` would show that
    // the row the call addresses exists and passes (§4.3).
    let e = next.resume(row(OTHER, Some(false))).err().unwrap();
    assert_eq!(e.permission(), "widgets.inspect");
    assert_eq!(e.resource(), CHILD);
}

/// §4.3: a caller who can list a collection can observe that a member of it is
/// absent. The row that `ListWidgets` needs is a team, so `ListTeams` decides.
#[test]
fn listing_teams_tells_that_a_named_team_is_absent() {
    const TEAM_TYPE: &str = "widgets.example/Team";
    let team = message_def(
        "Team",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options(TEAM_TYPE, "companies/{company}/teams/{team}", "teams"),
        )],
    );
    let lists = |plural: &str, noun: &str, child: &str| {
        let request = field_def("parent", 1, 9, &[rec(8, &child_reference(child))]);
        let items = repeated_field_def(plural, 1, 11, &[str_field(6, &format!(".etag.v1.{noun}"))]);
        let rpc = format!("List{noun}s");
        let messages = [
            rec(4, &message_def(&format!("{rpc}Request"), &[request], &[])),
            rec(4, &message_def(&format!("{rpc}Response"), &[items], &[])),
        ];
        let method = rpc_def(
            &rpc,
            &format!(".etag.v1.{rpc}Request"),
            &format!(".etag.v1.{rpc}Response"),
            &[rec(4, &method_options(standard(&[])))],
            &[],
        );
        (messages, method)
    };
    let (team_messages, list_teams) = lists("teams", "Team", TEAM_TYPE);
    let (widget_messages, list_widgets) = lists("widgets", "Widget", TYPE);
    let service = service_def(
        "WidgetService",
        &[rec(3, &service_options(DOMAIN, true))],
        &[list_teams, list_widgets],
    );
    let mut parts = vec![rec(4, &team), rec(4, &widget_message())];
    parts.extend(team_messages);
    parts.extend(widget_messages);
    parts.push(rec(6, &service));
    let mut files = base_files();
    files.push(proto3_file(
        "api.proto",
        "etag.v1",
        &["authz/v1/annotations.proto", "google/api/resource.proto"],
        &parts,
    ));
    let bytes = file_set(&files);
    let ask = |teams: bool, state| {
        let mut policy = grants(&[], &["list"]);
        if teams {
            let list = Selector::operation(TEAM_TYPE, "list");
            policy.assign_subject("alice", permit(nm("companies/A"), vec![list]));
        }
        let s = registered(catalog(&bytes, TEST_SERVICE), policy);
        let list = invoke(&s, "etag.v1.WidgetService/ListWidgets", str_field(1, DEST));
        let step = pending(list.unwrap());
        assert_eq!(row_demand(&step).target().as_str(), DEST);
        step.resume(row(DEST, state)).err().map(|e| e.code())
    };
    assert_eq!(ask(true, None), Some(Code::NotFound));
    assert_eq!(ask(false, None), Some(Code::PermissionDenied));
    // A row that exists and fails is a denial, whoever may see it.
    assert_eq!(ask(true, Some(false)), Some(Code::PermissionDenied));
    assert_eq!(ask(true, Some(true)), None);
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

/// §4.3: a custom method addresses its first requirement, but the call's effect
/// is on what it creates. The widget read through a wildcard changes neither.
#[test]
fn a_wildcard_read_beside_a_creation_leaves_the_creation_as_the_effect() {
    let destination = field_def(
        "destination_parent",
        2,
        9,
        &[rec(8, &child_reference(TYPE))],
    );
    let c = explicit_method(
        "CopyWidget",
        &[
            requirement(1, "get", Some("name"), None, &[str_field(8, "team")]),
            requirement(2, "create", Some("destination_parent"), None, &[]),
        ],
        &[name_request_field(), destination],
    );
    let rpc = "etag.v1.WidgetService/CopyWidget";
    let mut handlers = suite_handlers();
    handlers.wildcard_gets.push(rpc.into());
    let store = Store::new(c, grants(&["get", "create"], &[]), Projection::Direct).unwrap();
    let s = Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap();
    let body = concat(&[str_field(1, STAR), str_field(2, DEST)]);
    let found = pending(invoke(&s, rpc, body).unwrap())
        .resume(Evidence::Matches {
            revision: "r1".into(),
            rows: vec![observation(&nm(CHILD), "r1", member())],
        })
        .unwrap();
    let copy = nm(&format!("{DEST}/widgets/w9"));
    let team = pending(found).resume(row(DEST, Some(true))).unwrap();
    let ready = pending(team)
        .resume(Evidence::Destination(observation(
            &copy,
            "r1",
            Presence::Absent,
        )))
        .unwrap()
        .require_ready()
        .unwrap();
    match ready.effects() {
        [Effect::Write(created)] => assert!(*created == copy),
        _ => panic!("the call creates one widget"),
    }
}

/// §4.3: within a refusal the order is that of the declaration. No access class
/// outranks another (§3.2), so a custom method is about its first requirement.
#[test]
fn a_custom_method_addresses_the_field_of_its_first_requirement() {
    let refusal = |reverse: bool, row_of: &str, state| {
        let mut rs = vec![
            requirement(2, "create", Some("destination_parent"), None, &[]),
            requirement(4, "delete", Some("name"), None, &[]),
        ];
        if reverse {
            rs.reverse()
        }
        let destination = field_def(
            "destination_parent",
            2,
            9,
            &[rec(8, &child_reference(TYPE))],
        );
        let c = explicit_method("MoveWidget", &rs, &[name_request_field(), destination]);
        let s = registered(c, grants(&[], &["create", "delete"]));
        let mut step = invoke(&s, MOVE, concat(&[str_field(1, CHILD), str_field(2, DEST)]));
        loop {
            let p = pending(step.unwrap());
            let name = row_demand(&p).target().as_str().to_string();
            let own = if name == row_of { state } else { Some(true) };
            step = p.resume(row(&name, own));
            if let Err(status) = &step {
                return show(status);
            }
        }
    };
    // Both rows are hidden from this caller, so an absent one and a denied one
    // give one answer, and it names the first requirement.
    for state in [None, Some(false)] {
        for row_of in [CHILD, DEST] {
            assert_eq!(
                refusal(false, row_of, state),
                format!("PermissionDenied widgets.create {DEST}")
            );
            assert_eq!(
                refusal(true, row_of, state),
                format!("PermissionDenied widgets.delete {CHILD}")
            );
        }
    }
}

/// §4.3: where no requirement explains a refusal, it names the first permission
/// that every call needs on the addressed target. A conditional one is no such
/// permission, even if it comes first and this call needs it.
#[test]
fn an_ambiguous_custom_call_reports_its_first_unconditional_permission() {
    let team = || str_field(8, "team");
    let c = explicit_method(
        "InspectWidget",
        &[
            requirement(
                1,
                "peek",
                Some("name"),
                None,
                &[team(), str_field(6, "deep")],
            ),
            requirement(1, "scan", Some("name"), None, &[team()]),
        ],
        &[name_request_field(), field_def("deep", 2, 8, &[])],
    );
    let rpc = "etag.v1.WidgetService/InspectWidget";
    let mut handlers = suite_handlers();
    handlers.wildcard_gets.push(rpc.into());
    let store = Store::new(c, grants(&["peek", "scan"], &[]), Projection::Direct).unwrap();
    let s = Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap();
    for deep in [0, 1] {
        let mut step = invoke(&s, rpc, concat(&[str_field(1, STAR), num(2, deep)]));
        let refused = loop {
            match step {
                Err(status) => break status,
                Ok(next) => {
                    step = pending(next).resume(Evidence::Matches {
                        revision: "r1".into(),
                        rows: vec![
                            observation(&nm(CHILD), "r1", member()),
                            observation(&nm(OTHER), "r1", member()),
                        ],
                    });
                }
            }
        };
        assert_eq!(
            show(&refused),
            format!("PermissionDenied widgets.scan {STAR}")
        );
    }
}

/// §4.3: a denial that grants settle by themselves stands, whether or not the
/// row exists. Only a requirement that needs the row's attributes gives way to
/// `List` on its parent, and then for every field that names an absent row.
#[test]
fn an_absent_second_resource_is_not_found_only_where_its_row_mattered() {
    let compare = |p: Policy| {
        let mut files = base_files();
        let get = requirements(&[
            requirement(1, "get", Some("name"), None, &[]),
            requirement(1, "compare", Some("other"), None, &[]),
        ]);
        let request = [name_request_field(), widget_field("other", 2)];
        let widgets = repeated_field_def("widgets", 1, 11, &[str_field(6, ".etag.v1.Widget")]);
        let rpc = |name: &str, output: &str, authz| {
            rpc_def(
                name,
                &format!(".etag.v1.{name}Request"),
                output,
                &[rec(4, &method_options(authz))],
                &[],
            )
        };
        let service = service_def(
            "WidgetService",
            &[rec(3, &service_options(DOMAIN, true))],
            &[
                rpc("GetWidget", ".etag.v1.Widget", get),
                rpc("ListWidgets", ".etag.v1.ListWidgetsResponse", standard(&[])),
            ],
        );
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[
                rec(4, &widget_message()),
                rec(4, &message_def("GetWidgetRequest", &request, &[])),
                rec(
                    4,
                    &message_def("ListWidgetsRequest", &[parent_request_field()], &[]),
                ),
                rec(4, &message_def("ListWidgetsResponse", &[widgets], &[])),
                rec(6, &service),
            ],
        ));
        let s = registered(catalog(&file_set(&files), TEST_SERVICE), p);
        let body = concat(&[str_field(1, CHILD), str_field(2, OTHER)]);
        let (mut step, mut read) = (invoke(&s, GET_WIDGET, body), Vec::new());
        loop {
            let p = match step {
                Err(status) => return (read, show(&status)),
                Ok(step) => pending(step),
            };
            let name = row_demand(&p).target().as_str().to_string();
            step = p.resume(row(&name, (name == CHILD).then_some(true)));
            read.push(name);
        }
    };
    let denied = format!("PermissionDenied widgets.compare {OTHER}");
    // No grant could allow `compare`, so no row is read.
    let unread = compare(grants(&["get", "list"], &[]));
    assert_eq!(unread, (vec![], denied.clone()));
    // The row would have decided, and a caller who can list may learn of it.
    let (read, answer) = compare(grants(&["get", "list"], &["compare"]));
    assert!(read.iter().any(|name| name == OTHER));
    assert!(answer.starts_with("NotFound"), "{answer}");
    let (_, unlisted) = compare(grants(&["get"], &["compare"]));
    assert_eq!(unlisted, denied);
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

/// A CREATE permission on the service or on a resource's own name has no
/// collection to create in, so there is no destination to look at.
#[test]
fn a_create_permission_on_the_service_asks_for_no_destination() {
    let service = explicit_method(
        "ProvisionQuota",
        &[requirement(
            2,
            "provision",
            None,
            None,
            &[rec(4, &msg(&[]))],
        )],
        &[],
    );
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![Selector::operation("widgets.example/service", "provision")],
        ),
    );
    let ready = invoke(
        &registered(service, policy),
        "etag.v1.WidgetService/ProvisionQuota",
        Vec::new(),
    )
    .unwrap()
    .require_ready()
    .unwrap();
    assert!(matches!(ready.effects(), [Effect::Write(name)] if name.is_root()));
}

/// §4.2 lets the root carry a permission of any type. Only a top-level
/// resource is created under it, so only that has a name to look at.
#[test]
fn a_create_permission_on_the_root_asks_only_for_a_top_level_name() {
    let import = |pattern| {
        let bytes = build_service_with_widget(
            message_def(
                "Widget",
                &[field_def("name", 1, 9, &[])],
                &[rec(7, &resource_options(TYPE, pattern, "widgets"))],
            ),
            "ImportWidgets",
            requirements(&[requirement(
                2,
                "import",
                None,
                Some(TYPE),
                &[rec(4, &msg(&[]))],
            )]),
            &[],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
            rec(3, &service_options("widgets.example", false)),
        );
        let mut policy = Policy::new();
        let selector = Selector::operation(TYPE, "import");
        policy.assign_subject("alice", permit(Name::root(), vec![selector]));
        let server = registered(catalog(&bytes, TEST_SERVICE), policy);
        invoke(&server, "etag.v1.WidgetService/ImportWidgets", Vec::new()).unwrap()
    };
    let nested = import("companies/{company}/widgets/{widget}");
    let ready = nested.require_ready().unwrap();
    assert!(matches!(ready.effects(), [Effect::Write(name)] if name.is_root()));
    let top = pending(import("widgets/{widget}"));
    assert!(matches!(
        top.obligation(),
        Obligation::Destination { parent, .. } if parent.is_root()
    ));
}

const ARRANGE: &str = "etag.v1.WidgetService/ArrangeWidget";
const NOTE: &str = "widgets.example/Note";

/// A custom method over widgets and notes, and a caller holding every key.
fn arrange(rs: &[Vec<u8>]) -> Server {
    let bytes = build_service(
        "ArrangeWidget",
        requirements(rs),
        &[
            name_request_field(),
            field_def("new_name", 2, 9, &[rec(8, &resource_reference(TYPE))]),
            field_def("parent", 3, 9, &[rec(8, &child_reference(TYPE))]),
            field_def("note", 4, 9, &[rec(8, &resource_reference(NOTE))]),
            field_def("note_parent", 5, 9, &[rec(8, &child_reference(NOTE))]),
        ],
        "Widget",
        &[message_def(
            "Note",
            &[field_def("name", 1, 9, &[])],
            &[rec(
                7,
                &resource_options(
                    NOTE,
                    "companies/{company}/teams/{team}/notes/{note}",
                    "notes",
                ),
            )],
        )],
        &[],
        vec![],
        &[],
    );
    let mut selectors = Vec::new();
    for class in [
        AccessClass::Create,
        AccessClass::Update,
        AccessClass::Delete,
        AccessClass::Execute,
    ] {
        selectors.push(Selector::class(TYPE, class));
        selectors.push(Selector::class(NOTE, class));
    }
    let mut policy = Policy::new();
    policy.assign_subject("alice", permit(Name::root(), selectors));
    registered(catalog(&bytes, TEST_SERVICE), policy)
}

/// What the call may do when every row it names exists and every name it
/// creates is free, with the names it asked about.
fn arranged(rs: &[Vec<u8>], body: &[Vec<u8>]) -> (Vec<String>, String) {
    let mut step = invoke(&arrange(rs), ARRANGE, concat(body)).unwrap();
    let mut asked = Vec::new();
    loop {
        let task = match step {
            Step::Pending(task) => task,
            Step::Ready(ready) => {
                let effect = match ready.effects() {
                    [Effect::Write(name)] => format!("write {name}"),
                    [Effect::Delete(name)] => format!("delete {name}"),
                    [
                        Effect::Move {
                            source,
                            destination,
                        },
                    ] => format!("move {source} {destination}"),
                    [Effect::WriteAndCreate { target, created }] => {
                        format!("write {target} create {created}")
                    }
                    [Effect::DeleteAndCreate { target, created }] => {
                        format!("delete {target} create {created}")
                    }
                    _ => panic!("unexpected effects"),
                };
                return (asked, effect);
            }
        };
        let evidence = match task.obligation() {
            Obligation::Read(demand) => {
                asked.push(text(demand.target().as_str()));
                Evidence::Row(observation(demand.target(), "r1", member()))
            }
            Obligation::Destination {
                parent,
                id,
                patterns,
                ..
            } => {
                let id = if id.is_empty() { "new" } else { id };
                let name = ["widgets", "notes"]
                    .iter()
                    .map(|kind| nm(&format!("{parent}/{kind}/{id}")))
                    .find(|name| patterns.iter().any(|p| p.matches(name)))
                    .unwrap();
                asked.push(format!("{name}?"));
                Evidence::Destination(observation(&name, "r1", Presence::Absent))
            }
            _ => panic!("unexpected obligation"),
        };
        step = task.resume(evidence).unwrap();
    }
}

#[test]
fn a_custom_creation_is_released_beside_what_else_the_call_changes() {
    let new = "companies/A/teams/B2/widgets/w9";
    let note = "companies/A/teams/B/notes/n1";
    let create = |field| requirement(2, "create", Some(field), None, &[]);
    let update = |field| requirement(3, "update", Some(field), None, &[]);
    let delete = |field| requirement(4, "delete", Some(field), None, &[]);
    let guard = requirement(3, "setOwner", Some("parent"), None, &[]);
    for (rs, body, asked, effect) in [
        // The name to create is the destination, not a collection.
        (
            vec![create("name")],
            vec![str_field(1, CHILD)],
            vec![format!("{CHILD}?")],
            format!("write {CHILD}"),
        ),
        (
            vec![delete("name"), create("new_name")],
            vec![str_field(1, CHILD), str_field(2, new)],
            vec![text(CHILD), format!("{new}?")],
            format!("move {CHILD} {new}"),
        ),
        // An upsert on one name may find it taken.
        (
            vec![update("name"), create("name")],
            vec![str_field(1, CHILD)],
            vec![text(CHILD)],
            format!("write {CHILD}"),
        ),
        // A guard on the collection adds no target.
        (
            vec![guard, create("parent")],
            vec![str_field(3, DEST)],
            vec![text(DEST), format!("{DEST}/widgets/new?")],
            format!("write {DEST}/widgets/new"),
        ),
        // Another type, or another collection, is an independent target.
        (
            vec![delete("name"), create("note_parent")],
            vec![str_field(1, CHILD), str_field(5, TEAM)],
            vec![text(CHILD), format!("{TEAM}/notes/new?")],
            format!("delete {CHILD} create {TEAM}/notes/new"),
        ),
        (
            vec![create("parent"), update("note")],
            vec![str_field(3, DEST), str_field(4, note)],
            vec![text(note), format!("{DEST}/widgets/new?")],
            format!("write {note} create {DEST}/widgets/new"),
        ),
        // Any change beside a creation is one, whatever its class.
        (
            vec![
                create("note_parent"),
                requirement(6, "run", Some("name"), None, &[]),
            ],
            vec![str_field(1, CHILD), str_field(5, TEAM)],
            vec![text(CHILD), format!("{TEAM}/notes/new?")],
            format!("write {CHILD} create {TEAM}/notes/new"),
        ),
        // A guard declared before the update does not stand in for it.
        (
            vec![
                requirement(3, "setOwner", Some("parent"), None, &[]),
                update("name"),
                create("parent"),
            ],
            vec![str_field(1, CHILD), str_field(3, DEST)],
            vec![text(CHILD), format!("{DEST}/widgets/new?")],
            format!("move {CHILD} {DEST}/widgets/new"),
        ),
        // One name replaced in one operation, so it may be taken.
        (
            vec![delete("name"), create("name")],
            vec![str_field(1, CHILD)],
            vec![text(CHILD)],
            format!("delete {CHILD} create {CHILD}"),
        ),
        (
            vec![delete("parent"), create("note_parent")],
            vec![str_field(3, DEST), str_field(5, TEAM)],
            vec![text(DEST), format!("{TEAM}/notes/new?")],
            format!("delete {DEST} create {TEAM}/notes/new"),
        ),
    ] {
        assert_eq!(arranged(&rs, &body), (asked, effect));
    }
}

/// §3.4 keeps these out of names, so no host could say whether one is taken.
/// A caller without the permission learns nothing about the ID.
#[test]
fn an_impossible_chosen_id_is_an_invalid_argument() {
    let bytes = build_service(
        "CreateWidget",
        standard(&[]),
        &[
            field_def("parent", 1, 9, &[rec(8, &child_reference(TYPE))]),
            field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
            field_def("widget_id", 3, 9, &[]),
        ],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    let create = "etag.v1.WidgetService/CreateWidget";
    let mut policy = Policy::new();
    let selector = Selector::class(TYPE, AccessClass::Create);
    policy.assign_subject("alice", permit(Name::root(), vec![selector]));
    let holder = registered(catalog(&bytes, TEST_SERVICE), policy);
    let other = registered(catalog(&bytes, TEST_SERVICE), Policy::new());
    let long = "w".repeat(65_536);
    for id in ["-", ".", "..", "a/b", "a\\b", "%2F", &long] {
        let body = concat(&[str_field(1, TEAM), str_field(3, id)]);
        let code = |server| invoke(server, create, body.clone()).err().unwrap().code();
        assert_eq!(code(&holder), Code::InvalidArgument, "{id:.9}");
        assert_eq!(code(&other), Code::PermissionDenied, "{id:.9}");
    }
    // The longest name that there can be under this parent.
    let longest = "w".repeat(65_536 - TEAM.len() - "/widgets/".len());
    let body = concat(&[str_field(1, TEAM), str_field(3, &longest)]);
    let step = pending(invoke(&holder, create, body).unwrap());
    assert!(matches!(step.obligation(), Obligation::Destination { .. }));
}

/// §4.2 lets requirements define an upsert. Without the creation an absent
/// resource stays an error, as it does for a standard update.
#[test]
fn a_custom_update_that_also_creates_its_target_is_an_upsert() {
    let update = requirement(3, "update", Some("name"), None, &[]);
    let own = requirement(2, "create", Some("name"), None, &[]);
    let parent = requirement(2, "create", Some("name"), None, &[int_field(9, 1)]);
    let absent = |rs: &[Vec<u8>]| {
        let step = pending(invoke(&arrange(rs), ARRANGE, str_field(1, CHILD)).unwrap());
        step.resume(row(CHILD, None))
    };
    for creation in [own, parent] {
        let ready = absent(&[update.clone(), creation])
            .unwrap()
            .require_ready()
            .unwrap();
        assert!(matches!(ready.effects(), [Effect::Write(name)] if *name == nm(CHILD)));
    }
    assert_eq!(absent(&[update]).err().unwrap().code(), Code::NotFound);
}

#[test]
fn a_named_creation_hides_a_taken_name_from_a_caller_who_cannot_see_it() {
    let step = pending(
        invoke(
            &arrange(&[requirement(2, "create", Some("name"), None, &[])]),
            ARRANGE,
            str_field(1, CHILD),
        )
        .unwrap(),
    );
    let denied = step
        .resume(Evidence::Destination(observation(
            &nm(CHILD),
            "r1",
            member(),
        )))
        .err()
        .unwrap();
    assert_eq!(denied.code(), Code::PermissionDenied);
    assert_eq!(denied.permission(), "widgets.create");
    assert_eq!(denied.resource(), CHILD);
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
    // The parent's row settles the second item. Its own cannot change what is
    // reported, so it is not read (§4.3).
    assert_eq!(requested, [CHILD, TEAM]);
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

/// `CreateWidget` beside the reads that could show the caller a taken name.
fn create_beside(get: &[Vec<u8>], list: &[Vec<u8>]) -> Catalog {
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
                &message_def("ListWidgetsRequest", &[parent_request_field()], &[]),
            ),
            rec(
                4,
                &message_def(
                    "ListWidgetsResponse",
                    &[repeated_field_def(
                        "widgets",
                        1,
                        11,
                        &[str_field(6, ".etag.v1.Widget")],
                    )],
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
                            &[rec(4, &method_options(requirements(get)))],
                            &[],
                        ),
                        rpc_def(
                            "ListWidgets",
                            ".etag.v1.ListWidgetsRequest",
                            ".etag.v1.ListWidgetsResponse",
                            &[rec(4, &method_options(requirements(list)))],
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
    catalog(&file_set(&files), TEST_SERVICE)
}

/// What a caller with these grants learns by creating a widget whose name is
/// taken. `enter` is a permission on the service itself.
fn collision(catalog: Catalog, held: &[&str], owned: &[&str], enter: bool) -> Code {
    let mut policy = grants(held, owned);
    if enter {
        let selector = Selector::operation("widgets.example/service", "enter");
        policy.assign_subject("alice", permit(Name::root(), vec![selector]));
    }
    let server = registered(catalog, policy);
    let body = concat(&[str_field(1, TEAM), rec(2, &[]), str_field(3, "w1")]);
    let step = invoke(&server, "etag.v1.WidgetService/CreateWidget", body).unwrap();
    let mut facts = Facts::unknown();
    facts.predicate_result("owner", true);
    let taken = observation(&nm(CHILD), "r1", Presence::Member(facts));
    let refusal = pending(step).resume(Evidence::Destination(taken)).err();
    refusal.unwrap().code()
}

/// AIP-133 answers ALREADY_EXISTS only to a caller who could have seen the
/// resource. One method has to show it, with all of its requirements.
#[test]
fn a_collision_is_shown_only_by_a_read_that_holds_as_a_whole() {
    let get = || requirement(1, "get", Some("name"), None, &[]);
    let list = || requirement(1, "list", Some("parent"), None, &[]);
    let enter = || requirement(1, "enter", None, None, &[rec(4, &[])]);
    let guarded_get = || create_beside(&[enter(), get()], &[list()]);
    let guarded_list = || create_beside(&[get()], &[list(), enter()]);
    let (hidden, shown) = (Code::PermissionDenied, Code::AlreadyExists);
    for (catalog, held, owned, enter, expected) in [
        (guarded_get(), &["create"][..], &[][..], true, hidden),
        (guarded_get(), &["create", "get"], &[], true, shown),
        (guarded_get(), &["create", "get"], &[], false, hidden),
        (guarded_get(), &["create"], &["get"], true, shown),
        (guarded_get(), &["create"], &["get"], false, hidden),
        (guarded_get(), &["create", "list"], &[], false, shown),
        (guarded_list(), &["create", "list"], &[], true, shown),
        (guarded_list(), &["create", "list"], &[], false, hidden),
        (guarded_list(), &["create", "get"], &[], false, shown),
        // Half of each read is not one read.
        (guarded_get(), &["create"], &[], true, hidden),
        (guarded_list(), &["create"], &[], true, hidden),
    ] {
        let label = format!("{held:?} {owned:?} {enter}");
        assert_eq!(collision(catalog, held, owned, enter), expected, "{label}");
    }
}

/// A caller who may see an absent widget only on a condition is told that it
/// is absent if a List of its collection would show the same (§4.3).
#[test]
fn an_absence_is_shown_only_by_a_list_that_holds_as_a_whole() {
    let get = [requirement(
        1,
        "get",
        Some("name"),
        None,
        &[str_field(8, "team")],
    )];
    let list = || requirement(1, "list", Some("parent"), None, &[]);
    let enter = || requirement(1, "enter", None, None, &[rec(4, &[])]);
    let reply = |lists: &[Vec<u8>], held: &[&str], enters: bool, name: &str| {
        let mut policy = grants(held, &["get"]);
        if enters {
            let selector = Selector::operation("widgets.example/service", "enter");
            policy.assign_subject("alice", permit(Name::root(), vec![selector]));
        }
        let server = registered(create_beside(&get, lists), policy);
        let step = pending(invoke(&server, GET_WIDGET, str_field(1, name)).unwrap());
        let absent = if name == STAR {
            Evidence::Matches {
                revision: "r1".into(),
                rows: vec![],
            }
        } else {
            row(name, None)
        };
        step.resume(absent).err().unwrap().code()
    };
    for name in [CHILD, STAR] {
        for (lists, held, enters, expected) in [
            (vec![list()], &["list"][..], false, Code::NotFound),
            (vec![list()], &[], false, Code::PermissionDenied),
            (vec![list(), enter()], &["list"], true, Code::NotFound),
            (
                vec![list(), enter()],
                &["list"],
                false,
                Code::PermissionDenied,
            ),
            (
                vec![enter(), list()],
                &["list"],
                false,
                Code::PermissionDenied,
            ),
            (vec![enter(), list()], &[], true, Code::PermissionDenied),
        ] {
            let got = reply(&lists, held, enters, name);
            let count = lists.len();
            assert_eq!(got, expected, "{name} {count} {held:?} {enters}");
        }
    }
}

#[test]
fn a_get_requiring_another_field_cannot_disclose_a_collision() {
    let get = [
        requirement(1, "get", Some("name"), None, &[]),
        requirement(1, "compare", Some("other"), None, &[]),
    ];
    let list = [requirement(1, "list", Some("parent"), None, &[])];
    let s = registered(
        create_beside(&get, &list),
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

/// §4.3: an unknown alias and one whose target the caller may not see give the
/// same status, also where only the items of the batch are refused.
#[test]
fn a_refused_batch_does_not_show_that_a_hidden_alias_led_somewhere() {
    let c = explicit_method(
        "RunWidgets",
        &[
            requirement(1, "inspect", Some("first"), None, &[]),
            requirement(1, "get", Some("names[]"), None, &[]),
        ],
        &[
            widget_field("first", 1),
            repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]),
        ],
    );
    let mut p = Policy::new();
    p.assign_subject(
        "alice",
        permit(nm(CHILD), vec![operation_selector("inspect")]),
    );
    let s = registered(c, p);
    let refusal = |alias: Alias, names: &[&str]| {
        let mut body = str_field(1, ALIAS);
        for name in names {
            body.extend(str_field(2, name));
        }
        let request = call("etag.v1.WidgetService/RunWidgets", body);
        let step = s
            .pin(&caller(), "r1")
            .unwrap()
            .authorize_with_aliases(request.as_call(), &[alias]);
        show(&step.err().unwrap())
    };
    let leading = |visibility| Alias::Resolved {
        supplied: nm(ALIAS),
        target: nm(CHILD),
        visibility,
    };
    for names in [&[][..], &[OTHER], &[CHILD, OTHER]] {
        let unknown = Alias::Missing {
            supplied: nm(ALIAS),
        };
        let denied = format!("PermissionDenied widgets.inspect {ALIAS}");
        assert_eq!(refusal(unknown, names), denied);
        assert_eq!(refusal(leading(Visibility::Hidden), names), denied);
        // The caller knows where its own alias leads, and learns no more.
        assert_eq!(
            refusal(leading(Visibility::OwnResource), names),
            "PermissionDenied widgets.inspect "
        );
    }
}

/// A batch of moves holds each item to what the move alone would ask (§4.3).
#[test]
fn each_item_of_a_custom_batch_checks_the_name_it_creates() {
    let item = message_def(
        "MoveItem",
        &[
            name_request_field(),
            field_def(
                "destination_parent",
                2,
                9,
                &[rec(8, &child_reference(TYPE))],
            ),
        ],
        &[],
    );
    let bytes = build_service(
        "MoveWidgets",
        requirements(&[
            requirement(4, "delete", Some("moves[].name"), None, &[]),
            requirement(2, "create", Some("moves[].destination_parent"), None, &[]),
        ]),
        &[repeated_field_def(
            "moves",
            1,
            11,
            &[str_field(6, ".etag.v1.MoveItem")],
        )],
        "Widget",
        &[item],
        &[],
        vec![],
        &[],
    );
    let s = registered(
        catalog(&bytes, TEST_SERVICE),
        grants(&["delete", "create"], &[]),
    );
    let moves = [CHILD, OTHER].map(|name| {
        let fields = [str_field(1, name), str_field(2, DEST)];
        rec(1, &concat(&fields))
    });
    let run = |taken: Option<&str>| {
        let rpc = "etag.v1.WidgetService/MoveWidgets";
        let mut step = invoke(&s, rpc, concat(&moves))?;
        loop {
            let task = match step {
                Step::Ready(ready) => return Ok(ready),
                Step::Pending(task) => task,
            };
            let evidence = match task.obligation() {
                Obligation::Read(demand) => row(demand.target().as_str(), Some(true)),
                Obligation::Destination { parent, item, .. } => {
                    let name = format!("{parent}/widgets/new{}", item.unwrap());
                    let presence = if taken == Some(name.as_str()) {
                        member()
                    } else {
                        Presence::Absent
                    };
                    Evidence::Destination(observation(&nm(&name), "r1", presence))
                }
                _ => panic!("a move asks for its source and destination"),
            };
            step = task.resume(evidence)?;
        }
    };
    let created = |i: usize| nm(&format!("{DEST}/widgets/new{i}"));
    let ready = run(None).unwrap_or_else(|e: Status| panic!("{}", show(&e)));
    let sources = [CHILD, OTHER].map(nm);
    assert_eq!(ready.effects().len(), 2);
    for (i, effect) in ready.effects().iter().enumerate() {
        assert!(matches!(effect, Effect::Move { source, destination }
            if *source == sources[i] && *destination == created(i)));
    }
    let taken = run(Some(created(1).as_str())).err().unwrap();
    assert_eq!(taken.code(), Code::PermissionDenied, "no item is named");
    assert_eq!(taken.resource(), "");
}
