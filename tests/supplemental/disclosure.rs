//! §4.3: which denial a refusal reports. The expected replies are worked out
//! here from the text of the section, over every small policy, and compared
//! with what a call says once the host has answered all it asked for.

use crate::batch::api;
use crate::support::{desc::*, *};
use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::Catalog;
use authz::policy::{ErrorPolicy, Facts, Policy, Selector};
use authz::server::*;
use authz::store::Store;

const SERVICE: &str = "etag.v1.WidgetService";
const GET: &str = "etag.v1.WidgetService/GetWidget";
const FIRST: &str = "companies/A/teams/B/widgets/w1";
const SECOND: &str = "companies/A/teams/B/widgets/w2";
const TWIN: &str = "companies/A/teams/C/widgets/w1";
const LATEST: &str = "companies/A/teams/B/widgets/latest";
const ANY_TEAM: &str = "companies/A/teams/-/widgets/w1";

/// What the caller holds for one key.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Held {
    Nowhere,
    Everywhere,
    OnFirst,
    OnSecond,
    WhereOwner,
}

const HELD: [Held; 5] = [
    Held::Nowhere,
    Held::Everywhere,
    Held::OnFirst,
    Held::OnSecond,
    Held::WhereOwner,
];

/// How `name` is written, and what the lookup finds. A row is `Some(owned)`.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Lookup {
    Direct(Option<bool>),
    UnknownAlias,
    HiddenAlias(Option<bool>),
    Wildcard(Option<bool>),
    Twins,
}

const LOOKUPS: [Lookup; 11] = [
    Lookup::Direct(None),
    Lookup::Direct(Some(false)),
    Lookup::Direct(Some(true)),
    Lookup::UnknownAlias,
    Lookup::HiddenAlias(None),
    Lookup::HiddenAlias(Some(false)),
    Lookup::HiddenAlias(Some(true)),
    Lookup::Wildcard(None),
    Lookup::Wildcard(Some(false)),
    Lookup::Wildcard(Some(true)),
    Lookup::Twins,
];

impl Lookup {
    fn supplied(self) -> &'static str {
        match self {
            Self::Direct(_) => FIRST,
            Self::UnknownAlias | Self::HiddenAlias(_) => LATEST,
            Self::Wildcard(_) | Self::Twins => ANY_TEAM,
        }
    }
    fn row(self) -> Option<bool> {
        match self {
            Self::Direct(row) | Self::HiddenAlias(row) | Self::Wildcard(row) => row,
            Self::UnknownAlias => None,
            Self::Twins => Some(true),
        }
    }
}

/// `inspect` and `approve` are on `name`, `compare` is on `other`.
const KEYS: [&str; 3] = ["inspect", "approve", "compare"];
const ORDERS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

fn on_name(key: usize) -> bool {
    key != 2
}

fn service(order: [usize; 3], wildcard: bool) -> Catalog {
    let vars = if wildcard {
        vec![str_field(8, "team")]
    } else {
        vec![]
    };
    let declared = order.map(|key| {
        if on_name(key) {
            requirement(1, KEYS[key], Some("name"), None, &vars)
        } else {
            requirement(1, KEYS[key], Some("other"), None, &[])
        }
    });
    let other = field_def("other", 2, 9, &[rec(8, &resource_reference(TYPE))]);
    catalog(
        &build_service(
            "GetWidget",
            requirements(&declared),
            &[name_request_field(), other],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ),
        SERVICE,
    )
}

fn server(order: [usize; 3], wildcard: bool, held: [Held; 3]) -> Server {
    let mut policy = Policy::new();
    for (key, held) in KEYS.iter().zip(held) {
        let at = |scope: Name| permit(scope, vec![operation_selector(key)]);
        let grant = match held {
            Held::Nowhere => continue,
            Held::Everywhere => at(Name::root()),
            Held::OnFirst => at(nm(FIRST)),
            Held::OnSecond => at(nm(SECOND)),
            Held::WhereOwner => at(Name::root()).when("owner").unwrap(),
        };
        policy.assign_subject("alice", grant);
    }
    let mut handlers = suite_handlers();
    handlers.wildcard_gets.push(GET.into());
    let store = Store::new(
        service(order, wildcard),
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    );
    Server::register(store.unwrap(), handlers, ErrorPolicy::FailClosed).unwrap()
}

#[derive(PartialEq, Debug)]
enum Reply {
    Ready,
    Failed(Code, String, String),
}

fn denied(key: usize, resource: &str) -> Reply {
    let key = format!("widgets.{}", KEYS[key]);
    Reply::Failed(Code::PermissionDenied, key, resource.into())
}

fn holds(held: Held, name: &str, row: Option<bool>) -> bool {
    match held {
        Held::Nowhere => false,
        Held::Everywhere => true,
        Held::OnFirst => name == FIRST,
        Held::OnSecond => name == SECOND,
        Held::WhereOwner => row == Some(true),
    }
}

/// The reply §4.3 asks for. No read of this service shows its widgets, so an
/// absence may be told only to a caller whose grants allow every candidate.
fn expected(
    order: [usize; 3],
    held: [Held; 3],
    lookup: Lookup,
    other: (&str, Option<bool>),
) -> Reply {
    let supplied = lookup.supplied();
    let direct = matches!(lookup, Lookup::Direct(_));
    let echo = |key| denied(key, if on_name(key) { supplied } else { other.0 });
    let possible = |key: usize| match held[key] {
        Held::Nowhere => false,
        Held::Everywhere | Held::WhereOwner => true,
        Held::OnFirst => !on_name(key) && other.0 == FIRST || on_name(key),
        Held::OnSecond if on_name(key) => supplied == LATEST,
        Held::OnSecond => other.0 == SECOND,
    };
    // "A requirement that the request and the policy already deny before any lookup."
    if let Some(key) = order.into_iter().find(|key| !possible(*key)) {
        return echo(key);
    }
    let undisclosed =
        |key: usize| !(held[key] == Held::Everywhere || direct && holds(held[key], FIRST, None));
    // "every row matched through the addressed field is treated as missing"
    let remaining = if other.0 == FIRST { None } else { other.1 };
    let explained = order
        .into_iter()
        .find(|key| on_name(*key) && undisclosed(*key))
        .or_else(|| {
            let fails = !holds(held[2], other.0, remaining);
            fails.then_some(2)
        });
    let fails = |key: &usize| {
        if on_name(*key) {
            !holds(held[*key], FIRST, lookup.row())
        } else {
            !holds(held[*key], other.0, other.1)
        }
    };
    let primary = order.into_iter().find(|key| on_name(*key)).unwrap();
    if lookup == Lookup::Twins {
        return echo(explained.unwrap_or(primary));
    }
    // "This also holds when a different resource in the request is denied or missing."
    let beside_hidden = matches!(lookup, Lookup::HiddenAlias(_)) && other.1.is_none();
    if lookup.row().is_none() || beside_hidden {
        return match explained {
            Some(key) => echo(key),
            None => Reply::Failed(Code::NotFound, String::new(), String::new()),
        };
    }
    if !order.iter().any(fails) {
        return Reply::Ready;
    }
    let matched = || order.into_iter().find(|key| on_name(*key) && fails(key));
    echo(explained.or_else(matched).unwrap_or(primary))
}

fn observed(name: &str, row: Option<bool>) -> Observation {
    let presence = match row {
        None => Presence::Absent,
        Some(owned) => {
            let mut facts = Facts::unknown();
            facts.predicate_result("owner", owned);
            Presence::Member(facts)
        }
    };
    observation(&nm(name), "r1", presence)
}

fn reply(server: &Server, lookup: Lookup, other: (&str, Option<bool>)) -> Reply {
    let aliases = match lookup {
        Lookup::UnknownAlias => vec![Alias::Missing {
            supplied: nm(LATEST),
        }],
        Lookup::HiddenAlias(_) => vec![Alias::Resolved {
            supplied: nm(LATEST),
            target: nm(FIRST),
            visibility: Visibility::Hidden,
        }],
        _ => vec![],
    };
    let body = concat(&[str_field(1, lookup.supplied()), str_field(2, other.0)]);
    let pin = server.pin(&caller(), "r1").unwrap();
    let mut step = pin.authorize_with_aliases(call(GET, body).as_call(), &aliases);
    loop {
        let pending = match step {
            Err(status) => {
                return Reply::Failed(
                    status.code(),
                    status.permission().into(),
                    status.resource().into(),
                );
            }
            Ok(Step::Ready(_)) => return Reply::Ready,
            Ok(Step::Pending(pending)) => pending,
        };
        let evidence = match pending.obligation() {
            Obligation::Read(demand) => {
                let name = demand.target().as_str().to_string();
                let row = if name == FIRST { lookup.row() } else { other.1 };
                Evidence::Row(observed(&name, row))
            }
            Obligation::Resolve { .. } => Evidence::Matches {
                revision: "r1".into(),
                rows: match (lookup, lookup.row()) {
                    (Lookup::Twins, row) => vec![observed(FIRST, row), observed(TWIN, row)],
                    (_, None) => vec![],
                    (_, row) => vec![observed(FIRST, row)],
                },
            },
            _ => panic!("a Get asks for rows and matches only"),
        };
        step = pending.resume(evidence);
    }
}

#[test]
fn every_lookup_reports_the_denial_the_section_selects() {
    let mut told = 0;
    for order in ORDERS {
        for combination in 0..HELD.len().pow(3) {
            let held = [0, 1, 2].map(|i| HELD[combination / HELD.len().pow(i) % HELD.len()]);
            let servers = [false, true].map(|wildcard| server(order, wildcard, held));
            for lookup in LOOKUPS {
                let wildcard = matches!(lookup, Lookup::Wildcard(_) | Lookup::Twins);
                // `other` can name the very row that `name` leads to.
                let others = [
                    (SECOND, None),
                    (SECOND, Some(false)),
                    (SECOND, Some(true)),
                    (FIRST, lookup.row()),
                ];
                for other in others {
                    let got = reply(&servers[usize::from(wildcard)], lookup, other);
                    let want = expected(order, held, lookup, other);
                    assert_eq!(got, want, "{order:?} {held:?} {lookup:?} {other:?}");
                    told += usize::from(got != Reply::Ready);
                }
            }
        }
    }
    assert!(told > 0);
}

fn refusal(server: &Server, rpc: &str, body: Vec<u8>, aliases: &[Alias]) -> Status {
    let pin = server.pin(&caller(), "r1").unwrap();
    let mut step = pin.authorize_with_aliases(call(rpc, body).as_call(), aliases);
    loop {
        let pending = match step {
            Err(status) => return status,
            Ok(Step::Ready(_)) => panic!("the call must be refused"),
            Ok(Step::Pending(pending)) => pending,
        };
        let Obligation::Read(demand) = pending.obligation() else {
            panic!("only rows are needed")
        };
        let evidence = Evidence::Row(observed(demand.target().as_str(), Some(false)));
        step = pending.resume(evidence);
    }
}

pub fn found(supplied: &str, target: &str) -> Alias {
    Alias::Resolved {
        supplied: nm(supplied),
        target: nm(target),
        visibility: Visibility::Hidden,
    }
}

pub fn unknown(supplied: &str) -> Alias {
    Alias::Missing {
        supplied: nm(supplied),
    }
}

/// §3.4, §4.3: a refusal does not show how many prefixes of a name resolved,
/// or that one led to another collection.
#[test]
fn a_refusal_does_not_show_which_prefix_was_found() {
    let team = "companies/A/teams/mine";
    let widget = "companies/A/teams/mine/widgets/latest";
    let steps = [
        [unknown(team), unknown(widget)],
        [found(team, "companies/A/teams/B"), unknown(widget)],
        [found(team, "companies/A/teams/B"), found(widget, FIRST)],
        [found(team, "companies/Z/teams/Z"), found(widget, FIRST)],
        [found(team, "companies/Z/teams/Z"), unknown(widget)],
    ];
    let body = concat(&[str_field(1, widget), str_field(2, SECOND)]);
    for order in ORDERS {
        for combination in 0..HELD.len().pow(3) {
            let held = [0, 1, 2].map(|i| HELD[combination / HELD.len().pow(i) % HELD.len()]);
            if held[0] == Held::Everywhere && held[1] == Held::Everywhere {
                // Every candidate is allowed, so the absence may be told.
                continue;
            }
            if held[..2]
                .iter()
                .all(|h| matches!(h, Held::Everywhere | Held::OnFirst))
            {
                // Every requirement can pass, and a pass is no refusal.
                continue;
            }
            let server = server(order, false, held);
            let told = steps
                .each_ref()
                .map(|s| refusal(&server, GET, body.clone(), s));
            for status in &told {
                assert!(status.wire_eq(&told[0]), "{order:?} {held:?}");
            }
        }
    }
}

/// The parent of a hidden target can differ from the one the name was written
/// under. The refusal must be that of a name which led nowhere.
#[test]
fn a_refusal_does_not_show_that_an_alias_left_its_parent() {
    let bytes = build_service(
        "GetWidget",
        requirements(&[
            requirement(1, "inspect", Some("name"), None, &[]),
            requirement(1, "survey", Some("name"), None, &[num(9, 1)]),
        ]),
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    for survey in [
        permit(
            nm("companies/A/teams/B"),
            vec![operation_selector("survey")],
        ),
        permit(
            nm("companies/A/teams/C"),
            vec![operation_selector("survey")],
        ),
        permit(Name::root(), vec![operation_selector("survey")]),
        permit(Name::root(), vec![operation_selector("survey")])
            .when("owner")
            .unwrap(),
    ] {
        let mut policy = Policy::new();
        policy.assign_subject("alice", survey);
        policy.assign_subject(
            "alice",
            permit(Name::root(), vec![operation_selector("inspect")])
                .when("owner")
                .unwrap(),
        );
        let projection = Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        };
        let store = Store::new(catalog(&bytes, SERVICE), policy, projection).unwrap();
        let server = Server::register(store, suite_handlers(), ErrorPolicy::FailClosed).unwrap();
        let ask = |alias| refusal(&server, GET, str_field(1, LATEST), &[alias]);
        let missing = ask(unknown(LATEST));
        assert!(missing.wire_eq(&ask(found(LATEST, FIRST))));
        assert!(missing.wire_eq(&ask(found(LATEST, TWIN))));
    }
}

/// The reply to a call whose fields hold these names, one of them an alias.
fn answer(
    server: &Server,
    method: &str,
    names: &[&str],
    alias: Alias,
    host: impl Fn(&Obligation) -> Evidence,
) -> Reply {
    let fields: Vec<_> = (1..)
        .zip(names)
        .map(|(number, name)| str_field(number, name))
        .collect();
    let body = concat(&fields);
    let pin = server.pin(&caller(), "r1").unwrap();
    let mut step = pin.authorize_with_aliases(call(method, body).as_call(), &[alias]);
    loop {
        let pending = match step {
            Err(status) => {
                return Reply::Failed(
                    status.code(),
                    status.permission().into(),
                    status.resource().into(),
                );
            }
            Ok(Step::Ready(_)) => return Reply::Ready,
            Ok(Step::Pending(pending)) => pending,
        };
        let evidence = host(pending.obligation());
        step = pending.resume(evidence);
    }
}

/// The same where the names ask for rows alone: that of the first widget, and
/// that of any other.
fn answered(
    server: &Server,
    method: &str,
    names: &[&str],
    alias: Alias,
    rows: [Option<bool>; 2],
) -> Reply {
    answer(server, method, names, alias, |obligation| {
        let Obligation::Read(demand) = obligation else {
            panic!("only rows are needed")
        };
        let name = demand.target().as_str();
        Evidence::Row(observed(name, rows[usize::from(name != FIRST)]))
    })
}

fn paired(server: &Server, names: [&str; 2], alias: Alias, rows: [Option<bool>; 2]) -> Reply {
    answered(server, GET, &names, alias, rows)
}

/// §4.3: an unknown alias and one whose target the caller may not see give the
/// same status. A call can pass through the second. If it is refused, or finds
/// that another row is missing, the reply is that of an unknown alias.
#[test]
fn a_missing_row_does_not_show_that_another_name_led_somewhere() {
    let states = [None, Some(false), Some(true)];
    let (mut passed, mut refused) = (0, 0);
    for order in ORDERS {
        for combination in 0..HELD.len().pow(3) {
            let held = [0, 1, 2].map(|i| HELD[combination / HELD.len().pow(i) % HELD.len()]);
            let server = server(order, false, held);
            for names in [[LATEST, FIRST], [LATEST, SECOND], [FIRST, LATEST]] {
                let nowhere = paired(&server, names, unknown(LATEST), [Some(true); 2]);
                let Reply::Failed(Code::PermissionDenied, ..) = nowhere else {
                    continue;
                };
                for rows in states.iter().flat_map(|a| states.map(|b| [*a, b])) {
                    let nowhere = paired(&server, names, unknown(LATEST), rows);
                    for target in [FIRST, SECOND] {
                        let reply = paired(&server, names, found(LATEST, target), rows);
                        passed += usize::from(reply == Reply::Ready);
                        if reply != Reply::Ready {
                            refused += 1;
                            assert_eq!(reply, nowhere, "{order:?} {held:?} {names:?} {rows:?}");
                        }
                    }
                }
            }
        }
    }
    assert!(passed > 0 && refused > 0);
}

/// A hidden target can have another parent than the name it was given. What the
/// caller may do at the written parent then decides what a refusal says.
#[test]
fn a_missing_row_does_not_show_that_a_name_left_its_parent() {
    let requirements = requirements(&[
        requirement(1, "survey", Some("name"), None, &[num(9, 1)]),
        requirement(1, "get", Some("other"), None, &[]),
    ]);
    let other = field_def("other", 2, 9, &[rec(8, &resource_reference(TYPE))]);
    let request = message_def("GetWidgetRequest", &[name_request_field(), other], &[]);
    let get = rpc_def(
        "GetWidget",
        ".etag.v1.GetWidgetRequest",
        ".etag.v1.Widget",
        &[rec(4, &method_options(requirements))],
        &[],
    );
    let bytes = team_service(&[request], &[get, list_of("teams"), list_of("widgets")]);
    let states = [None, Some(false), Some(true)];
    let (mut passed, mut refused) = (0, 0);
    for lists in [vec![], vec![TEAM_TYPE], vec![TYPE], vec![TEAM_TYPE, TYPE]] {
        let mut policy = Policy::new();
        let everywhere = |selector| permit(Name::root(), vec![selector]);
        policy.assign_subject("alice", everywhere(Selector::operation(TYPE, "get")));
        let survey = everywhere(Selector::operation(TYPE, "survey"));
        policy.assign_subject("alice", survey.when("owner").unwrap());
        for kind in &lists {
            policy.assign_subject("alice", everywhere(Selector::operation(kind, "list")));
        }
        let projection = Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        };
        let store = Store::new(catalog(&bytes, SERVICE), policy, projection).unwrap();
        let server = Server::register(store, suite_handlers(), ErrorPolicy::FailClosed).unwrap();
        for combination in 0..81 {
            let [written, target, other, twin] = [1, 3, 9, 27].map(|i| states[combination / i % 3]);
            let ask = |alias| {
                let body = concat(&[str_field(1, LATEST), str_field(2, SECOND)]);
                let pin = server.pin(&caller(), "r1").unwrap();
                let mut step = pin.authorize_with_aliases(call(GET, body).as_call(), &[alias]);
                loop {
                    let pending = match step {
                        Err(status) => {
                            return Reply::Failed(
                                status.code(),
                                status.permission().into(),
                                status.resource().into(),
                            );
                        }
                        Ok(Step::Ready(_)) => return Reply::Ready,
                        Ok(Step::Pending(pending)) => pending,
                    };
                    let Obligation::Read(demand) = pending.obligation() else {
                        panic!("only rows are needed")
                    };
                    let name = demand.target().as_str().to_string();
                    let row = match name.as_str() {
                        "companies/A/teams/B" => written,
                        "companies/A/teams/C" => target,
                        SECOND => other,
                        TWIN => twin,
                        _ => panic!("{name} decides nothing"),
                    };
                    step = pending.resume(Evidence::Row(observed(&name, row)));
                }
            };
            let nowhere = ask(unknown(LATEST));
            let reply = ask(found(LATEST, TWIN));
            if reply == Reply::Ready {
                passed += 1;
            } else {
                refused += 1;
                let rows = [written, target, other, twin];
                assert_eq!(reply, nowhere, "{lists:?} {rows:?}");
            }
        }
    }
    assert!(passed > 0 && refused > 0);
}

/// A custom method on some fields, for a caller whose grants need evidence. The
/// caller may learn that a team or a widget is missing.
fn acting(fields: &[Vec<u8>], list: &[Vec<u8>], grants: &[(&str, &str)]) -> Server {
    let everywhere = |kind, key| permit(Name::root(), vec![Selector::operation(kind, key)]);
    let mut policy = Policy::new();
    for kind in [TEAM_TYPE, TYPE] {
        policy.assign_subject("alice", everywhere(kind, "list"));
    }
    for (kind, key) in grants {
        policy.assign_subject("alice", everywhere(kind, key).when("owner").unwrap());
    }
    acting_under(policy, fields, list)
}

fn acting_under(policy: Policy, fields: &[Vec<u8>], list: &[Vec<u8>]) -> Server {
    let method = rpc_def(
        "ActOnWidgets",
        ".etag.v1.ActOnWidgetsRequest",
        ".etag.v1.ActOnWidgetsResponse",
        &[rec(4, &method_options(requirements(list)))],
        &[],
    );
    let messages = [
        message_def("ActOnWidgetsRequest", fields, &[]),
        message_def("ActOnWidgetsResponse", &[], &[]),
    ];
    let bytes = team_service(&messages, &[method, list_of("teams"), list_of("widgets")]);
    let projection = Projection::Indexed {
        maximum: Profile::ScopedClaims,
        descendant_budget: None,
    };
    let store = Store::new(catalog(&bytes, SERVICE), policy, projection).unwrap();
    let mut handlers = suite_handlers();
    handlers.wildcard_gets.push(ACT.into());
    Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap()
}

const ACT: &str = "etag.v1.WidgetService/ActOnWidgets";

fn reference(name: &str, number: u64, kind: &str) -> Vec<u8> {
    field_def(name, number, 9, &[rec(8, &resource_reference(kind))])
}

/// A custom method is about the resource that its first requirement names. If
/// an alias hides which one that is, another field that names it openly is
/// still a field like any other.
#[test]
fn a_refusal_does_not_show_that_an_alias_led_to_a_row_named_openly() {
    let names = ["name", "other", "third"];
    let fields = [1, 2, 3].map(|n| reference(names[n as usize - 1], n, TYPE));
    let list = [("use", 0), ("copy", 1), ("move", 2)]
        .map(|(key, i)| requirement(4, key, Some(names[i]), None, &[]));
    let held = [(TYPE, "use"), (TYPE, "copy"), (TYPE, "move")];
    let server = acting(&fields, &list, &held);
    let states = [None, Some(false), Some(true)];
    let (mut passed, mut refused) = (0, 0);
    for rows in states.iter().flat_map(|a| states.map(|b| [*a, b])) {
        for names in [[LATEST, FIRST, SECOND], [LATEST, SECOND, FIRST]] {
            let ask = |alias| answered(&server, ACT, &names, alias, rows);
            let nowhere = ask(unknown(LATEST));
            let reply = ask(found(LATEST, FIRST));
            if reply == Reply::Ready {
                passed += 1;
            } else {
                refused += 1;
                assert_eq!(reply, nowhere, "{names:?} {rows:?}");
            }
        }
    }
    assert!(passed > 0 && refused > 0);
}

/// A wildcard can match the row that a hidden alias led to. What the caller
/// may do there under the other name explains nothing.
#[test]
fn a_refusal_does_not_show_that_a_wildcard_matched_where_an_alias_led() {
    let fields = [
        reference("team", 1, TEAM_TYPE),
        reference("name", 2, TYPE),
        reference("other", 3, TYPE),
    ];
    let list = [
        requirement(1, "use", Some("team"), None, &[str_field(8, "company")]),
        requirement(4, "enter", Some("name"), None, &[num(9, 1)]),
        requirement(4, "move", Some("other"), None, &[]),
    ];
    let held = [(TEAM_TYPE, "use"), (TYPE, "enter"), (TYPE, "move")];
    let server = acting(&fields, &list, &held);
    let states = [Some(false), Some(true)];
    let (mut passed, mut refused) = (0, 0);
    for combination in 0..8 {
        let [written, target, other] = [1, 2, 4].map(|i| states[combination / i % 2]);
        let ask = |alias| {
            let names = ["companies/-/teams/C", LATEST, SECOND];
            answer(&server, ACT, &names, alias, |obligation| match obligation {
                Obligation::Read(demand) => {
                    let name = demand.target().as_str();
                    let row = match name {
                        "companies/A/teams/B" => written,
                        "companies/A/teams/C" => target,
                        SECOND => other,
                        _ => panic!("{name} decides nothing"),
                    };
                    Evidence::Row(observed(name, row))
                }
                Obligation::Resolve { .. } => Evidence::Matches {
                    revision: "r1".into(),
                    rows: vec![observed("companies/A/teams/C", target)],
                },
                _ => panic!("the names ask for rows and matches only"),
            })
        };
        let nowhere = ask(unknown(LATEST));
        let reply = ask(found(LATEST, TWIN));
        if reply == Reply::Ready {
            passed += 1;
        } else {
            refused += 1;
            assert_eq!(reply, nowhere, "{written:?} {target:?} {other:?}");
        }
    }
    assert!(passed > 0 && refused > 0);
}

/// The parent of a name can be known where the name itself led nowhere. The
/// call still names a resource that is missing.
#[test]
fn a_name_that_led_nowhere_is_missing_even_if_only_its_parent_is_checked() {
    let fields = [reference("name", 1, TYPE)];
    let list = [requirement(4, "use", Some("name"), None, &[num(9, 1)])];
    let server = acting(&fields, &list, &[(TYPE, "use")]);
    let ask = |name, alias, owned| {
        answer(&server, ACT, &[name], alias, |obligation| {
            let Obligation::Read(demand) = obligation else {
                panic!("the parent asks for a row")
            };
            assert_eq!(demand.target().as_str(), "companies/A/teams/B");
            Evidence::Row(observed(demand.target().as_str(), Some(owned)))
        })
    };
    let missing = Reply::Failed(Code::NotFound, String::new(), String::new());
    let refused = Reply::Failed(Code::PermissionDenied, "widgets.use".into(), LATEST.into());
    assert_eq!(ask(LATEST, unknown(LATEST), true), missing);
    assert_eq!(ask(LATEST, unknown(LATEST), false), refused);
    assert_eq!(ask(LATEST, found(LATEST, FIRST), true), Reply::Ready);
    assert_eq!(ask(FIRST, unknown(LATEST), true), Reply::Ready);
}

/// A custom method can remove another resource than the one it addresses. If
/// that one is missing, what the addressed one may show has no say in it.
#[test]
fn a_missing_target_of_the_change_is_not_a_denial_of_the_addressed_resource() {
    let fields = [reference("name", 1, TYPE), reference("other", 2, TYPE)];
    let list = [
        requirement(3, "copy", Some("name"), None, &[]),
        requirement(4, "use", Some("other"), None, &[]),
    ];
    let everywhere = |key| permit(Name::root(), vec![Selector::operation(TYPE, key)]);
    let mut policy = Policy::new();
    policy.assign_subject("alice", everywhere("copy").when("owner").unwrap());
    policy.assign_subject("alice", everywhere("use"));
    let server = acting_under(policy, &fields, &list);
    let ask = |rows| answered(&server, ACT, &[FIRST, SECOND], unknown(LATEST), rows);
    let missing = Reply::Failed(Code::NotFound, String::new(), String::new());
    let refused = Reply::Failed(Code::PermissionDenied, "widgets.copy".into(), FIRST.into());
    assert_eq!(ask([Some(true), None]), missing);
    assert_eq!(ask([Some(false), None]), refused);
    assert_eq!(ask([None, None]), refused);
    assert_eq!(ask([Some(true), Some(false)]), Reply::Ready);
}

/// Rule 3 of §4.3 treats the row that a wildcard matched as missing for the
/// other fields. So the search runs even in a call that is refused already.
#[test]
fn a_refused_wildcard_get_still_finds_which_other_field_names_its_match() {
    let names = ["name", "other", "third"];
    let fields = [1, 2, 3].map(|n| reference(names[n as usize - 1], n, TYPE));
    let list = [
        requirement(1, "use", Some("name"), None, &[str_field(8, "team")]),
        requirement(1, "enter", Some("other"), None, &[]),
        requirement(1, "copy", Some("third"), None, &[]),
    ];
    let mut policy = Policy::new();
    for key in ["use", "enter", "copy"] {
        let grant = permit(Name::root(), vec![Selector::operation(TYPE, key)]);
        let grant = match key {
            "use" => grant,
            _ => grant.when("owner").unwrap(),
        };
        policy.assign_subject("alice", grant);
    }
    let server = acting_under(policy, &fields, &list);
    for (matched, denied) in [
        (FIRST, ("widgets.enter", FIRST)),
        (TWIN, ("widgets.copy", LATEST)),
    ] {
        let asked = [ANY_TEAM, FIRST, LATEST];
        let reply = answer(
            &server,
            ACT,
            &asked,
            unknown(LATEST),
            |obligation| match obligation {
                Obligation::Resolve { .. } => Evidence::Matches {
                    revision: "r1".into(),
                    rows: vec![observed(matched, Some(true))],
                },
                Obligation::Read(demand) => {
                    Evidence::Row(observed(demand.target().as_str(), Some(true)))
                }
                _ => panic!("the names ask for rows and matches only"),
            },
        );
        let (key, name) = denied;
        let told = Reply::Failed(Code::PermissionDenied, key.into(), name.into());
        assert_eq!(reply, told, "{matched}");
    }
}

const BATCH: &str = "etag.v1.WidgetService/BatchUpdateWidgets";

/// A batch of updates that can be atomic or partial, of widgets whose owner
/// needs a permission of its own. The caller has it below another team only,
/// and may learn that a widget is missing.
fn updating() -> Server {
    let owner = rec(8, &msg(&[field_authz(1, "setOwner")]));
    let pattern = "companies/{company}/teams/{team}/widgets/{widget}";
    let widget = message_def(
        "Widget",
        &[
            field_def("name", 1, 9, &[]),
            field_def("owner", 2, 9, &[owner]),
        ],
        &[rec(7, &resource_options(TYPE, pattern, "widgets"))],
    );
    let of = |message| str_field(6, message);
    let one = [
        field_def("widget", 1, 11, &[of(".etag.v1.Widget")]),
        field_def("update_mask", 2, 11, &[of(".google.protobuf.FieldMask")]),
    ];
    let all = [
        parent_request_field(),
        repeated_field_def("requests", 2, 11, &[of(".etag.v1.UpdateWidgetRequest")]),
        field_def("return_partial_success", 3, 8, &[]),
    ];
    let catalog = crate::batch::api_with_options(
        widget,
        "BatchUpdateWidgets",
        &method_options(standard(&[])),
        ".google.longrunning.Operation",
        false,
        &[
            message_def("UpdateWidgetRequest", &one, &[]),
            message_def("BatchUpdateWidgetsRequest", &all, &[]),
        ],
    );
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("update")]),
    );
    let other = permit(
        nm("companies/A/teams/C"),
        vec![operation_selector("setOwner")],
    );
    policy.assign_subject("alice", other);
    let mut handlers = suite_handlers();
    handlers.partial_batches.push(BATCH.into());
    let store = Store::new(catalog, policy, Projection::Direct).unwrap();
    Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap()
}

const GONE: &str = "companies/A/teams/B/widgets/gone";

/// The answer to a batch, or that to each of its items.
fn updated(
    server: &Server,
    partial: bool,
    parent: &str,
    items: &[Vec<u8>],
    aliases: &[Alias],
) -> Vec<Option<Code>> {
    let mut body = str_field(1, parent);
    for item in items {
        body.extend(rec(2, &rec(1, item)));
    }
    body.extend(num(3, u64::from(partial)));
    let pin = server.pin(&caller(), "r1").unwrap();
    let step = pin.authorize_with_aliases(call(BATCH, body).as_call(), aliases);
    match with_rows(step, &[]) {
        Err(status) => vec![Some(status.code())],
        Ok(Step::Ready(_)) => vec![None],
        Ok(Step::Pending(pending)) => {
            let failures = pending.batch_failures().expect("no name asks for a row");
            let told = |item: &Option<Status>| item.as_ref().map(Status::code);
            failures.iter().map(told).collect()
        }
    }
}

/// §4.3: an atomic batch that lacks a row says so, whatever else is wrong with
/// it. Were the first of the two to decide, an alias that led to another item's
/// resource, outside the parent, or to the parent, would show that it did.
#[test]
fn an_atomic_batch_that_lacks_a_row_does_not_show_that_a_name_led_somewhere() {
    let server = updating();
    let item = |name| str_field(1, name);
    let now = "companies/A/teams/now";
    let team = "companies/A/teams/B";
    let cases = [
        (team, [LATEST, FIRST, GONE], LATEST, FIRST),
        (team, [FIRST, LATEST, GONE], LATEST, FIRST),
        (team, [LATEST, SECOND, GONE], LATEST, TWIN),
        (now, [FIRST, SECOND, GONE], now, team),
    ];
    for (parent, names, supplied, target) in cases {
        let ask = |alias| {
            let aliases = [alias, unknown(GONE)];
            updated(&server, false, parent, &names.map(item), &aliases)
        };
        assert_eq!(ask(unknown(supplied)), [Some(Code::NotFound)], "{names:?}");
        assert_eq!(
            ask(found(supplied, target)),
            [Some(Code::NotFound)],
            "{names:?}"
        );
    }
    // With every row there, the batch is told what is wrong with it.
    let ask = |names: [&'static str; 2]| {
        let alias = found(LATEST, FIRST);
        updated(&server, false, team, &names.map(item), &[alias])
    };
    assert_eq!(ask([LATEST, FIRST]), [Some(Code::InvalidArgument)]);
    assert_eq!(ask([LATEST, SECOND]), [None]);
}

/// An item of a partial batch is not told that the alias of another one leads
/// to its resource, whether or not the other may be written.
#[test]
fn an_item_does_not_show_that_the_alias_of_another_led_to_its_resource() {
    const NEWEST: &str = "companies/A/teams/B/widgets/newest";
    let server = updating();
    let owned = concat(&[str_field(1, LATEST), str_field(2, "bob")]);
    let team = "companies/A/teams/B";
    let ask = |other: &[u8], name, aliases: &[Alias]| {
        let item = str_field(1, name);
        let ahead = updated(
            &server,
            true,
            team,
            &[item.clone(), other.to_vec()],
            aliases,
        );
        let behind = updated(&server, true, team, &[other.to_vec(), item], aliases);
        (ahead[0], behind[1])
    };
    for other in [owned, str_field(1, LATEST)] {
        for name in [FIRST, NEWEST] {
            for alias in [unknown(LATEST), found(LATEST, FIRST)] {
                let told = ask(&other, name, &[alias, found(NEWEST, FIRST)]);
                assert_eq!(told, (None, None), "{name}");
            }
        }
    }
    // What another item names openly is no secret.
    let items = [LATEST, FIRST, SECOND].map(|name| str_field(1, name));
    let told = updated(&server, true, team, &items, &[found(LATEST, FIRST)]);
    assert_eq!(told, [Some(Code::InvalidArgument), None, None]);
}

/// The same holds within a batch. An atomic one has a single answer, and each
/// item of a partial one has its own.
#[test]
fn a_batch_does_not_show_by_a_missing_row_that_a_name_led_somewhere() {
    const RPC: &str = "etag.v1.WidgetService/RunWidgets";
    let reference = |name, number| field_def(name, number, 9, &[rec(8, &resource_reference(TYPE))]);
    let runs = [str_field(6, ".etag.v1.RunItem")];
    let catalog = api(
        "RunWidgets",
        requirements(&[
            requirement(1, "inspect", Some("runs[].first"), None, &[]),
            requirement(1, "get", Some("runs[].second"), None, &[]),
        ]),
        ".google.longrunning.Operation",
        false,
        &[
            message_def(
                "RunItem",
                &[reference("first", 1), reference("second", 2)],
                &[],
            ),
            message_def(
                "RunWidgetsRequest",
                &[
                    repeated_field_def("runs", 1, 11, &runs),
                    field_def("return_partial_success", 2, 8, &[]),
                ],
                &[],
            ),
        ],
    );
    // Only one target may be inspected, so an unknown name is denied. Every
    // widget may be read, so an absence may be told.
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(nm(FIRST), vec![operation_selector("inspect")]),
    );
    policy.assign_subject(
        "alice",
        permit(Name::root(), vec![operation_selector("get")]),
    );
    let mut handlers = Handlers::none();
    handlers.partial_batches.push(text(RPC));
    let server = Store::new(catalog, policy, Projection::Direct)
        .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
        .unwrap();
    let run = |alias: Alias, partial: bool, items: &[[&str; 2]]| {
        let mut body = Vec::new();
        for [first, second] in items {
            let fields = [str_field(1, first), str_field(2, second)];
            body.extend(rec(1, &concat(&fields)));
        }
        body.extend(int_field(2, u64::from(partial)));
        let pin = server.pin(&caller(), "r1").unwrap();
        let call = call(RPC, body);
        with_rows(
            pin.authorize_with_aliases(call.as_call(), &[alias, unknown(GONE)]),
            &[],
        )
    };
    let whole = |alias, items: &[[&str; 2]]| {
        let status = run(alias, false, items).err().expect("a row is missing");
        (
            status.code(),
            status.permission().to_string(),
            status.resource().to_string(),
        )
    };
    let denied = (
        Code::PermissionDenied,
        "widgets.inspect".to_string(),
        String::new(),
    );
    for items in [
        &[[LATEST, GONE]][..],
        &[[LATEST, SECOND], [FIRST, GONE]],
        &[[FIRST, GONE], [LATEST, SECOND]],
    ] {
        assert_eq!(whole(unknown(LATEST), items), denied, "{items:?}");
        assert_eq!(whole(found(LATEST, FIRST), items), denied, "{items:?}");
    }
    let absent = [[FIRST, GONE]];
    assert_eq!(whole(found(LATEST, FIRST), &absent).0, Code::NotFound);

    let each = |alias| {
        let items = [
            [LATEST, GONE],
            [LATEST, SECOND],
            [FIRST, GONE],
            [FIRST, SECOND],
        ];
        let Ok(Step::Pending(pending)) = run(alias, true, &items) else {
            panic!("one item passes")
        };
        let failures = pending.batch_failures().unwrap().iter();
        let told = |status: &Status| (status.code(), status.resource().to_string());
        failures
            .map(|status| status.as_ref().map(told))
            .collect::<Vec<_>>()
    };
    let hidden = Some((Code::PermissionDenied, LATEST.to_string()));
    let gone = Some((Code::NotFound, String::new()));
    let nowhere = [hidden.clone(), hidden.clone(), gone.clone(), None];
    assert_eq!(each(unknown(LATEST)), nowhere);
    assert_eq!(each(found(LATEST, FIRST)), [hidden, None, gone, None]);
}
