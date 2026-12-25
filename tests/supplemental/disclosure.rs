//! §4.3: which denial a refusal reports. The expected replies are worked out
//! here from the text of the section, over every small policy, and compared
//! with what a call says once the host has answered all it asked for.

use crate::support::{desc::*, *};
use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::Catalog;
use authz::policy::{ErrorPolicy, Facts, Policy};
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
    if lookup.row().is_none() {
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

fn found(supplied: &str, target: &str) -> Alias {
    Alias::Resolved {
        supplied: nm(supplied),
        target: nm(target),
        visibility: Visibility::Hidden,
    }
}

fn unknown(supplied: &str) -> Alias {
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
