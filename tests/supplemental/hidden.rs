//! §4.3: "No answer may show that an alias led somewhere." Calls of many shapes
//! are made with aliases that lead to something the caller may not see, and
//! again with aliases that lead nowhere. The first can pass. If it does not, it
//! must end as the second does.

use crate::disclosure::{found, unknown};
use crate::support::{desc::*, *};
use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::Catalog;
use authz::policy::{ErrorPolicy, Facts, Policy, Selector};
use authz::request::EncodedCall;
use authz::server::*;
use authz::store::Store;

const TEAM: &str = "companies/A/teams/B";
const OTHER_TEAM: &str = "companies/A/teams/C";
const FIRST: &str = "companies/A/teams/B/widgets/w1";
const SECOND: &str = "companies/A/teams/B/widgets/w2";
const TWIN: &str = "companies/A/teams/C/widgets/w1";
const ROWS: [&str; 5] = [TEAM, OTHER_TEAM, FIRST, SECOND, TWIN];

const MINE: &str = "companies/mine";
const NOW: &str = "companies/A/teams/now";
const NEWEST: &str = "companies/A/teams/B/widgets/newest";
/// The latest widget of each team.
const LATEST: [&str; 2] = [
    "companies/A/teams/B/widgets/latest",
    "companies/A/teams/C/widgets/latest",
];
/// Prefixes below one that is indirect too, as a caller writes them.
const MINE_NOW: &str = "companies/mine/teams/now";
const NOW_LATEST: &str = "companies/A/teams/now/widgets/latest";
const MINE_NOW_LATEST: &str = "companies/mine/teams/now/widgets/latest";

const NAMES: [&str; 10] = [
    "companies/A/teams/B/widgets/latest",
    "companies/A/teams/B/widgets/newest",
    "companies/A/teams/now/widgets/w1",
    NOW_LATEST,
    MINE_NOW_LATEST,
    "companies/mine/teams/-/widgets/w1",
    "companies/A/teams/-/widgets/w1",
    FIRST,
    SECOND,
    TWIN,
];

/// SplitMix64, so that a case is known by its number.
struct Draw(u64);

impl Draw {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut word = self.0;
        word = (word ^ (word >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        word = (word ^ (word >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((word ^ (word >> 31)) % bound as u64) as usize
    }
    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }
    fn one_in(&mut self, times: usize) -> bool {
        self.below(times) == 0
    }
}

const RPCS: [&str; 6] = [
    "ActOnWidgets",
    "GetWidget",
    "DeleteWidget",
    "RunWidgets",
    "UpdateWidget",
    "BatchUpdateWidgets",
];
const KEYS: [&str; 4] = ["use", "enter", "copy", "move"];

fn named(field: &str, number: u64) -> Vec<u8> {
    field_def(field, number, 9, &[rec(8, &resource_reference(TYPE))])
}

/// Up to four permissions on three names, or on the names of the items.
fn requested(draw: &mut Draw, rpc: &str) -> (Vec<u8>, usize) {
    let fields = if rpc == "RunWidgets" {
        ["runs[].name", "runs[].other", "third"]
    } else {
        ["name", "other", "third"]
    };
    let count = 1 + draw.below(KEYS.len());
    let mut declared = Vec::new();
    for (i, key) in KEYS[..count].iter().enumerate() {
        let field = if i == 0 {
            fields[0]
        } else {
            draw.pick(&fields)
        };
        let parent = draw.one_in(3);
        let mut extra = Vec::new();
        if parent {
            extra.push(num(9, 1));
        }
        let class = match rpc {
            "GetWidget" => 1,
            _ if parent => draw.pick(&[1, 2, 3, 4]),
            _ => draw.pick(&[1, 3, 4]),
        };
        if class == 1 && !parent && field != "third" && draw.one_in(2) {
            extra.push(str_field(8, "team"));
        }
        declared.push(requirement(class, key, Some(field), None, &extra));
    }
    (requirements(&declared), count)
}

/// Its request, and the message of an item.
fn messages(rpc: &str) -> Vec<Vec<u8>> {
    let request = |fields: &[Vec<u8>]| message_def(&format!("{rpc}Request"), fields, &[]);
    let partial = field_def("return_partial_success", 4, 8, &[]);
    let upsert = field_def("allow_missing", 4, 8, &[]);
    let of = |message| [str_field(6, message)];
    let widget = field_def("widget", 1, 11, &of(".etag.v1.Widget"));
    match rpc {
        "RunWidgets" => {
            let runs = repeated_field_def("runs", 1, 11, &of(".etag.v1.Run"));
            vec![
                message_def("Run", &[named("name", 1), named("other", 2)], &[]),
                request(&[runs, named("third", 3), partial]),
            ]
        }
        "BatchUpdateWidgets" => {
            let one = ".etag.v1.UpdateWidgetRequest";
            vec![
                message_def("UpdateWidgetRequest", &[widget], &[]),
                request(&[
                    parent_request_field(),
                    repeated_field_def("requests", 2, 11, &of(one)),
                    partial,
                ]),
            ]
        }
        "UpdateWidget" => vec![request(&[widget, upsert])],
        _ => vec![request(&[
            named("name", 1),
            named("other", 2),
            named("third", 3),
            upsert,
        ])],
    }
}

/// A server of one method, for a caller with some of its permissions, who may
/// be able to list teams or widgets where `lists` is set.
fn server(draw: &mut Draw, rpc: &str, lists: bool) -> Option<Server> {
    let (authz, keys) = match rpc {
        "BatchUpdateWidgets" => (standard(&[]), vec!["update"]),
        // An upsert also needs to create under the parent of the name.
        "UpdateWidget" => (standard(&[]), vec!["update", "create"]),
        _ => {
            let (authz, count) = requested(draw, rpc);
            (authz, KEYS[..count].to_vec())
        }
    };
    let mut messages = messages(rpc);
    messages.push(message_def("Done", &[], &[]));
    let output = match rpc {
        "GetWidget" | "UpdateWidget" => ".etag.v1.Widget",
        "RunWidgets" | "BatchUpdateWidgets" => ".google.longrunning.Operation",
        _ => ".etag.v1.Done",
    };
    let input = format!(".etag.v1.{rpc}Request");
    let method = rpc_def(rpc, &input, output, &[rec(4, &method_options(authz))], &[]);
    let methods = [method, list_of("teams"), list_of("widgets")];
    let bytes = team_service_with(&operation_options(), &messages, &methods);
    let catalog = Catalog::interpret(&bytes, "etag.v1.WidgetService").ok()?;
    let mut policy = Policy::new();
    let mut grant = |scope: Name, selector, owned| {
        let grant = permit(scope, vec![selector]);
        let grant = if owned {
            grant.when("owner").unwrap()
        } else {
            grant
        };
        policy.assign_subject("alice", grant);
    };
    for kind in [TEAM_TYPE, TYPE] {
        if lists && !draw.one_in(3) {
            grant(Name::root(), Selector::operation(kind, "list"), false);
        }
    }
    for key in keys {
        for _ in 0..1 + draw.below(2) {
            let narrow = draw.one_in(3);
            let place = draw.pick(&[TEAM, OTHER_TEAM, FIRST, SECOND]);
            let scope = if narrow { nm(place) } else { Name::root() };
            grant(scope, Selector::operation(TYPE, key), !draw.one_in(4));
        }
    }
    let projection = Projection::Indexed {
        maximum: Profile::ScopedClaims,
        descendant_budget: None,
    };
    let mut handlers = suite_handlers();
    let path = format!("etag.v1.WidgetService/{rpc}");
    handlers.wildcard_gets.push(path.clone());
    handlers.partial_batches.push(path);
    let store = Store::new(catalog, policy, projection).ok()?;
    Server::register(store, handlers, ErrorPolicy::FailClosed).ok()
}

/// Most names are aliases, or nothing would be hidden.
fn name(draw: &mut Draw) -> &'static str {
    let reach = if draw.one_in(2) { 1 } else { NAMES.len() };
    draw.pick(&NAMES[..reach])
}

/// One request, as its fields in order.
fn body(draw: &mut Draw, rpc: &str) -> Vec<u8> {
    let mut parts = Vec::new();
    let items = 1 + draw.below(3);
    match rpc {
        "RunWidgets" => {
            for _ in 0..items {
                let pair = [1, 2].map(|number| str_field(number, name(draw)));
                parts.push(rec(1, &concat(&pair)));
            }
            parts.push(str_field(3, name(draw)));
        }
        "BatchUpdateWidgets" => {
            if draw.one_in(2) {
                let parent = draw.pick(&["companies/A/teams/now", TEAM, "companies/mine/teams/B"]);
                parts.push(str_field(1, parent));
            }
            for _ in 0..items {
                parts.push(rec(2, &rec(1, &str_field(1, name(draw)))));
            }
        }
        "UpdateWidget" => parts.push(rec(1, &str_field(1, name(draw)))),
        _ => parts.extend([1, 2, 3].map(|number| str_field(number, name(draw)))),
    }
    parts.push(num(4, draw.below(2) as u64));
    concat(&parts)
}

/// How a call ends, or each item of a batch that may succeed in part.
enum End {
    Whole(Option<Status>),
    Items(Vec<Option<Status>>),
}

impl End {
    fn statuses(&self) -> &[Option<Status>] {
        match self {
            Self::Whole(status) => std::slice::from_ref(status),
            Self::Items(items) => items,
        }
    }

    /// What a client can read in it.
    fn told(&self) -> Vec<String> {
        let told = |status: &Option<Status>| match status {
            Some(s) => format!("{:?} {} {}", s.code(), s.permission(), s.resource()),
            None => String::from("passed"),
        };
        self.statuses().iter().map(told).collect()
    }

    /// Whether this shows that a name led somewhere, given the end of the same
    /// call where it did not.
    fn shows(&self, blank: &Self) -> bool {
        match (self, blank) {
            // The operation of a partial batch passed.
            (Self::Items(_), Self::Whole(blank)) => blank.is_none(),
            (Self::Whole(seen), Self::Items(_)) => seen.is_some(),
            _ => {
                let pairs = self.statuses().iter().zip(blank.statuses());
                self.statuses().len() != blank.statuses().len()
                    || pairs.into_iter().any(|(seen, blank)| differs(seen, blank))
            }
        }
    }
}

fn differs(seen: &Option<Status>, blank: &Option<Status>) -> bool {
    match (seen, blank) {
        // A call that passes may show it, and so may one that is permitted and
        // then found to be invalid.
        (None, _) => false,
        (Some(_), None) => true,
        (Some(seen), Some(blank)) => seen.code() != Code::InvalidArgument && !seen.wire_eq(blank),
    }
}

type Rows = [Option<bool>; ROWS.len()];

fn observed(name: &str, rows: &Rows) -> Observation {
    let index = ROWS.iter().position(|row| *row == name);
    let presence = match rows[index.expect("no other name is written")] {
        None => Presence::Absent,
        Some(owned) => {
            let mut facts = Facts::unknown();
            facts.predicate_result("owner", owned);
            Presence::Member(facts)
        }
    };
    observation(&nm(name), "r1", presence)
}

fn end(server: &Server, call: &EncodedCall, aliases: &[Alias], rows: &Rows) -> End {
    let pin = server.pin(&caller(), "r1").unwrap();
    let mut step = pin.authorize_with_aliases(call.as_call(), aliases);
    loop {
        let pending = match step {
            Ok(Step::Ready(_)) => return End::Whole(None),
            Ok(Step::Pending(pending)) => pending,
            Err(status) if status.failed_requests().is_empty() => {
                return End::Whole(Some(status));
            }
            Err(status) => {
                let items = status.failed_requests().into_iter();
                return End::Items(items.map(|(_, item)| Some(item.clone())).collect());
            }
        };
        let evidence = match pending.obligation() {
            Obligation::Read(demand) => Evidence::Row(observed(demand.target().as_str(), rows)),
            Obligation::Resolve { .. } => {
                let there = [2, 4].into_iter().filter(|i| rows[*i].is_some());
                Evidence::Matches {
                    revision: "r1".into(),
                    rows: there.map(|i| observed(ROWS[i], rows)).collect(),
                }
            }
            Obligation::PartialBatch => {
                return End::Items(pending.batch_failures().unwrap().to_vec());
            }
            // The policy has decided.
            _ => return End::Whole(None),
        };
        step = pending.resume(evidence);
    }
}

fn lookup(supplied: &str, target: Option<&str>) -> Alias {
    match target {
        Some(target) => found(supplied, target),
        None => unknown(supplied),
    }
}

/// What the host found for each prefix. One below another that is indirect too
/// is listed under the parent found there, or as the caller wrote it, or both.
/// Below a parent that was not found it is as the caller wrote it, and missing.
fn lookups(draw: &mut Draw) -> Vec<Alias> {
    let leads =
        |draw: &mut Draw, targets: &[&'static str]| (!draw.one_in(4)).then(|| draw.pick(targets));
    let widgets = [FIRST, SECOND, TWIN];
    let company = leads(draw, &["companies/A"]);
    let team = leads(draw, &[TEAM, OTHER_TEAM]);
    let latest = LATEST.map(|_| leads(draw, &widgets));
    let latest_there = team.and_then(|team| latest[usize::from(team == OTHER_TEAM)]);
    let mut lookups = vec![
        lookup(MINE, company),
        lookup(NOW, team),
        lookup(NEWEST, leads(draw, &widgets)),
        lookup(LATEST[0], latest[0]),
        lookup(LATEST[1], latest[1]),
    ];
    for (written, parent, target) in [
        (MINE_NOW, company, team),
        (NOW_LATEST, team, latest_there),
        (MINE_NOW_LATEST, company.and(team), latest_there),
    ] {
        if parent.is_none() {
            lookups.push(unknown(written));
        } else if draw.one_in(2) {
            lookups.push(lookup(written, target));
        }
    }
    lookups
}

/// The same prefixes, when the host finds none of them.
fn nothing() -> Vec<Alias> {
    let written = [
        MINE,
        NOW,
        NEWEST,
        LATEST[0],
        MINE_NOW,
        NOW_LATEST,
        MINE_NOW_LATEST,
    ];
    written.map(unknown).into()
}

fn compare(servers: std::ops::Range<u64>) -> [usize; 2] {
    let (mut passed, mut refused) = (0, 0);
    for number in servers {
        let mut draw = Draw(number);
        let rpc = draw.pick(&RPCS);
        let Some(server) = server(&mut draw, rpc, true) else {
            continue;
        };
        for _ in 0..20 {
            let body = body(&mut draw, rpc);
            let call = call(&format!("etag.v1.WidgetService/{rpc}"), body.clone());
            let rows = ROWS.map(|_| draw.pick(&[None, Some(false), Some(true)]));
            let blank = end(&server, &call, &nothing(), &rows);
            let aliases = lookups(&mut draw);
            let seen = end(&server, &call, &aliases, &rows);
            assert!(
                !seen.shows(&blank),
                "server {number}, {rpc}, {:?}, {rows:?}: {:#?}, not {:#?}",
                String::from_utf8_lossy(&body),
                seen.told(),
                blank.told()
            );
            let failed = seen.statuses().iter().flatten().count();
            refused += failed;
            passed += seen.statuses().len() - failed;
        }
    }
    [passed, refused]
}

#[test]
fn no_refusal_shows_that_an_alias_led_somewhere() {
    let [passed, refused] = compare(0..500);
    assert!(passed > 1000 && refused > 1000, "{passed} {refused}");
}

/// §4.3: a row that keeps a call from a caller who can list nothing ends it as
/// a missing row does, and so for each item of a partial batch.
#[test]
fn no_refusal_shows_that_a_hidden_row_is_there() {
    let (mut denied, mut items) = (0, 0);
    for number in 0..500 {
        let mut draw = Draw(number);
        let rpc = draw.pick(&RPCS);
        let Some(server) = server(&mut draw, rpc, false) else {
            continue;
        };
        for _ in 0..20 {
            let body = body(&mut draw, rpc);
            // The match of a wildcard decides which grants apply, so the caller
            // may use what it would not have found to be missing.
            if body.windows(3).any(|part| part == b"/-/") {
                continue;
            }
            let call = call(&format!("etag.v1.WidgetService/{rpc}"), body.clone());
            // The caller gets nothing from a row of somebody else that it would
            // not have without the row, and it owns the others.
            let there = ROWS.map(|_| draw.pick(&[None, Some(false), Some(true)]));
            let gone = there.map(|row| row.filter(|owned| *owned));
            let seen = end(&server, &call, &nothing(), &there);
            let blank = end(&server, &call, &nothing(), &gone);
            assert!(
                !seen.shows(&blank),
                "server {number}, {rpc}, {:?}, {there:?}: {:#?}, not {:#?}",
                String::from_utf8_lossy(&body),
                seen.told(),
                blank.told()
            );
            let failed = seen.statuses().iter().flatten().count();
            denied += failed;
            if matches!(seen, End::Items(_)) {
                items += failed;
            }
        }
    }
    assert!(denied > 1000 && items > 100, "{denied} {items}");
}
