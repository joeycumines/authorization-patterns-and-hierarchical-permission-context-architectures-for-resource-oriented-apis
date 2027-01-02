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

const RPCS: [&str; 7] = [
    "ActOnWidgets",
    "GetWidget",
    "DeleteWidget",
    "RunWidgets",
    "UpdateWidget",
    "BatchUpdateWidgets",
    "BatchDeleteWidgets",
];
const KEYS: [&str; 4] = ["use", "enter", "copy", "move"];

fn named(field: &str, number: u64) -> Vec<u8> {
    field_def(field, number, 9, &[rec(8, &resource_reference(TYPE))])
}

/// A permission that a method declares: on which of its names, whether on the
/// parent of that, and its access class.
#[derive(Clone, Copy)]
struct Need {
    field: usize,
    parent: bool,
    class: u64,
}

const fn need(field: usize, parent: bool, class: u64) -> Need {
    Need {
        field,
        parent,
        class,
    }
}

/// Up to four permissions on three names, or on the names of the items.
fn requested(draw: &mut Draw, rpc: &str) -> (Vec<u8>, Vec<Need>) {
    let fields = if rpc == "RunWidgets" {
        ["runs[].name", "runs[].other", "third"]
    } else {
        ["name", "other", "third"]
    };
    let count = 1 + draw.below(KEYS.len());
    let (mut declared, mut needs) = (Vec::new(), Vec::new());
    for (i, key) in KEYS[..count].iter().enumerate() {
        let index = if i == 0 { 0 } else { draw.below(fields.len()) };
        let field = fields[index];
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
        needs.push(Need {
            field: index,
            parent,
            class,
        });
    }
    (requirements(&declared), needs)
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
        "BatchDeleteWidgets" => {
            let fields = [named("name", 1), named("other", 2), upsert];
            let hoisted = field_def("allow_missing", 5, 8, &[]);
            vec![
                message_def("DeleteWidgetRequest", &fields, &[]),
                request(&[
                    parent_request_field(),
                    repeated_field_def("requests", 2, 11, &of(".etag.v1.DeleteWidgetRequest")),
                    partial,
                    hoisted,
                ]),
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
fn server(draw: &mut Draw, rpc: &str, lists: bool) -> Option<(Server, Vec<Need>)> {
    let (authz, keys, needs) = match rpc {
        "BatchUpdateWidgets" => (standard(&[]), vec!["update"], vec![need(0, false, 3)]),
        "BatchDeleteWidgets" => {
            let on = |class, key, field| requirement(class, key, Some(field), None, &[]);
            let declared = [
                on(4, "delete", "requests[].name"),
                on(3, "copy", "requests[].other"),
            ];
            let needs = vec![need(0, false, 4), need(1, false, 3)];
            (requirements(&declared), vec!["delete", "copy"], needs)
        }
        // An upsert also needs to create under the parent of the name.
        "UpdateWidget" => {
            let needs = vec![need(0, false, 3), need(0, true, 2)];
            (standard(&[]), vec!["update", "create"], needs)
        }
        _ => {
            let (authz, needs) = requested(draw, rpc);
            (authz, KEYS[..needs.len()].to_vec(), needs)
        }
    };
    let mut messages = messages(rpc);
    messages.push(message_def("Done", &[], &[]));
    let output = match rpc {
        "GetWidget" | "UpdateWidget" => ".etag.v1.Widget",
        "RunWidgets" | "BatchUpdateWidgets" | "BatchDeleteWidgets" => {
            ".google.longrunning.Operation"
        }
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
    let server = Server::register(store, handlers, ErrorPolicy::FailClosed).ok()?;
    Some((server, needs))
}

/// Most names are aliases, or nothing would be hidden.
fn name(draw: &mut Draw) -> &'static str {
    let reach = if draw.one_in(2) { 1 } else { NAMES.len() };
    draw.pick(&NAMES[..reach])
}

/// The names in one request: three at most, by field. Those of a batch are
/// first the one that it has itself, and then those of each item.
struct Request {
    body: Vec<u8>,
    names: Vec<[&'static str; 3]>,
    /// What it updates or deletes may be missing.
    spares: bool,
}

fn request(draw: &mut Draw, rpc: &str) -> Request {
    let (mut parts, mut names) = (Vec::new(), Vec::new());
    let items = 1 + draw.below(3);
    match rpc {
        "RunWidgets" => {
            let pairs: Vec<_> = (0..items).map(|_| [name(draw), name(draw)]).collect();
            let third = name(draw);
            names.push(["", "", third]);
            for [first, other] in pairs {
                parts.push(rec(1, &concat(&[str_field(1, first), str_field(2, other)])));
                names.push([first, other, ""]);
            }
            parts.push(str_field(3, third));
        }
        "BatchUpdateWidgets" | "BatchDeleteWidgets" => {
            if draw.one_in(2) {
                let parent = draw.pick(&["companies/A/teams/now", TEAM, "companies/mine/teams/B"]);
                parts.push(str_field(1, parent));
            }
            names.push([""; 3]);
            for _ in 0..items {
                let item = name(draw);
                if rpc == "BatchUpdateWidgets" {
                    parts.push(rec(2, &rec(1, &str_field(1, item))));
                    names.push([item, "", ""]);
                } else {
                    let other = name(draw);
                    parts.push(rec(2, &concat(&[str_field(1, item), str_field(2, other)])));
                    names.push([item, other, ""]);
                }
            }
        }
        "UpdateWidget" => {
            let item = name(draw);
            parts.push(rec(1, &str_field(1, item)));
            names.push([item, "", ""]);
        }
        _ => {
            let all = [1, 2, 3].map(|_| name(draw));
            parts.extend((1..).zip(all).map(|(number, name)| str_field(number, name)));
            names.push(all);
        }
    }
    let flag = draw.one_in(2);
    parts.push(num(4, flag.into()));
    let spares = match rpc {
        "DeleteWidget" | "UpdateWidget" => flag,
        "BatchDeleteWidgets" => draw.one_in(2),
        _ => false,
    };
    if rpc == "BatchDeleteWidgets" {
        parts.push(num(5, spares.into()));
    }
    Request {
        body: concat(&parts),
        names,
        spares,
    }
}

fn is_alias(name: &str) -> bool {
    !name.is_empty() && !name.contains("/-/") && !ROWS.contains(&name)
}

/// The rows without which the handler of a permitted call finds nothing, for
/// these names of its request.
fn needed(needs: &[Need], names: &[[&'static str; 3]], spares: bool) -> Vec<&'static str> {
    // An update that also needs a permission to create what it names is an
    // upsert (§4.2).
    let creates = needs.iter().any(|need| need.field == 0 && need.class == 2);
    let deletes = needs.iter().any(|need| need.class == 4);
    let action = needs.iter().find(|need| need.class == 3);
    let updates = action.is_some_and(|need| need.field == 0 && !need.parent);
    let upserts = creates && updates && !deletes;
    let mut rows = Vec::new();
    for need in needs {
        for names in names {
            let name = names[need.field];
            if !ROWS.contains(&name) {
                continue;
            }
            if need.parent {
                rows.push(if name == TWIN { OTHER_TEAM } else { TEAM });
            } else if need.field != 0 || !(spares || upserts) {
                rows.push(name);
            }
        }
    }
    rows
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

    /// Whether this shows that an alias led somewhere, given the end of the
    /// same call where it did not.
    fn shows_alias(&self, blank: &Self) -> bool {
        match (self, blank) {
            // The operation of a partial batch passed; every failing item must
            // still end as the unknown-alias refusal of the operation did.
            (Self::Items(items), Self::Whole(blank)) => {
                items.iter().any(|seen| differs(seen, blank))
            }
            (Self::Whole(seen), Self::Items(_)) => seen.is_some(),
            _ => {
                let pairs = self.statuses().iter().zip(blank.statuses());
                self.statuses().len() != blank.statuses().len()
                    || pairs.into_iter().any(|(seen, blank)| differs(seen, blank))
            }
        }
    }

    /// Whether this shows that a row without row-dependent grants exists. For
    /// a partial batch whose operation holds unconditional permission on an
    /// open resource, the operation itself passes when that row exists and
    /// answers NOT_FOUND when it is absent.
    fn shows_row(&self, blank: &Self) -> bool {
        match (self, blank) {
            (Self::Items(_), Self::Whole(Some(b))) if b.code() == Code::NotFound => false,
            _ => self.shows_alias(blank),
        }
    }
}

fn differs(seen: &Option<Status>, blank: &Option<Status>) -> bool {
    match (seen, blank) {
        (None, _) => false,
        // A call that passes may show it, and so may one that is permitted and
        // then found to be invalid.
        (Some(seen), _) if seen.code() == Code::InvalidArgument => false,
        (Some(_), None) => true,
        (Some(seen), Some(blank)) => !seen.wire_eq(blank),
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
        let Some((server, needs)) = server(&mut draw, rpc, true) else {
            continue;
        };
        for _ in 0..20 {
            let Request {
                body,
                names,
                spares,
            } = request(&mut draw, rpc);
            let call = call(&format!("etag.v1.WidgetService/{rpc}"), body.clone());
            let rows = ROWS.map(|_| draw.pick(&[None, Some(false), Some(true)]));
            let blank = end(&server, &call, &nothing(), &rows);
            let aliases = lookups(&mut draw);
            let seen = end(&server, &call, &aliases, &rows);
            assert!(
                !seen.shows_alias(&blank),
                "server {number}, {rpc}, {:?}, {rows:?}: {:#?}, not {:#?}",
                String::from_utf8_lossy(&body),
                seen.told(),
                blank.told()
            );
            // The handler of a call that passes says what is missing, and then
            // the same call has to end like that if the names led nowhere.
            let together = match (&seen, &blank) {
                (End::Items(_), End::Items(_)) => {
                    names[1..].iter().map(std::slice::from_ref).collect()
                }
                (End::Items(_), _) => Vec::new(),
                _ => vec![&names[..]],
            };
            let ends = seen.statuses().iter().zip(blank.statuses());
            for ((seen, blank), names) in ends.zip(together) {
                let agrees = match blank {
                    Some(blank) => blank.code() == Code::NotFound,
                    // Nothing is done to what does not exist.
                    None => {
                        !(rpc.contains("Delete") && spares && names.iter().any(|n| is_alias(n[0])))
                    }
                };
                let needs = match rpc {
                    "UpdateWidget" if !spares => &needs[..1],
                    _ => &needs[..],
                };
                let gone = needed(needs, names, spares).into_iter().find(|row| {
                    let index = ROWS.iter().position(|other| other == row);
                    rows[index.unwrap()].is_none()
                });
                assert!(
                    seen.is_some() || agrees || gone.is_none(),
                    "server {number}, {rpc}, {names:?}: passed without {gone:?}"
                );
            }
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
        let Some((server, _)) = server(&mut draw, rpc, false) else {
            continue;
        };
        for _ in 0..20 {
            let body = request(&mut draw, rpc).body;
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
                !seen.shows_row(&blank),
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

/// §4.3: an unconditionally permitted hidden target whose row is absent in
/// storage must be checked and end as an unknown alias does, not release
/// Ready on a missing row.
#[test]
fn hidden_allowed_absent_row_is_checked_in_single_and_batch() {
    let on = |class, key, field| requirement(class, key, Some(field), None, &[]);
    let single_req = requirements(&[on(3, "use", "name"), on(1, "copy", "other")]);
    let batch_req = requirements(&[on(3, "use", "runs[].name")]);
    let mut msgs = messages("ActOnWidgets");
    msgs.extend(messages("RunWidgets"));
    msgs.push(message_def("Done", &[], &[]));
    let methods = [
        rpc_def(
            "ActOnWidgets",
            ".etag.v1.ActOnWidgetsRequest",
            ".etag.v1.Done",
            &[rec(4, &method_options(single_req))],
            &[],
        ),
        rpc_def(
            "RunWidgets",
            ".etag.v1.RunWidgetsRequest",
            ".google.longrunning.Operation",
            &[rec(4, &method_options(batch_req))],
            &[],
        ),
        list_of("teams"),
        list_of("widgets"),
    ];
    let bytes = team_service_with(&operation_options(), &msgs, &methods);
    let catalog = Catalog::interpret(&bytes, "etag.v1.WidgetService").unwrap();
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(nm(FIRST), vec![Selector::operation(TYPE, "use")]),
    );
    policy.assign_subject(
        "alice",
        permit(nm(SECOND), vec![Selector::operation(TYPE, "copy")]),
    );
    policy.assign_subject(
        "alice",
        permit(nm(SECOND), vec![Selector::operation(TYPE, "use")]),
    );
    let mut handlers = suite_handlers();
    handlers
        .partial_batches
        .push("etag.v1.WidgetService/RunWidgets".into());
    handlers
        .deployment
        .push("google.longrunning.Operations/GetOperation".into());
    let store = Store::new(
        catalog,
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .unwrap();
    let srv = Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap();

    // w1 is present, w2 is absent.
    let rows: Rows = [Some(true), Some(true), Some(true), None, None];
    let hidden = [found(NEWEST, SECOND)];
    let miss = [unknown(NEWEST)];

    // Single call: `other` is hidden -> w2 (absent, unconditionally permitted).
    let single_call = call(
        "etag.v1.WidgetService/ActOnWidgets",
        concat(&[str_field(1, FIRST), str_field(2, NEWEST)]),
    );
    let blank = end(&srv, &single_call, &miss, &rows);
    let seen = end(&srv, &single_call, &hidden, &rows);
    match (&seen, &blank) {
        (End::Whole(Some(s)), End::Whole(Some(b))) => assert!(
            s.wire_eq(b),
            "single call mismatch: {:?} vs {:?}",
            seen.told(),
            blank.told()
        ),
        _ => panic!(
            "single call with absent hidden non-addressed row must match unknown: {:?} vs {:?}",
            seen.told(),
            blank.told()
        ),
    }

    // Atomic batch: item 0 = w1 (present), item 1 = NEWEST -> w2 (absent, unconditionally permitted).
    let batch_call = call(
        "etag.v1.WidgetService/RunWidgets",
        concat(&[rec(1, &str_field(1, FIRST)), rec(1, &str_field(1, NEWEST))]),
    );
    let blank = end(&srv, &batch_call, &miss, &rows);
    let seen = end(&srv, &batch_call, &hidden, &rows);
    match (&seen, &blank) {
        (End::Whole(Some(s)), End::Whole(Some(b))) => assert!(
            s.wire_eq(b),
            "atomic batch mismatch: {:?} vs {:?}",
            seen.told(),
            blank.told()
        ),
        _ => panic!(
            "atomic batch with absent hidden item must match unknown: {:?} vs {:?}",
            seen.told(),
            blank.told()
        ),
    }
}

/// §4.3: in a partial batch whose operation has a concealed hidden alias, a
/// failing item must receive the operation's denial rather than its own denial
/// or NOT_FOUND, so the caller cannot tell the operation alias resolved.
#[test]
fn partial_batch_concealed_operation_hides_item_failures() {
    let on = |class, key, field| requirement(class, key, Some(field), None, &[]);
    let batch_req = requirements(&[on(1, "enter", "third"), on(3, "use", "runs[].name")]);
    let mut msgs = messages("RunWidgets");
    msgs.push(message_def("Done", &[], &[]));
    let methods = [
        rpc_def(
            "RunWidgets",
            ".etag.v1.RunWidgetsRequest",
            ".google.longrunning.Operation",
            &[rec(4, &method_options(batch_req))],
            &[],
        ),
        list_of("teams"),
        list_of("widgets"),
    ];
    let bytes = team_service_with(&operation_options(), &msgs, &methods);
    let catalog = Catalog::interpret(&bytes, "etag.v1.WidgetService").unwrap();
    let mut policy = Policy::new();
    // Alice can `enter` w2 (the hidden target of `third`), cannot `list` widgets,
    // and cannot `use` w1.
    policy.assign_subject(
        "alice",
        permit(nm(SECOND), vec![Selector::operation(TYPE, "enter")]),
    );
    let mut handlers = suite_handlers();
    handlers
        .partial_batches
        .push("etag.v1.WidgetService/RunWidgets".into());
    handlers
        .deployment
        .push("google.longrunning.Operations/GetOperation".into());
    let store = Store::new(
        catalog,
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .unwrap();
    let srv = Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap();
    let rows: Rows = [Some(true), Some(true), Some(true), Some(true), Some(true)];
    let req = call(
        "etag.v1.WidgetService/RunWidgets",
        concat(&[
            rec(1, &str_field(1, FIRST)),
            str_field(3, NEWEST),
            num(4, 1), // return_partial_success = true
        ]),
    );
    let blank = end(&srv, &req, &[unknown(NEWEST)], &rows);
    let seen = end(&srv, &req, &[found(NEWEST, SECOND)], &rows);
    let End::Whole(Some(expected)) = &blank else {
        panic!(
            "unknown operation alias must refuse whole batch: {:?}",
            blank.told()
        );
    };
    for status in seen.statuses() {
        let Some(s) = status else {
            panic!("failing item must not pass: {:?}", seen.told());
        };
        assert!(
            s.wire_eq(expected),
            "failing item under concealed operation leaked {:?} instead of {:?}",
            seen.told(),
            blank.told()
        );
    }
}

/// §4.3: an atomic batch with a concealed hidden item and an unbindable item
/// must refuse with PERMISSION_DENIED rather than INVALID_ARGUMENT.
#[test]
fn atomic_batch_concealed_item_precedes_unbindable_item() {
    let mut msgs = messages("BatchUpdateWidgets");
    msgs.push(message_def("Done", &[], &[]));
    let methods = [
        rpc_def(
            "BatchUpdateWidgets",
            ".etag.v1.BatchUpdateWidgetsRequest",
            ".google.longrunning.Operation",
            &[rec(4, &method_options(standard(&[])))],
            &[],
        ),
        list_of("teams"),
        list_of("widgets"),
    ];
    let bytes = team_service_with(&operation_options(), &msgs, &methods);
    let catalog = Catalog::interpret(&bytes, "etag.v1.WidgetService").unwrap();
    let mut policy = Policy::new();
    // Alice holds `widgets.update` universally below TEAM (so `may_report_unbindable`
    // is TRUE for an empty item under parent TEAM), while she does NOT hold
    // `widgets.list` anywhere (so `may_disclose_zero` is FALSE for `NEWEST -> w2`)!
    policy.assign_subject(
        "alice",
        permit(nm(TEAM), vec![Selector::operation(TYPE, "update")]),
    );
    let mut handlers = suite_handlers();
    handlers
        .partial_batches
        .push("etag.v1.WidgetService/BatchUpdateWidgets".into());
    handlers
        .deployment
        .push("google.longrunning.Operations/GetOperation".into());
    let store = Store::new(
        catalog,
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .unwrap();
    let srv = Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap();
    let rows: Rows = [Some(true), Some(true), Some(true), Some(true), Some(true)];
    let req = call(
        "etag.v1.WidgetService/BatchUpdateWidgets",
        concat(&[
            str_field(1, TEAM),
            rec(2, &rec(1, &str_field(1, NEWEST))),
            rec(2, &rec(1, &str_field(1, ""))),
        ]),
    );
    let blank = end(&srv, &req, &[unknown(NEWEST)], &rows);
    let seen = end(&srv, &req, &[found(NEWEST, SECOND)], &rows);
    match (&seen, &blank) {
        (End::Whole(Some(s)), End::Whole(Some(b))) => assert!(
            s.wire_eq(b),
            "atomic batch with concealed item and unbindable item leaked {:?} vs {:?}",
            seen.told(),
            blank.told()
        ),
        _ => panic!(
            "atomic batch must refuse: {:?} vs {:?}",
            seen.told(),
            blank.told()
        ),
    }
}
