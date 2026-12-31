//! Servers, a small datastore, and many calls that wait on it. Policies are
//! replaced while calls are open, and evidence is truthful, stale, about
//! another row, of another kind, or missing facts.

use super::api::{Api, ENCODINGS};
use super::policy::{PREDICATES, Style, callers, policy, server};
use super::schema;
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::policy::Fault;
use authz::request::{Address, Plan};
use authz::server::{Code, Obligation, Pending, Ready, Status, Visibility};
use authz::{Atom, Name, Pattern};

/// The state of a row that policies and handlers can observe.
#[derive(Clone, Copy)]
struct Row {
    presence: Presence,
    owner: bool,
    active: bool,
    fault: Fault,
}

#[derive(Clone, Copy, PartialEq)]
enum Presence {
    Member,
    Absent,
    NonMember,
}

/// The identifier that no row has at first, so that a creation can succeed.
const FREE: &str = "w9";

/// Rows by name. A name without one is a member that nothing sets apart.
struct Rows(Vec<(Name, Row)>);

impl Rows {
    const PLAIN: Row = Row {
        presence: Presence::Member,
        owner: true,
        active: true,
        fault: Fault::Succeeded,
    };

    fn row(choices: &mut Choices<'_>) -> Row {
        Row {
            presence: choices.pick(&[
                Presence::Member,
                Presence::Member,
                Presence::Absent,
                Presence::NonMember,
            ]),
            owner: !choices.rarely(2),
            active: !choices.rarely(3),
            fault: choices.pick(&[Fault::Succeeded, Fault::Succeeded, Fault::Failed]),
        }
    }

    fn get(&self, name: &Name) -> Row {
        let found = self.0.iter().rev().find(|(known, _)| known == name);
        let is_free = name.segments().last().is_some_and(|id| id == FREE);
        match found {
            Some((_, row)) => *row,
            None if is_free => Row {
                presence: Presence::Absent,
                ..Self::PLAIN
            },
            None => Self::PLAIN,
        }
    }

    fn change(&mut self, choices: &mut Choices<'_>, api: &Api) {
        if let Ok(name) = Name::parse(api.name(choices)) {
            let row = Self::row(choices);
            self.0.push((name, row));
        }
    }
}

/// A call that waits, the evidence for it, and what an equal call came to
/// with equal evidence before anything else happened.
struct Twin {
    pending: usize,
    evidence: Val,
    outcome: Val,
}

struct World<'a> {
    api: &'a Api,
    style: Style,
    server: usize,
    callers: Vec<usize>,
    rows: Rows,
    /// Calls that wait for evidence.
    open: Vec<usize>,
    twins: Vec<Twin>,
    revision: usize,
}

/// How the evidence for an obligation departs from the truth.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Lie {
    None,
    Kind,
    Revision,
    /// About another row, or with one too many.
    Rows,
    /// Without the facts that were asked for.
    Facts,
}

fn revision(number: usize) -> String {
    format!("r{number}")
}

fn obligation(pending: &Pending) -> &'static str {
    match pending.obligation() {
        Obligation::Read(_) => "Read",
        Obligation::Resolve { .. } => "Resolve",
        Obligation::FilterParents { .. } => "FilterParents",
        Obligation::FilterItems { .. } => "FilterItems",
        Obligation::Destination { .. } => "Destination",
        Obligation::PartialBatch => "PartialBatch",
        Obligation::HandlerPolicy(_) => "HandlerPolicy",
        Obligation::DeploymentPolicy(_) => "DeploymentPolicy",
        _ => panic!("an obligation has no evidence"),
    }
}

/// The name that a creation would get, where `free` is the identifier that
/// the host chooses if the request does not.
fn child(obligation: &Obligation, free: &str) -> Option<Name> {
    let Obligation::Destination {
        parent,
        id,
        patterns,
        ..
    } = obligation
    else {
        return None;
    };
    let id = if id.is_empty() { free } else { id };
    patterns.iter().find_map(|pattern| {
        let depth = parent.segments().len();
        let Atom::Literal(literal) = pattern.atoms().get(depth)? else {
            return None;
        };
        let mut path = parent.segments().to_vec();
        path.push(literal.clone());
        // A singleton has no ID.
        if pattern.atoms().len() > depth + 1 {
            path.push(id.to_owned());
        }
        let name = Name::parse(&path.join("/")).ok()?;
        pattern.matches(&name).then_some(name)
    })
}

/// What a step or an error is, for the record of transitions.
fn outcome(session: &Session, value: &Val) -> String {
    let pending = value
        .slot()
        .and_then(|slot| session.get::<Pending>(slot))
        .map(obligation);
    pending.unwrap_or(value.outcome()).into()
}

/// Names that a call can use in place of a canonical one.
const ALIASES: [&str; 2] = ["companies/A/teams/me", "companies/A/teams/me/widgets/w1"];

impl World<'_> {
    /// A pin that holds, as the call that makes it.
    fn pin(&self, choices: &mut Choices<'_>, session: &mut Session) -> Option<Val> {
        let revision = if choices.rarely(40) {
            String::new()
        } else {
            revision(self.revision)
        };
        let args = [
            Val::Slot(self.server),
            Val::Slot(choices.pick(&self.callers)),
            text(&revision),
        ];
        let made = session.call("server::Server::pin", args.clone());
        made.args("Ok").map(|_| con("server::Server::pin", args))
    }

    fn aliases(&self, choices: &mut Choices<'_>) -> Val {
        let entries = choices.list(2, |choices| {
            let supplied =
                val(Name::parse(choices.pick(&ALIASES)).expect("listed names are valid"));
            if choices.rarely(4) {
                return con("Missing", [supplied]);
            }
            let target = Name::parse(self.api.parent(choices)).unwrap_or_else(|_| Name::root());
            let visibility = choices.pick(&[
                Visibility::OwnResource,
                Visibility::Readable,
                Visibility::Hidden,
            ]);
            con("Resolved", [supplied, val(target), val(visibility)])
        });
        Val::List(entries)
    }

    /// Facts about a row, with every evaluation that `demand` lists.
    fn facts(&self, session: &mut Session, name: &Name, demand: Option<Val>, known: bool) -> Val {
        let row = self.rows.get(name);
        let made = session.call("policy::Facts::unknown", []);
        let slot = made.slot().expect("facts are an object");
        if known {
            for (predicate, value) in PREDICATES.iter().zip([row.owner, row.active]) {
                let args = [Val::Update(slot), text(predicate), val(value)];
                session.call("policy::Facts::predicate_result", args);
            }
            let evaluations = demand.map_or(0, |demand| {
                let list = con("server::point::Demand::evaluations", [demand.clone()]);
                let count = session.count_evaluations(&demand);
                if count > 0 {
                    let first = con("at", [list.clone(), Val::Num(0)]);
                    session.call("policy::Evaluation::Clone::clone", [first]);
                }
                for index in 0..count {
                    let evaluation = con("at", [list.clone(), Val::Num(index as i128)]);
                    let args = [Val::Update(slot), evaluation, val(row.fault)];
                    session.call("policy::Facts::evaluation_result", args);
                }
                count
            });
            debug_assert!(evaluations < 1 << 16);
        }
        Val::Slot(slot)
    }

    fn observation(
        &self,
        session: &mut Session,
        name: &Name,
        revision: &str,
        demand: Option<Val>,
        known: bool,
    ) -> Val {
        let row = match self.rows.get(name).presence {
            Presence::Absent => con("Absent", []),
            Presence::NonMember => con("NonMember", []),
            Presence::Member => con("Member", [self.facts(session, name, demand, known)]),
        };
        con("Observation", [val(name), text(revision), row])
    }

    /// The row of a candidate, with the facts that the call asks for.
    fn candidate(
        &self,
        session: &mut Session,
        pending: usize,
        name: &Name,
        revision: &str,
        known: bool,
    ) -> Val {
        let demand = session.call(
            "server::flow::Pending::demand_for",
            [Val::Slot(pending), val(name)],
        );
        let demand = demand.slot().map(Val::Slot);
        if let Some(demand) = &demand {
            session.call("server::point::Demand::Clone::clone", [demand.clone()]);
        }
        self.observation(session, name, revision, demand, known)
    }

    fn matching(&self, patterns: &[Pattern]) -> Vec<Name> {
        let mut names: Vec<Name> = Vec::new();
        for name in self
            .api
            .all_names()
            .filter_map(|name| Name::parse(name).ok())
        {
            let matches = patterns.iter().any(|pattern| pattern.matches(&name));
            if matches && !name.segments().iter().any(|id| id == "-") && !names.contains(&name) {
                names.push(name);
            }
        }
        names
    }

    fn evidence(
        &self,
        choices: &mut Choices<'_>,
        session: &mut Session,
        pending: usize,
        lie: Lie,
    ) -> Val {
        let state = session.get::<Pending>(pending).expect("an open call");
        let truth = state.revision().to_owned();
        let revision = if lie == Lie::Revision {
            choices.pick(&["r0", "stale", ""])
        } else {
            &truth
        };
        // The stale choice can be the right one.
        let revision = if lie == Lie::Revision && revision == truth {
            "other"
        } else {
            revision
        }
        .to_owned();
        let known = lie != Lie::Facts;
        if lie == Lie::Kind {
            return if matches!(state.obligation(), Obligation::PartialBatch) {
                con("Items", [text(&revision), Val::List(Vec::new())])
            } else {
                con("Batch", [text(&revision), Val::List(Vec::new())])
            };
        }
        let stray = Name::parse("other/x").expect("a valid name");
        match state.obligation() {
            Obligation::Read(demand) => {
                let name = if lie == Lie::Rows {
                    stray
                } else {
                    demand.target().clone()
                };
                con(
                    "Row",
                    [self.candidate(session, pending, &name, &revision, known)],
                )
            }
            Obligation::Resolve { candidates, .. }
            | Obligation::FilterParents { candidates, .. } => {
                let kind = if obligation(state) == "Resolve" {
                    "Matches"
                } else {
                    "Parents"
                };
                let mut names = self.matching(std::slice::from_ref(candidates));
                names.retain(|name| self.rows.get(name).presence == Presence::Member);
                if kind == "Matches" && !choices.rarely(4) {
                    names.truncate(1);
                }
                if lie == Lie::Rows {
                    names.push(stray);
                }
                let rows = names
                    .iter()
                    .map(|name| self.candidate(session, pending, name, &revision, known));
                con(kind, [text(&revision), Val::List(rows.collect())])
            }
            Obligation::FilterItems { patterns, .. } => {
                let mut names = self.matching(patterns);
                if lie == Lie::Rows {
                    names.push(stray);
                }
                let rows = names
                    .iter()
                    .map(|name| self.candidate(session, pending, name, &revision, known));
                con("Items", [text(&revision), Val::List(rows.collect())])
            }
            Obligation::Destination { .. } => {
                // The host's choice can also be taken.
                let free = if choices.rarely(3) { "w1" } else { FREE };
                let name = match child(state.obligation(), free) {
                    Some(name) if lie != Lie::Rows => name,
                    _ => stray,
                };
                con(
                    "Destination",
                    [self.candidate(session, pending, &name, &revision, known)],
                )
            }
            Obligation::PartialBatch => {
                let before = state.batch_failures().unwrap_or_default();
                // The items that nothing has refused yet, each at most once.
                let open = before
                    .iter()
                    .enumerate()
                    .filter(|(_, status)| status.is_none());
                let mut failing: Vec<usize> = open.map(|(index, _)| index).collect();
                failing.retain(|_| choices.rarely(2));
                if lie == Lie::Rows {
                    failing.push(before.len());
                }
                let failures = failing.into_iter().map(|index| {
                    let status = choices.pick(&[
                        "server::Status::not_found",
                        "server::Status::invalid_argument",
                        "server::Status::failed_precondition",
                        "server::Status::aborted",
                    ]);
                    con(
                        "pair",
                        [
                            Val::Num(index as i128),
                            con(status, [text(&self.api.domain)]),
                        ],
                    )
                });
                con("Batch", [text(&revision), Val::List(failures.collect())])
            }
            Obligation::HandlerPolicy(name) | Obligation::DeploymentPolicy(name) => {
                let name = if lie == Lie::Rows { "stray" } else { name };
                con(
                    "Policy",
                    [text(name), text(&revision), val(!choices.rarely(3))],
                )
            }
            _ => panic!("an obligation has no evidence"),
        }
    }

    /// Everything that a reply shows only when it is asked.
    fn examine(&self, choices: &mut Choices<'_>, session: &mut Session, value: &Val) {
        let Some(slot) = value.slot() else { return };
        let object = Val::Slot(slot);
        let sink = val(choices.list(2, |choices| !choices.rarely(3)));
        let first = |list: &str| con("at", [con(list, [object.clone()]), Val::Num(0)]);
        let count = |parts: Option<&[Val]>, at: usize| match parts.map(|parts| &parts[at]) {
            Some(Val::List(items)) => items.len(),
            _ => 0,
        };
        let shown = |name: &str| find(value, name);
        let mut alerts = None;
        let kind = if shown("Pending").is_some() {
            "Pending"
        } else if shown("Ready").is_some() {
            "Ready"
        } else {
            "Status"
        };
        match kind {
            "Status" => {
                for call in ["Clone::clone", "Debug::fmt", "Display::fmt"] {
                    let mut args = vec![object.clone()];
                    args.extend(call.ends_with("fmt").then(|| sink.clone()));
                    session.call(&format!("server::Status::{call}"), args);
                }
                if count(shown("Status"), 6) > 0 {
                    alerts = Some("server::Status::alerts");
                }
            }
            _ => {
                let at = if kind == "Pending" { 3 } else { 2 };
                if count(shown(kind), at) > 0 {
                    alerts = Some(if kind == "Pending" {
                        "server::flow::Pending::alerts"
                    } else {
                        "server::flow::Ready::alerts"
                    });
                }
                if let Some(plan) = shown("Plan") {
                    let name = format!("server::flow::{kind}::plan");
                    let source = con(&name, [object.clone()]);
                    let items = match plan[3] {
                        Val::Num(items) => items.min(3),
                        _ => 0,
                    };
                    for item in 0..=items {
                        for read in ["item_checks", "item_target"] {
                            let args = [source.clone(), Val::Num(item)];
                            session.call(&format!("request::Plan::{read}"), args);
                        }
                    }
                    if count(Some(plan), 0) > 0 {
                        let check =
                            con("at", [con("request::Plan::checks", [source]), Val::Num(0)]);
                        session.call("request::Check::Clone::clone", [check]);
                    }
                }
            }
        }
        if let Some(list) = alerts {
            session.call("policy::Alert::Clone::clone", [first(list)]);
            for form in ["Debug", "Display"] {
                session.call(
                    &format!("policy::Alert::{form}::fmt"),
                    [first(list), sink.clone()],
                );
            }
        }
    }

    /// Two equal calls. One is answered now and one after other policies.
    fn begin_twins(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let call = self.api.any_call(choices);
        let Some(pin) = self.pin(choices, session) else {
            return;
        };
        let mut waiting = [pin.clone(), pin].map(|pin| {
            let step = session.call("server::Pin::authorize", [pin, call.clone()]);
            let slot = step
                .slot()
                .filter(|&slot| session.get::<Pending>(slot).is_some())?;
            let obligation = session.get::<Pending>(slot)?.obligation();
            if matches!(obligation, Obligation::Destination { .. }) {
                child(obligation, FREE)?;
            }
            let plain = &mut Choices::new(&[]);
            Some((slot, self.evidence(plain, session, slot, Lie::None)))
        });
        let [Some((one, evidence)), Some(other)] = &mut waiting else {
            return;
        };
        let args = [Val::Slot(*one), evidence.clone()];
        let outcome = session.call("server::flow::Pending::resume", args);
        self.twins.push(Twin {
            pending: other.0,
            evidence: other.1.clone(),
            outcome,
        });
    }

    fn end_twins(&mut self, session: &mut Session) {
        for twin in std::mem::take(&mut self.twins) {
            let args = [Val::Slot(twin.pending), twin.evidence];
            let late = session.call("server::flow::Pending::resume", args);
            late.assert_same(&twin.outcome, "a later policy changed an open call");
            session.saw(format!("twin/{}", outcome(session, &late)));
        }
    }

    /// Look at everything that depends on a choice of row.
    fn inspect(&self, choices: &mut Choices<'_>, session: &mut Session, pending: usize) {
        let name = Name::parse(self.api.name(choices)).unwrap_or_else(|_| Name::root());
        session.call(
            "server::flow::Pending::demand_for",
            [Val::Slot(pending), val(name)],
        );
    }

    fn step(&mut self, session: &mut Session, value: &Val) {
        let Some(slot) = value.slot() else { return };
        if session.get::<Pending>(slot).is_some() {
            self.open.push(slot);
        } else if let Some(ready) = session.get::<Ready>(slot) {
            let requests = ready.effects().len() + ready.failed_requests().len() + 1;
            for request in 0..requests.min(5) {
                session.call(
                    "server::flow::Ready::effect_of",
                    [Val::Slot(slot), Val::Num(request as i128)],
                );
            }
        }
    }

    fn resume(
        &mut self,
        choices: &mut Choices<'_>,
        session: &mut Session,
        pending: usize,
        lie: Lie,
    ) -> Val {
        let state = session.get::<Pending>(pending).expect("an open call");
        let from = obligation(state);
        let evidence = self.evidence(choices, session, pending, lie);
        let value = session.call(
            "server::flow::Pending::resume",
            [Val::Slot(pending), evidence],
        );
        let to = outcome(session, &value);
        let is_false = matches!(lie, Lie::Kind | Lie::Revision | Lie::Rows);
        assert!(
            is_false == (to == "ServerFault"),
            "{from} with evidence {lie:?} gave {to}"
        );
        session.saw(format!("{from}/{lie:?}/{to}"));
        value
    }

    fn authorize(
        &self,
        choices: &mut Choices<'_>,
        session: &mut Session,
        call: Val,
    ) -> Option<Val> {
        Some(match choices.below(8) {
            // Without a revision this cannot wait for evidence.
            0 => {
                let caller = Val::Slot(choices.pick(&self.callers));
                session.call(
                    "server::Server::authorize",
                    [Val::Slot(self.server), caller, call],
                )
            }
            1 => {
                let pin = self.pin(choices, session)?;
                let aliases = self.aliases(choices);
                let args = [pin, call, aliases];
                let step = session.call("server::Pin::authorize_with_aliases", args.clone());
                if step.args("Ok").is_some() {
                    let step = con("server::Pin::authorize_with_aliases", args);
                    session.call("server::flow::Step::alerts", [step]);
                }
                step
            }
            _ => {
                let pin = self.pin(choices, session)?;
                session.call("server::Pin::authorize", [pin, call])
            }
        })
    }

    /// Whether the policy allows one key at one name, by the point check.
    fn allows(&self, session: &mut Session, pin: &Val, key: &str, target: &Name) -> bool {
        let args = [pin.clone(), text(key), con("some", [val(target)])];
        let point = session.call("server::Pin::check", args.clone());
        session.call(
            "server::point::Point::alerts",
            [con("server::Pin::check", args)],
        );
        let Some([Val::Con(_, parts)]) = point.args("NeedsFacts") else {
            return point.args("Allowed").is_some();
        };
        let read = parts[0].slot().expect("a read is an object");
        let demand = con("server::point::PointRead::demand", [Val::Slot(read)]);
        let (name, revision) = session.point(read);
        let seen = self.observation(session, &name, &revision, Some(demand), true);
        let point = session.call("server::point::PointRead::finish", [Val::Slot(read), seen]);
        matches!(point.args("Ok"), Some([point]) if point.args("Allowed").is_some())
    }

    /// Take one call to its end with truthful evidence. It must be ready
    /// exactly when the point check allows every requirement.
    fn settle(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let call = self.api.any_call(choices);
        let Some(pin) = self.pin(choices, session) else {
            return;
        };
        // A batch decides about its items too, and about having none.
        let is_batch = self.api.is_batch(&call);
        let mut filtered = !self.api.filters_items(&call);
        let mut value = session.call("server::Pin::authorize", [pin.clone(), call]);
        let mut sites = None;
        while let Some(slot) = value.slot() {
            let plan = match session.get::<Pending>(slot) {
                Some(pending) => pending.plan(),
                None => session.get::<Ready>(slot).and_then(Ready::plan),
            };
            sites = sites.or_else(|| plan.and_then(concrete));
            let Some(pending) = session.get::<Pending>(slot) else {
                break;
            };
            filtered |= obligation(pending) == "FilterItems";
            // A collision or a batch failure is not a decision of the policy.
            if matches!(
                obligation(session.get(slot).unwrap()),
                "Destination" | "PartialBatch"
            ) {
                sites = None;
                session.call("server::flow::Pending::deny", [Val::Slot(slot)]);
                break;
            }
            value = self.resume(choices, session, slot, Lie::None);
        }
        // Every call of a search is subject to its filter.
        assert!(
            filtered || outcome(session, &value) != "Ready",
            "a search is ready before its items are filtered"
        );
        let Some(sites) = sites.filter(|_| !is_batch) else {
            return;
        };
        let members = sites
            .iter()
            .all(|(_, name)| self.rows.get(name).presence == Presence::Member);
        let allowed = sites
            .iter()
            .all(|(key, name)| self.allows(session, &pin, key, name));
        let ready = outcome(session, &value) == "Ready";
        assert!(!ready || allowed, "ready without permission for {sites:?}");
        if members && allowed {
            assert_ne!(
                outcome(session, &value),
                "PermissionDenied",
                "refused {sites:?}"
            );
        }
        session.saw(format!(
            "settle/{}",
            if ready { "ready" } else { "refused" }
        ));
    }

    fn act(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        match choices.below(16) {
            0..4 => {
                let call = self.api.any_call(choices);
                let Some(value) = self.authorize(choices, session, call) else {
                    return;
                };
                session.saw(format!("authorize/{}", outcome(session, &value)));
                self.examine(choices, session, &value);
                self.step(session, &value);
            }
            4..10 if !self.open.is_empty() => {
                let index = if choices.rarely(3) {
                    choices.below(self.open.len())
                } else {
                    self.open.len() - 1
                };
                let pending = self.open.remove(index);
                let lie = if choices.rarely(3) {
                    let facts = Lie::Facts;
                    choices.pick(&[Lie::Kind, Lie::Revision, Lie::Rows, facts, facts, facts])
                } else {
                    Lie::None
                };
                if choices.rarely(4) {
                    self.inspect(choices, session, pending);
                }
                let value = self.resume(choices, session, pending, lie);
                self.examine(choices, session, &value);
                self.step(session, &value);
            }
            10 if !self.open.is_empty() => {
                let pending = self.open.remove(choices.below(self.open.len()));
                if choices.rarely(3) {
                    let step = con("Pending", [Val::Slot(pending)]);
                    let made = session.call("server::flow::Step::require_ready", [step]);
                    assert!(made.args("Err").is_some(), "an open call is ready");
                    return;
                }
                let end = choices.pick(&["deny", "unavailable"]);
                let from = obligation(session.get(pending).expect("an open call"));
                let status = session.call(
                    &format!("server::flow::Pending::{end}"),
                    [Val::Slot(pending)],
                );
                session.saw(format!("{from}/{end}"));
                if let Some(status) = status.slot() {
                    session.call(
                        "server::Status::wire_eq",
                        [Val::Slot(status), Val::Slot(status)],
                    );
                }
            }
            11 => {
                let next = policy(choices, self.api, self.style);
                let before = session.revision(self.server);
                let value = session.call(
                    "server::Server::replace_policy",
                    [Val::Update(self.server), next],
                );
                let published = value.args("Ok").is_some();
                let after = session.revision(self.server);
                assert_eq!(
                    after,
                    before + u64::from(published),
                    "a refused policy was published"
                );
                session.saw(format!("replace/{published}"));
                if published {
                    self.end_twins(session);
                }
            }
            12 if choices.rarely(2) => self.begin_twins(choices, session),
            12 => {
                self.revision += 1;
                self.rows.change(choices, self.api);
            }
            13 => {
                let Some(pin) = self.pin(choices, session) else {
                    return;
                };
                let key = if choices.rarely(12) {
                    "widgets.unknown"
                } else {
                    &choices.pick(&self.api.keys)
                };
                if choices.rarely(6) {
                    session.call("server::Pin::check", [pin, text(key), con("none", [])]);
                } else {
                    let name = Name::parse(self.api.name(choices)).unwrap_or_else(|_| Name::root());
                    let allowed = self.allows(session, &pin, key, &name);
                    session.saw(format!("check/{allowed}"));
                }
            }
            14 => self.hide(choices, session),
            _ => self.settle(choices, session),
        }
    }

    /// One call twice: through names that lead to something the caller may
    /// not see, and through names that lead nowhere. The first can pass. If it
    /// is refused, or lacks a row, it must end as the second does (§4.3).
    fn hide(&mut self, choices: &mut Choices<'_>, session: &mut Session) {
        let named = |call: &Val| call.to_string().contains(ALIASES[0]);
        let Some(call) = (0..16).map(|_| self.api.any_call(choices)).find(named) else {
            return;
        };
        let Some(pin) = self.pin(choices, session) else {
            return;
        };
        let mut found = Vec::new();
        let mut unknown = Vec::new();
        for supplied in ALIASES {
            let supplied = val(Name::parse(supplied).expect("listed names are valid"));
            let target = if choices.rarely(3) {
                self.api.parent(choices)
            } else {
                self.api.name(choices)
            };
            let missing = con("Missing", [supplied.clone()]);
            found.push(match Name::parse(target) {
                Ok(target) if !choices.rarely(6) => {
                    con("Resolved", [supplied, val(target), val(Visibility::Hidden)])
                }
                _ => missing.clone(),
            });
            unknown.push(missing);
        }
        let [seen, blank] = [found, unknown].map(|aliases| {
            let args = [pin.clone(), call.clone(), Val::List(aliases)];
            let value = session.call("server::Pin::authorize_with_aliases", args);
            self.decide(session, value)
        });
        let [(seen, by_item), (blank, blank_by_item)] = [seen, blank];
        // The operation of a partial batch passed, so its items have results.
        if by_item && !blank_by_item {
            session.saw("hide/partial".into());
            return;
        }
        for (index, blank) in blank.iter().enumerate() {
            // One refusal can stand for every item.
            let refused = seen.get(index).unwrap_or(&seen[0]).as_ref();
            let refused = refused.filter(|status| match status.code() {
                Code::PermissionDenied | Code::NotFound => true,
                // A permitted call can be told that it is invalid, but not
                // because of what another item names.
                Code::InvalidArgument => blank.is_none(),
                _ => false,
            });
            let Some(status) = refused else {
                session.saw("hide/passed".into());
                continue;
            };
            assert!(
                blank.as_ref().is_some_and(|blank| status.wire_eq(blank)),
                "{status:?} shows that a name led somewhere, not {blank:?}"
            );
            session.saw(format!("hide/{:?}", status.code()));
        }
    }

    /// The refusal of a call, or of each item of a partial batch, once the
    /// policy has decided. The flag says which.
    fn decide(&mut self, session: &mut Session, mut value: Val) -> (Vec<Option<Status>>, bool) {
        let plain = &mut Choices::new(&[]);
        loop {
            let Some(slot) = value.slot() else {
                return (vec![None], false);
            };
            if let Some(status) = session.get::<Status>(slot) {
                let items = status.failed_requests();
                if items.is_empty() {
                    return (vec![Some(status.clone())], false);
                }
                let items = items.into_iter();
                return (items.map(|(_, item)| Some(item.clone())).collect(), true);
            }
            let Some(pending) = session.get::<Pending>(slot) else {
                return (vec![None], false);
            };
            if let Some(failures) = pending.batch_failures() {
                return (failures.to_vec(), true);
            }
            if obligation(pending) == "Destination" {
                return (vec![None], false);
            }
            value = self.resume(plain, session, slot, Lie::None);
        }
    }
}

/// The parts of the first constructor of this name.
fn find<'a>(value: &'a Val, name: &str) -> Option<&'a [Val]> {
    match value {
        Val::Con(found, parts)
            if found == name && !parts.iter().all(|part| part.slot().is_some()) =>
        {
            Some(parts)
        }
        Val::Con(_, parts) | Val::List(parts) => parts.iter().find_map(|part| find(part, name)),
        _ => None,
    }
}

/// The checks of a plan, if each names one row.
fn concrete(plan: &Plan) -> Option<Vec<(String, Name)>> {
    if plan.item_count() > 0 || !plan.writes().is_empty() {
        return None;
    }
    let sites = plan.checks().iter().map(|check| match check.address() {
        Address::Concrete(name) => Some((check.permission().key().to_owned(), name.clone())),
        _ => None,
    });
    sites.collect()
}

fn create<'a>(choices: &mut Choices<'_>, session: &mut Session, api: &'a Api) -> Option<World<'a>> {
    let style = choices.pick(&[Style::Full, Style::Full, Style::Additive]);
    let mut server = server(choices, session, api, style)?;
    if style == Style::Additive {
        let args = [Val::Slot(server), text("errors.example")];
        let made = session.call("server::Server::with_error_domain", args);
        server = made.slot()?;
    }
    session.call("server::Server::domain", [Val::Slot(server)]);
    session.call("server::Server::descriptor_etag", [Val::Slot(server)]);
    let callers = callers(choices, session, api, style);
    let mut rows = Rows(Vec::new());
    for _ in 0..choices.below(5) {
        rows.change(choices, api);
    }
    (!callers.is_empty()).then_some(World {
        api,
        style,
        server,
        callers,
        rows,
        open: Vec::new(),
        twins: Vec::new(),
        revision: 1,
    })
}

/// A server for a fixture or for a generated service.
fn with_world(
    choices: &mut Choices<'_>,
    session: &mut Session,
    run: impl FnOnce(&mut Choices<'_>, &mut Session, World<'_>),
) {
    let mut made = None;
    let api = schema::any(choices, 2, &mut made);
    // A policy that is refused leaves nothing to call, so try a few.
    if let Some(world) = (0..6).find_map(|_| create(choices, session, api)) {
        run(choices, session, world);
    }
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    with_world(choices, session, |choices, session, mut world| {
        for _ in 0..32 {
            world.act(choices, session);
            if choices.is_empty() {
                return;
            }
        }
    });
}

/// Both encodings of one request must be bound and decided alike.
pub fn encodings_agree(choices: &mut Choices<'_>, session: &mut Session) {
    with_world(choices, session, |choices, session, world| {
        for _ in 0..8 {
            let request = world.api.request(choices);
            if !request.has_both_forms {
                continue;
            }
            let Some(pin) = world.pin(choices, session) else {
                return;
            };
            let values: Vec<_> = ENCODINGS
                .iter()
                .map(|&encoding| {
                    session.call(
                        "server::Pin::authorize",
                        [pin.clone(), request.call(encoding)],
                    )
                })
                .collect();
            values[0].assert_same(
                &values[1],
                format_args!("the encodings of {} differ", request.json),
            );
            session.saw(format!("encodings/{}", outcome(session, &values[0])));
            if choices.is_empty() {
                return;
            }
        }
    });
}
