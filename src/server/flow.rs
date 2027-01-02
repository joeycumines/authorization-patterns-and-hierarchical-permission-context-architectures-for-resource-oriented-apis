//! The handler protocol (§4.3). Compile a call once. A task can account
//! for several checks on one physical row, but each check retains its own
//! public denial and batch position. No effects escape before the last task.

use super::verdict::{INDEPENDENT, MATCHED, UNDISCLOSED, UNEXPLAINED, Verdict};
use super::{
    Authority, Code, Demand, Effect, Method, Obligation, Observation, PolicyOutcome, Presence,
    ReadKind, Server, Status, named,
};
use crate::alias::{Alias, Aliases};
use crate::descriptor::{AccessClass, Catalog, Standard, Target, same_texts};
use crate::domain::in_domain;
use crate::policy::{self, Alert, Boundary, Decision, ErrorPolicy, Facts, Preview, Rule};
use crate::request::{Address, Call, Check, EncodedCall, Plan, bind_with_aliases};
use crate::{Name, Pattern};
use alloc::{string::String, vec::Vec};

/// One call, either ready for its transaction or waiting on the host.
#[must_use = "resolve pending checks before performing effects"]
pub enum Step {
    Ready(Ready),
    Pending(Pending),
}

impl Step {
    /// Fail closed if this handler cannot satisfy the next demand.
    pub fn require_ready(self) -> Result<Ready, Status> {
        match self {
            Self::Ready(ready) => Ok(ready),
            Self::Pending(pending) => Err(pending.deny()),
        }
    }

    /// Confidential diagnostics, also retained by every continuation.
    pub fn alerts(&self) -> &[Alert] {
        match self {
            Self::Ready(ready) => ready.alerts(),
            Self::Pending(pending) => pending.alerts(),
        }
    }
}

/// The only state that grants effects. Apply them in the transaction that
/// supplied the observations. A dry run never grants a write.
///
/// Only a decision makes one:
/// ```compile_fail,E0451
/// use authz::server::{Effect, Ready};
/// fn forge(refused: Ready, effects: Vec<Effect>) -> Ready {
///     Ready { effects, ..refused }
/// }
/// ```
#[must_use]
pub struct Ready {
    effects: Vec<Effect>,
    failed: Vec<(usize, Status)>,
    alerts: Vec<Alert>,
    plan: Option<Plan>,
    selected: Vec<Name>,
}

impl Ready {
    /// The effects of every request that passed, in request order. A partial
    /// batch leaves out failed requests, so a position here is not a request
    /// index: use [`Ready::effect_of`] to match effects with requests.
    pub fn effects(&self) -> &[Effect] {
        &self.effects
    }
    /// What the request at this index in the original batch may do, or `None`
    /// if it failed or there is no such request.
    pub fn effect_of(&self, request: usize) -> Option<&Effect> {
        let mut skipped = 0;
        for (failed, _) in self.failed.iter() {
            if *failed == request {
                return None;
            }
            if *failed < request {
                skipped += 1;
            }
        }
        if skipped > request {
            return None;
        }
        let position = request - skipped;
        if position < self.effects.len() {
            Some(&self.effects[position])
        } else {
            None
        }
    }
    /// Failed requests with their original indices, in ascending order.
    pub fn failed_requests(&self) -> &[(usize, Status)] {
        &self.failed
    }
    pub fn alerts(&self) -> &[Alert] {
        &self.alerts
    }
    /// The original binding, absent only for a nondeclarative handler.
    pub fn plan(&self) -> Option<&Plan> {
        self.plan.as_ref()
    }
    /// Search results **before** paging. Compute totals and cursors from
    /// these rows alone, never from the unfiltered input.
    pub fn selected(&self) -> &[Name] {
        &self.selected
    }
    /// The canonical parent of a single, non-wildcard List.
    pub fn list_parent(&self) -> Option<&Name> {
        if self.effects.len() == 1
            && let Effect::List(parent) = &self.effects[0]
        {
            return Some(parent);
        }
        None
    }
}

/// Evidence from the registered handler. Supply the actual storage version
/// and row identities. A policy decision is not evidence of a row, a filter,
/// a collision check or a wildcard resolution.
pub enum Evidence {
    Row(Observation),
    /// Named or deployment policy, identified by its registered name or RPC,
    /// evaluated at the pinned revision (empty for a read-free authorization).
    Policy {
        name: String,
        revision: String,
        outcome: PolicyOutcome,
    },
    /// All matches for a wildcard Get, at the given revision.
    Matches {
        revision: String,
        rows: Vec<Observation>,
    },
    /// All candidate parents of a wildcard Search.
    Parents {
        revision: String,
        rows: Vec<Observation>,
    },
    /// All candidate items before paging. No implicit allow on missing facts.
    Items {
        revision: String,
        rows: Vec<Observation>,
    },
    /// Destination selected in the transaction. A member means a collision.
    Destination(Observation),
    /// Late storage or validation failures, not authorization decisions. Give
    /// each index once, and none that has failed already. A permission denial
    /// or a taken name is not a late failure. Any of these is a server fault.
    Batch {
        revision: String,
        failures: Vec<(usize, Status)>,
    },
}

struct Need {
    // Empty for a row that only has to be there.
    key: String,
    denial: Status,
    item: Option<usize>,
    // The place of its denial among the causes of a refusal.
    group: u8,
    // Declaration order within the operation or item, not physical read order.
    order: usize,
    // The caller may learn that this row is absent.
    disclose: bool,
    // This is the row the request addresses.
    addressed: bool,
    role: Role,
}

impl Need {
    fn presence(denial: &Status, item: Option<usize>, addressed: bool) -> Self {
        Self {
            key: String::new(),
            denial: denial.clone(),
            item,
            group: UNEXPLAINED,
            order: 0,
            disclose: false,
            addressed,
            role: Role::Subject,
        }
    }
}

/// What a row that fails means for the call (§4.3).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// The caller named the row openly. The call is refused.
    Known,
    /// The caller may not see that its name led here. The call goes on as if
    /// the name were unknown.
    Hidden,
    /// An unknown name in place of a hidden one would need this row, so the
    /// row tells only what a refusal says.
    Witness,
    /// The call fails without this row, whatever its requirements are.
    Subject,
}

#[derive(PartialEq, Eq)]
enum Release {
    CheckOnly,
    ResolveRead,
    /// The destination takes over what the source held.
    Relocate,
    /// The destination is independent of what else the call changes.
    Beside,
}

struct Task {
    work: Obligation,
    denial: Status,
    needs: Vec<Need>,
    release: Release,
    // Each alternative is a complete served read, never just its first key.
    reads: Vec<Vec<(String, Target)>>,
}

impl Task {
    fn new(work: Obligation, denial: Status) -> Self {
        Self {
            work,
            denial,
            needs: Vec::new(),
            release: Release::CheckOnly,
            reads: Vec::new(),
        }
    }
}

/// An owned, single-use continuation. It has no effect accessor. Inspect
/// [`Self::obligation`], await the requested evidence, then call
/// [`Self::resume`]. A refusal or storage failure ends the call.
///
/// An obligation is discharged once, so no evidence can be tried after other
/// evidence was refused:
/// ```compile_fail,E0382
/// use authz::server::{Evidence, Pending};
/// fn retry(pending: Pending, first: Evidence, second: Evidence) {
///     if pending.resume(first).is_err() {
///         let _ = pending.resume(second);
///     }
/// }
/// ```
#[must_use]
pub struct Pending {
    revision: String,
    subject: String,
    domain: String,
    alerts: Vec<Alert>,
    rules: Vec<Rule>,
    predicates: Vec<String>,
    errors: ErrorPolicy,
    plan: Option<Plan>,
    tasks: Vec<Task>,
    cursor: usize,
    effects: Vec<Effect>,
    statuses: Vec<Option<Status>>,
    verdict: Verdict,
    verdicts: Vec<Verdict>,
    batch_denial: Option<Status>,
    outer: usize,
    // A known atomic refusal waits for the outer requirements, but never
    // schedules a row read for an item.
    refuse_after: Option<usize>,
    // Absence may be disclosed only after every independent check passes.
    missing: bool,
    partial: bool,
    unbound: bool,
    op_hides_missing: bool,
    hides_missing: bool,
    all_failed: String,
    invalid: bool,
    allow_missing: bool,
    kind: ReadKind,
    parents: Option<Vec<Name>>,
    selected: Vec<Name>,
    // The first task that can still share its row with a new requirement.
    open: usize,
    batch: Option<Deferred>,
}

/// A call whose operation is authorized before the names of its items are
/// looked up, the aliases among the operation's own names, and what its pin
/// judges by besides the state of a [`Pending`].
pub(super) struct Deferred {
    call: EncodedCall,
    aliases: Vec<Alias>,
    descriptor_etag: String,
    boundaries: Vec<Boundary>,
    principal: String,
    session: String,
}

impl Deferred {
    pub(super) fn of(
        phased: bool,
        plan: &Plan,
        server: &Server,
        auth: &Authority,
        call: Call<'_>,
        aliases: &[Alias],
    ) -> Option<Self> {
        if !phased {
            return None;
        }
        if plan.items.is_empty() {
            return None;
        }
        Some(Self {
            call: call.to_encoded(),
            aliases: aliases.to_vec(),
            descriptor_etag: server.descriptor_etag.clone(),
            boundaries: server.boundaries().to_vec(),
            principal: auth.principal.clone(),
            session: auth.session.clone(),
        })
    }

    fn began_on(&self, server: &Server, auth: &Authority) -> bool {
        self.descriptor_etag == server.descriptor_etag
            && policy::same_boundaries(&self.boundaries, server.boundaries())
            && self.principal == auth.principal
            && self.session == auth.session
    }
}

impl Pending {
    pub fn obligation(&self) -> &Obligation {
        &self.tasks[self.cursor].work
    }
    pub fn revision(&self) -> &str {
        &self.revision
    }
    pub fn subject_context(&self) -> &str {
        &self.subject
    }
    pub fn alerts(&self) -> &[Alert] {
        &self.alerts
    }
    pub fn plan(&self) -> Option<&Plan> {
        self.plan.as_ref()
    }

    /// Parents that passed the first filter, for a subsequent item scan.
    pub fn selected_parents(&self) -> Option<&[Name]> {
        match &self.parents {
            Some(parents) => Some(parents),
            None => None,
        }
    }

    /// Facts and fallible-grant handles required for one candidate row of
    /// the current obligation (`Read`, `Resolve`, `FilterParents`,
    /// `FilterItems`, or `Destination`). Returns `None` when `target` is
    /// not a valid candidate for the current obligation.
    pub fn demand_for(&self, target: &Name) -> Option<Demand> {
        if self.cursor >= self.tasks.len() {
            return None;
        }
        let task = &self.tasks[self.cursor];
        match &task.work {
            Obligation::Read(demand) => {
                if *target != demand.target {
                    return None;
                }
                Some(demand.clone())
            }
            Obligation::Resolve { key, candidates }
            | Obligation::FilterParents { key, candidates } => {
                if !candidates.matches(target) {
                    return None;
                }
                Some(self.key_demand(key, target))
            }
            Obligation::FilterItems { key, patterns } => {
                if !in_domain(patterns, target) {
                    return None;
                }
                if !selected_parent(&self.parents, target) {
                    return Some(Demand::new(target));
                }
                Some(self.key_demand(key, target))
            }
            Obligation::Destination {
                parent,
                id,
                patterns,
                ..
            } => {
                if target.parent() != *parent
                    || !in_domain(patterns, target)
                    || !matches_id(id, target)
                {
                    return None;
                }
                Some(self.destination_demand(&task.reads, target))
            }
            Obligation::BatchAliases
            | Obligation::PartialBatch
            | Obligation::HandlerPolicy(_)
            | Obligation::DeploymentPolicy(_) => None,
        }
    }

    /// Registered predicates that may be needed when evaluating candidate
    /// rows of the current obligation, useful before fetching row attributes.
    pub fn predicates(&self) -> Vec<String> {
        if self.cursor >= self.tasks.len() {
            return Vec::new();
        }
        let task = &self.tasks[self.cursor];
        match &task.work {
            Obligation::Read(demand) => demand.predicates().to_vec(),
            Obligation::Resolve { key, candidates }
            | Obligation::FilterParents { key, candidates } => {
                let mut out = Vec::new();
                collect_pattern_predicates(self, key, candidates, &mut out);
                out
            }
            Obligation::FilterItems { key, patterns } => {
                let mut out = Vec::new();
                collect_items_predicates(self, key, patterns, &mut out);
                out
            }
            Obligation::Destination {
                parent,
                id,
                patterns,
                ..
            } => collect_destination_predicates(self, &task.reads, parent, id, patterns),
            Obligation::BatchAliases
            | Obligation::PartialBatch
            | Obligation::HandlerPolicy(_)
            | Obligation::DeploymentPolicy(_) => Vec::new(),
        }
    }

    fn key_demand(&self, key: &String, target: &Name) -> Demand {
        let mut demand = Demand::new(target);
        self.include_key_demand(&mut demand, key, target);
        demand
    }

    fn include_key_demand(&self, demand: &mut Demand, key: &String, target: &Name) {
        if matches!(
            policy::preview(&self.rules, key, target, self.errors),
            Preview::Pending
        ) && super::supported(&self.rules, key, target, &self.predicates)
        {
            demand.include_rules(&self.rules, &self.subject, &self.revision, key);
        }
    }

    fn include_read_demand(&self, demand: &mut Demand, read: &[(String, Target)], target: &Name) {
        for (key, req_target) in read.iter() {
            if matches!(req_target, Target::Resource(_)) {
                self.include_key_demand(demand, key, target);
            }
        }
    }

    pub(super) fn destination_demand(
        &self,
        reads: &[Vec<(String, Target)>],
        target: &Name,
    ) -> Demand {
        if any_read_allowed(self, reads, target) {
            return Demand::new(target);
        }
        let mut demand = Demand::new(target);
        for read in reads.iter() {
            if read_visibility(self, read, target) == ReadVisibility::Pending {
                self.include_read_demand(&mut demand, read, target);
            }
        }
        demand
    }

    /// At the partial batch boundary, skip every failed item. Indices
    /// always refer to the original request, not a compacted result.
    pub fn batch_failures(&self) -> Option<&[Option<Status>]> {
        if matches!(self.obligation(), Obligation::PartialBatch) {
            Some(&self.statuses)
        } else {
            None
        }
    }

    /// Use this if the handler cannot discharge the requested obligation.
    pub fn deny(self) -> Status {
        let task = &self.tasks[self.cursor];
        let mut status = match self.verdict.cause() {
            Some(denial) if serves_operation(task) => denial.clone(),
            _ => task.denial.clone(),
        };
        status.alerts = self.alerts;
        status
    }

    /// Stop on a storage or handler failure without losing diagnostics.
    pub fn unavailable(self) -> Status {
        let mut status = Status::unavailable(&self.domain);
        status.alerts = self.alerts;
        status
    }

    /// Consume exactly one demand. Supplying the wrong kind of evidence,
    /// target, or revision is a host fault and never yields effects.
    pub fn resume(mut self, evidence: Evidence) -> Result<Step, Status> {
        if let Err(mut status) = self.apply(evidence) {
            status.alerts = self.alerts;
            return Err(status);
        }
        self.cursor += 1;
        self.advance()
    }

    fn apply(&mut self, evidence: Evidence) -> Result<(), Status> {
        let task = &self.tasks[self.cursor];
        match (&task.work, evidence) {
            (Obligation::Read(demand), Evidence::Row(row)) => {
                if row.name != demand.target || row.revision != self.revision {
                    return Err(Status::fault(&self.domain));
                }
                self.observe(row)
            }
            (
                Obligation::DeploymentPolicy(expected) | Obligation::HandlerPolicy(expected),
                Evidence::Policy {
                    name,
                    revision,
                    outcome,
                },
            ) if name == *expected && revision == self.revision => match &outcome {
                PolicyOutcome::Allowed => Ok(()),
                PolicyOutcome::Denied {
                    permission,
                    resource,
                } => Err(named::denial(&self.domain, permission, resource)),
            },
            (Obligation::Resolve { .. }, Evidence::Matches { revision, rows })
                if revision == self.revision =>
            {
                self.resolve(&rows)
            }
            (
                Obligation::FilterParents { key, candidates },
                Evidence::Parents { revision, rows },
            ) if revision == self.revision => {
                let allowed = filter_parents(&rows, candidates, key, self)?;
                self.parents = Some(allowed);
                Ok(())
            }
            (Obligation::FilterItems { key, patterns }, Evidence::Items { revision, rows })
                if revision == self.revision =>
            {
                self.selected = filter_items(&rows, patterns, key, self)?;
                Ok(())
            }
            (
                Obligation::Destination {
                    parent,
                    patterns,
                    id,
                    item,
                },
                Evidence::Destination(row),
            ) => {
                if row.revision != self.revision
                    || row.name.parent() != *parent
                    || !in_domain(patterns, &row.name)
                    || !matches_id(id, &row.name)
                {
                    return Err(Status::fault(&self.domain));
                }
                let index = effect_index(*item);
                if let Presence::Member(facts) = &row.row {
                    let status = collision(task, self, &row.name, facts);
                    if self.partial && item.is_some() {
                        self.statuses[index] = Some(status);
                        return Ok(());
                    }
                    return Err(status);
                }
                let Some(effect) =
                    destination_effect(&task.release, &self.effects[index], row.name)
                else {
                    return Err(Status::fault(&self.domain));
                };
                self.effects[index] = effect;
                Ok(())
            }
            (Obligation::PartialBatch, Evidence::Batch { revision, failures })
                if revision == self.revision =>
            {
                record_failures(&mut self.statuses, failures, &self.domain)
            }
            _ => Err(Status::fault(&self.domain)),
        }
    }

    fn observe(&mut self, row: Observation) -> Result<(), Status> {
        let absent = !matches!(row.row, Presence::Member(_));
        let count = self.tasks[self.cursor].needs.len();
        let mut i = 0;
        while i < count {
            self.observe_requirement(&row, i, absent);
            i += 1;
        }
        Ok(())
    }

    fn observe_requirement(&mut self, row: &Observation, i: usize, absent: bool) {
        let need = &self.tasks[self.cursor].needs[i];
        if need.role == Role::Subject {
            let (item, addressed) = (need.item, need.addressed);
            // A refusal stands, whether or not the row exists.
            if absent && !self.is_refused(item) {
                self.lack(item, addressed);
            }
            return;
        }
        if passes(self, &need.key, row) {
            return;
        }
        if need.role == Role::Hidden {
            let (item, addressed) = (need.item, need.addressed);
            self.lose(item, addressed);
        } else if absent && self.may_lose(need) {
            self.lose_need(i);
        } else {
            self.deny_need(i);
        }
    }

    /// Whether an absence is what the caller learns, not a denial. An upsert
    /// creates the row instead.
    fn may_lose(&self, need: &Need) -> bool {
        need.disclose && !self.upsert(need.item)
    }

    fn lose_need(&mut self, i: usize) {
        let need = &self.tasks[self.cursor].needs[i];
        let witness = need.role == Role::Witness;
        let independent = is_independent(need);
        let item = need.item;
        let addressed = need.addressed;
        let group = need.group;
        let order = need.order;
        let denial = need.denial.clone();
        self.explain_if(independent, item, group, order, &denial);
        if !witness {
            self.lose(item, addressed);
        }
    }

    fn deny_need(&mut self, i: usize) {
        let need = &self.tasks[self.cursor].needs[i];
        let item = need.item;
        let group = need.group;
        let order = need.order;
        let witness = need.role == Role::Witness;
        let denial = need.denial.clone();
        self.explain(item, group, order, &denial);
        if witness {
            self.conceal(item);
        } else {
            self.refuse(item);
        }
    }

    /// Exactly one match may stand for a wildcard. Whatever else was found
    /// reads as the denial it would be with no match at all.
    fn resolve(&mut self, rows: &[Observation]) -> Result<(), Status> {
        let task = &self.tasks[self.cursor];
        let Obligation::Resolve { key, candidates } = &task.work else {
            return Err(Status::fault(&self.domain));
        };
        if task.needs.is_empty() {
            return Err(Status::fault(&self.domain));
        }
        let need = &task.needs[0];
        if need.role == Role::Hidden {
            return self.resolve_hidden(rows);
        }
        let item = need.item;
        let addressed = need.addressed;
        let order = need.order;
        let denial = need.denial.clone();
        if rows.is_empty() {
            let disclose = need.disclose;
            if !addressed {
                self.explain(item, INDEPENDENT, order, &denial);
            }
            if disclose {
                self.lose(item, addressed);
            } else {
                self.refuse(item);
            }
            return Ok(());
        }
        if !are_candidates(rows, candidates, &self.revision) {
            return Err(Status::fault(&self.domain));
        }
        if rows.len() != 1 {
            let alert = Alert::non_unique(key, Name::root());
            let primary = task.denial.clone();
            self.alerts.push(alert);
            if addressed {
                for row in rows {
                    self.explain_shared(item, &row.name);
                }
                // Several rows have no requirement of their own to report.
                self.explain(item, MATCHED, 0, &primary);
            } else {
                self.explain(item, INDEPENDENT, order, &denial);
            }
            self.refuse(item);
            return Ok(());
        }
        let row = &rows[0];
        let passed = passes(self, key, row);
        // An operation-level wildcard in a batch authorizes the operation. It
        // does not address item zero (which may not exist).
        let fills = task.release == Release::ResolveRead;
        if addressed {
            self.explain_shared(item, &row.name);
        }
        if !passed {
            self.explain(item, matched_group(addressed), order, &denial);
            self.refuse(item);
            return Ok(());
        }
        if fills { self.fill(&row.name) } else { Ok(()) }
    }

    /// The same for a wildcard under a hidden name. Unless one row passes, the
    /// name counts as unknown.
    fn resolve_hidden(&mut self, rows: &[Observation]) -> Result<(), Status> {
        let task = &self.tasks[self.cursor];
        let Obligation::Resolve { key, candidates } = &task.work else {
            return Err(Status::fault(&self.domain));
        };
        let item = task.needs[0].item;
        let addressed = task.needs[0].addressed;
        let fills = task.release == Release::ResolveRead;
        if !are_candidates(rows, candidates, &self.revision) {
            return Err(Status::fault(&self.domain));
        }
        if rows.len() > 1 {
            let alert = Alert::non_unique(key, Name::root());
            self.alerts.push(alert);
            self.lose(item, addressed);
            return Ok(());
        }
        if rows.is_empty() || !passes(self, key, &rows[0]) {
            self.lose(item, addressed);
            return Ok(());
        }
        if fills {
            self.fill(&rows[0].name)
        } else {
            Ok(())
        }
    }

    /// The one resource that a wildcard read returns.
    fn fill(&mut self, name: &Name) -> Result<(), Status> {
        if self.effects.len() != 1 || self.batch_denial.is_some() {
            return Err(Status::fault(&self.domain));
        }
        self.effects[0] = Effect::Read(name.clone());
        Ok(())
    }

    /// A requirement on another field that names the matched row would fail
    /// if that row were absent, so it explains a refusal either way.
    fn explain_shared(&mut self, item: Option<usize>, name: &Name) {
        let found = first_reading(&self.tasks, self.open, name);
        if found < self.tasks.len() {
            self.explain_task(item, found);
        }
    }

    fn explain_task(&mut self, item: Option<usize>, index: usize) {
        let count = self.tasks[index].needs.len();
        let mut i = 0;
        while i < count {
            let need = &self.tasks[index].needs[i];
            // A denial under a hidden name is never what a refusal says.
            let explains = need.group == INDEPENDENT && need.role != Role::Hidden;
            if explains && same_item(need.item, item) {
                let order = need.order;
                let denial = need.denial.clone();
                self.explain(item, INDEPENDENT, order, &denial);
            }
            i += 1;
        }
    }

    /// Record a denial that would explain a refusal, without refusing.
    fn explain(&mut self, item: Option<usize>, group: u8, order: usize, denial: &Status) {
        match item {
            None => self.verdict.add(group, order, denial),
            Some(index) => {
                self.verdicts[index].add(group, order, denial);
                self.publish(index);
            }
        }
    }

    fn explain_if(
        &mut self,
        applies: bool,
        item: Option<usize>,
        group: u8,
        order: usize,
        denial: &Status,
    ) {
        if !applies {
            return;
        }
        self.explain(item, group, order, denial);
    }

    fn refuse(&mut self, item: Option<usize>) {
        match item {
            None => self.verdict.refuse(),
            Some(index) => {
                self.verdicts[index].refuse();
                self.settle(index);
            }
        }
    }

    fn mark_absent(&mut self, item: Option<usize>) {
        match item {
            None => self.verdict.mark_absent(),
            Some(index) => {
                self.verdicts[index].mark_absent();
                self.settle(index);
            }
        }
    }

    fn conceal(&mut self, item: Option<usize>) {
        match item {
            None => self.verdict.conceal(),
            Some(index) => {
                self.verdicts[index].conceal();
                self.settle(index);
            }
        }
    }

    /// The verdict on an item changed, and may refuse it now.
    fn settle(&mut self, index: usize) {
        if !self.partial && self.verdicts[index].is_refused() {
            // The evidence may have been requested for an outer permission
            // too. Finish the outer phase before reporting a refusal due to
            // any item sharing this physical row.
            self.refuse_after = Some(self.outer);
        }
        self.publish(index);
    }

    /// What an operation's own hidden alias would have answered if it had led
    /// nowhere, for a partial batch whose items may not contradict it (§4.3).
    fn operation_fallback(&self) -> Option<Status> {
        if !self.partial {
            return None;
        }
        if self.verdict.is_concealed() {
            return match self.verdict.cause() {
                Some(denial) => Some(denial.clone()),
                None => None,
            };
        }
        if self.op_hides_missing {
            return Some(Status::not_found(&self.domain));
        }
        None
    }

    /// An atomic batch never names an item.
    fn publish(&mut self, index: usize) {
        if !self.partial {
            return;
        }
        if let Some(denial) = self.verdicts[index].refusal() {
            let status = match self.operation_fallback() {
                Some(fallback) => fallback,
                None => denial.clone(),
            };
            self.statuses[index] = Some(status);
        }
    }

    fn is_refused(&self, item: Option<usize>) -> bool {
        match item {
            None => self.verdict.is_refused(),
            Some(index) => self.verdicts[index].is_refused(),
        }
    }

    fn is_undisclosed(&self, item: Option<usize>) -> bool {
        match item {
            None => self.verdict.is_undisclosed(),
            Some(index) => self.verdicts[index].is_undisclosed(),
        }
    }

    /// A row is absent and its own requirements let the caller know. The
    /// addressed row has one absence, which any of its requirements can keep.
    fn lose(&mut self, item: Option<usize>, addressed: bool) {
        if addressed && self.is_undisclosed(item) {
            self.refuse(item);
        } else {
            self.lack(item, addressed);
        }
    }

    /// The caller may learn that a row is absent.
    fn lack(&mut self, item: Option<usize>, addressed: bool) {
        self.mark_absent(item);
        if let Some(index) = item {
            if let Some(fallback) = self.operation_fallback() {
                self.statuses[index] = Some(fallback);
            } else if addressed && self.verdicts[index].spares() {
                self.effects[index] = Effect::NoChange;
            } else {
                record_item(&mut self.statuses, index, Status::not_found(&self.domain));
            }
            return;
        }
        if !(addressed && self.spares()) {
            self.missing = true;
        }
    }

    /// Whether the resource that the call deletes may be gone.
    fn spares(&self) -> bool {
        self.allow_missing && self.kind == ReadKind::Delete
    }

    fn upsert(&self, item: Option<usize>) -> bool {
        let Some(index) = item else {
            return self.allow_missing && self.kind != ReadKind::Delete;
        };
        match &self.plan {
            Some(plan) => item_upserts(plan, index),
            None => false,
        }
    }
}

fn record_item(statuses: &mut Vec<Option<Status>>, index: usize, status: Status) {
    if let Some(previous) = &statuses[index]
        && previous.code() == Code::PermissionDenied
    {
        return;
    }
    statuses[index] = Some(status);
}

fn record_failures(
    statuses: &mut Vec<Option<Status>>,
    failures: Vec<(usize, Status)>,
    domain: &str,
) -> Result<(), Status> {
    for (index, status) in failures.iter() {
        if *index >= statuses.len()
            || statuses[*index].is_some()
            || !status.alerts.is_empty()
            || matches!(status.failure, super::Failure::AllFailed { .. })
            || matches!(status.code(), Code::PermissionDenied | Code::AlreadyExists)
        {
            return Err(Status::fault(domain));
        }
        statuses[*index] = Some(status.clone());
    }
    Ok(())
}

fn matches_id(id: &str, name: &Name) -> bool {
    let segments = name.segments();
    id.is_empty() || (!segments.is_empty() && segments[segments.len() - 1] == id)
}

/// What the call may do once its destination is known to be free. The source
/// of a relocation is a resource, updated or deleted.
fn destination_effect(release: &Release, prior: &Effect, destination: Name) -> Option<Effect> {
    match (prior, release) {
        (Effect::Write(source) | Effect::Delete(source), Release::Relocate) => Some(Effect::Move {
            source: source.clone(),
            destination,
        }),
        (Effect::Write(target), Release::Beside) => Some(Effect::WriteAndCreate {
            target: target.clone(),
            created: destination,
        }),
        (Effect::Delete(target), Release::Beside) => Some(Effect::DeleteAndCreate {
            target: target.clone(),
            created: destination,
        }),
        (Effect::Write(_), _) => Some(Effect::Write(destination)),
        // What a stream creates is its handler's to know.
        (Effect::OpenStream, _) => Some(Effect::OpenStream),
        _ => None,
    }
}

/// The effect of a call that creates the very name it changes.
fn replacing_effect(prior: &Effect, name: &Name) -> Effect {
    match prior {
        Effect::Delete(_) => Effect::DeleteAndCreate {
            target: name.clone(),
            created: name.clone(),
        },
        _ => prior.clone(),
    }
}

fn same_item(a: Option<usize>, b: Option<usize>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

fn effect_index(item: Option<usize>) -> usize {
    match item {
        Some(i) => i,
        None => 0,
    }
}

fn passes(state: &Pending, key: &String, row: &Observation) -> bool {
    match &row.row {
        Presence::Member(facts) => authorized(state, key, &row.name, facts),
        Presence::Absent | Presence::NonMember => false,
    }
}

/// Bulk observations cannot discharge an unregistered predicate any
/// more than a point decision can. Ignore facts for such obligations.
fn authorized(state: &Pending, key: &String, target: &Name, facts: &Facts) -> bool {
    match policy::preview(&state.rules, key, target, state.errors) {
        Preview::Refuse => return false,
        Preview::Allowed => return true,
        Preview::Pending => {}
    }
    if !super::supported(&state.rules, key, target, &state.predicates) {
        return false;
    }
    policy::decide(
        &state.rules,
        key,
        target,
        facts,
        state.errors,
        &state.subject,
        &state.revision,
    ) == Decision::Allow
}

fn are_candidates(rows: &[Observation], candidates: &Pattern, revision: &String) -> bool {
    for row in rows {
        if row.revision != *revision || !candidates.matches(&row.name) {
            return false;
        }
    }
    true
}

fn filter_parents(
    rows: &[Observation],
    range: &Pattern,
    key: &String,
    state: &Pending,
) -> Result<Vec<Name>, Status> {
    let mut out = Vec::new();
    for row in rows {
        if row.revision != state.revision || !range.matches(&row.name) {
            return Err(Status::fault(&state.domain));
        }
        if passes(state, key, row) {
            out.push(row.name.clone());
        }
    }
    Ok(out)
}

fn selected_parent(parents: &Option<Vec<Name>>, name: &Name) -> bool {
    let Some(parents) = parents else {
        return true;
    };
    let parent = name.parent();
    for candidate in parents.iter() {
        if parent == *candidate {
            return true;
        }
    }
    false
}

fn filter_items(
    rows: &[Observation],
    domain: &[Pattern],
    key: &String,
    state: &Pending,
) -> Result<Vec<Name>, Status> {
    let mut out = Vec::new();
    for row in rows {
        if row.revision != state.revision || !in_domain(domain, &row.name) {
            return Err(Status::fault(&state.domain));
        }
        if selected_parent(&state.parents, &row.name) && passes(state, key, row) {
            out.push(row.name.clone());
        }
    }
    Ok(out)
}

/// A served read must pass as a whole. In particular a second root
/// requirement can block disclosure even if the parent list key holds.
fn collision(task: &Task, state: &Pending, name: &Name, facts: &Facts) -> Status {
    for read in task.reads.iter() {
        if readable(read, state, name, facts) {
            return Status::already_exists(&task.denial.domain);
        }
    }
    task.denial.clone()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ReadVisibility {
    Allowed,
    Pending,
    Refused,
}

fn read_visibility(state: &Pending, read: &[(String, Target)], target: &Name) -> ReadVisibility {
    if read.is_empty() {
        return ReadVisibility::Refused;
    }
    let mut pending = false;
    for (key, req_target) in read.iter() {
        match req_target {
            Target::Root => {
                if !matches!(
                    policy::preview(&state.rules, key, &Name::root(), state.errors),
                    Preview::Allowed
                ) {
                    return ReadVisibility::Refused;
                }
            }
            Target::Parent(_) | Target::ParentOf(_) => {
                if !matches!(
                    policy::preview(&state.rules, key, &target.parent(), state.errors),
                    Preview::Allowed
                ) {
                    return ReadVisibility::Refused;
                }
            }
            Target::Resource(_) => match policy::preview(&state.rules, key, target, state.errors) {
                Preview::Allowed => {}
                Preview::Refuse => return ReadVisibility::Refused,
                Preview::Pending => {
                    if super::supported(&state.rules, key, target, &state.predicates) {
                        pending = true;
                    } else {
                        return ReadVisibility::Refused;
                    }
                }
            },
        }
    }
    if pending {
        ReadVisibility::Pending
    } else {
        ReadVisibility::Allowed
    }
}

/// What the best of several complete reads shows without the row.
pub(super) fn visibility(
    state: &Pending,
    reads: &[Vec<(String, Target)>],
    target: &Name,
) -> ReadVisibility {
    let mut best = ReadVisibility::Refused;
    for read in reads {
        match read_visibility(state, read, target) {
            ReadVisibility::Allowed => return ReadVisibility::Allowed,
            ReadVisibility::Pending => best = ReadVisibility::Pending,
            ReadVisibility::Refused => {}
        }
    }
    best
}

/// Whether one of several complete reads shows a row with these facts.
pub(super) fn shows(
    state: &Pending,
    reads: &[Vec<(String, Target)>],
    name: &Name,
    facts: &Facts,
) -> bool {
    for read in reads {
        if readable(read, state, name, facts) {
            return true;
        }
    }
    false
}

fn destination_read_static(
    state: &Pending,
    read: &[(String, Target)],
    parent: &Name,
) -> ReadVisibility {
    if read.is_empty() {
        return ReadVisibility::Refused;
    }
    let mut has_resource = false;
    for (key, req_target) in read.iter() {
        match req_target {
            Target::Root => {
                if !matches!(
                    policy::preview(&state.rules, key, &Name::root(), state.errors),
                    Preview::Allowed
                ) {
                    return ReadVisibility::Refused;
                }
            }
            Target::Parent(_) | Target::ParentOf(_) => {
                if !matches!(
                    policy::preview(&state.rules, key, parent, state.errors),
                    Preview::Allowed
                ) {
                    return ReadVisibility::Refused;
                }
            }
            Target::Resource(_) => {
                has_resource = true;
            }
        }
    }
    if has_resource {
        ReadVisibility::Pending
    } else {
        ReadVisibility::Allowed
    }
}

fn scope_touches_parent(scope: &Name, parent: &Name) -> bool {
    scope.covers(parent) || parent.covers(scope)
}

fn scope_touches_parents(parents: &Option<Vec<Name>>, scope: &Name) -> bool {
    let Some(parents) = parents else {
        return true;
    };
    for parent in parents.iter() {
        if scope_touches_parent(scope, parent) {
            return true;
        }
    }
    false
}

fn destination_scope_reaches(patterns: &[Pattern], parent: &Name, id: &str, scope: &Name) -> bool {
    if !scope_touches_parent(scope, parent) {
        return false;
    }
    for pattern in patterns.iter() {
        if pattern.reaches(scope)
            && (scope.segments().len() < pattern.atoms.len() || matches_id(id, scope))
        {
            return true;
        }
    }
    false
}

fn collect_pattern_predicates(
    state: &Pending,
    key: &String,
    pattern: &Pattern,
    out: &mut Vec<String>,
) {
    for rule in state.rules.iter() {
        if rule.selects(key)
            && pattern.reaches(&rule.scope)
            && let Some(predicate) = &rule.predicate
            && state.predicates.contains(predicate)
            && !out.contains(predicate)
        {
            out.push(predicate.clone());
        }
    }
}

fn any_read_allowed(state: &Pending, reads: &[Vec<(String, Target)>], target: &Name) -> bool {
    for read in reads.iter() {
        if read_visibility(state, read, target) == ReadVisibility::Allowed {
            return true;
        }
    }
    false
}

fn any_destination_read_allowed(
    state: &Pending,
    reads: &[Vec<(String, Target)>],
    parent: &Name,
) -> bool {
    for read in reads.iter() {
        if destination_read_static(state, read, parent) == ReadVisibility::Allowed {
            return true;
        }
    }
    false
}

fn patterns_reach(patterns: &[Pattern], scope: &Name) -> bool {
    for pattern in patterns.iter() {
        if pattern.reaches(scope) {
            return true;
        }
    }
    false
}

fn collect_items_predicates(
    state: &Pending,
    key: &String,
    patterns: &[Pattern],
    out: &mut Vec<String>,
) {
    for rule in state.rules.iter() {
        if rule.selects(key)
            && scope_touches_parents(&state.parents, &rule.scope)
            && patterns_reach(patterns, &rule.scope)
            && let Some(predicate) = &rule.predicate
            && state.predicates.contains(predicate)
            && !out.contains(predicate)
        {
            out.push(predicate.clone());
        }
    }
}

fn collect_destination_key_predicates(
    state: &Pending,
    key: &String,
    parent: &Name,
    id: &str,
    patterns: &[Pattern],
    out: &mut Vec<String>,
) {
    for rule in state.rules.iter() {
        if rule.selects(key)
            && destination_scope_reaches(patterns, parent, id, &rule.scope)
            && let Some(predicate) = &rule.predicate
            && state.predicates.contains(predicate)
            && !out.contains(predicate)
        {
            out.push(predicate.clone());
        }
    }
}

fn collect_destination_read_predicates(
    state: &Pending,
    read: &[(String, Target)],
    parent: &Name,
    id: &str,
    patterns: &[Pattern],
    out: &mut Vec<String>,
) {
    for (key, req_target) in read.iter() {
        if matches!(req_target, Target::Resource(_)) {
            collect_destination_key_predicates(state, key, parent, id, patterns, out);
        }
    }
}

fn collect_destination_predicates(
    state: &Pending,
    reads: &[Vec<(String, Target)>],
    parent: &Name,
    id: &str,
    patterns: &[Pattern],
) -> Vec<String> {
    if any_destination_read_allowed(state, reads, parent) {
        return Vec::new();
    }
    let mut out = Vec::new();
    for read in reads.iter() {
        if destination_read_static(state, read, parent) == ReadVisibility::Pending {
            collect_destination_read_predicates(state, read, parent, id, patterns, &mut out);
        }
    }
    out
}

fn readable(read: &[(String, Target)], state: &Pending, name: &Name, facts: &Facts) -> bool {
    for (key, target) in read {
        let ok = match target {
            Target::Resource(_) => authorized(state, key, name, facts),
            Target::Root => matches!(
                policy::preview(&state.rules, key, &Name::root(), state.errors),
                Preview::Allowed
            ),
            Target::Parent(_) | Target::ParentOf(_) => matches!(
                policy::preview(&state.rules, key, &name.parent(), state.errors),
                Preview::Allowed
            ),
        };
        if !ok {
            return false;
        }
    }
    !read.is_empty()
}

impl Pending {
    fn start(auth: &Authority, domain: &str, kind: ReadKind, errors: ErrorPolicy) -> Self {
        Self {
            revision: auth.revision.clone(),
            subject: auth.subject.clone(),
            domain: String::from(domain),
            alerts: auth.alerts.clone(),
            // Read-free calls need neither rule copies nor a storage version.
            rules: Vec::new(),
            predicates: Vec::new(),
            errors,
            plan: None,
            tasks: Vec::new(),
            cursor: 0,
            effects: Vec::new(),
            statuses: Vec::new(),
            verdict: Verdict::open(false),
            verdicts: Vec::new(),
            batch_denial: None,
            outer: 0,
            refuse_after: None,
            missing: false,
            partial: false,
            unbound: false,
            op_hides_missing: false,
            hides_missing: false,
            all_failed: String::new(),
            invalid: false,
            allow_missing: false,
            kind,
            parents: None,
            selected: Vec::new(),
            open: 0,
            batch: None,
        }
    }

    /// Judges rows by an authority, on behalf of no call.
    pub(super) fn judge(server: &Server, auth: &Authority) -> Self {
        let mut state = Self::start(auth, server.domain(), ReadKind::Read, server.errors);
        state.rules = auth.rules.clone();
        state.predicates = server.handlers.predicates.clone();
        state
    }

    /// The host's evidence does not fit what it was asked for.
    pub(super) fn fault(self) -> Status {
        let mut status = Status::fault(&self.domain);
        status.alerts = self.alerts;
        status
    }

    pub(super) fn policy(auth: &Authority, domain: &str, work: Obligation) -> Result<Step, Status> {
        let mut state = Self::start(auth, domain, ReadKind::Read, ErrorPolicy::FailClosed);
        state
            .tasks
            .push(Task::new(work, Status::denied(domain, "", "")));
        state.effects.push(Effect::NoChange);
        state.advance()
    }

    pub(super) fn prepare(
        server: &Server,
        auth: &Authority,
        method: &Method,
        plan: Plan,
        deferred: Option<Deferred>,
    ) -> Result<Step, Status> {
        let mut state = Self::start(
            auth,
            server.domain(),
            super::read_kind(method, &plan.operation),
            server.errors,
        );
        state.invalid = super::is_malformed(&plan);
        state.allow_missing = allows_missing(method, &plan);
        let unnamed = !super::is_batch(method, &plan) && plan.operation.is_empty();
        if unnamed {
            return Err(Status::denied(&state.domain, &method.primary_key(), ""));
        }
        // Outer requirements always precede per-item decisions.
        if let Some(status) =
            super::first_static_denial(server, method, &plan.operation, auth, &state.domain, false)
        {
            return Err(status);
        }
        let (target, checks) = (&plan.target, &plan.operation);
        state.schedule_checks(server, auth, method, target, plan.hidden, checks, None)?;
        state.batch = deferred;
        state.aim(server, auth, method, &plan)?;
        state.plan = Some(plan);
        state.launch(server, auth)
    }

    /// What the call may do once every requirement holds.
    fn aim(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        plan: &Plan,
    ) -> Result<(), Status> {
        let absent = self.verdict.is_absent();
        if absent {
            self.missing =
                self.missing || !self.spares() || misses_another(method, &plan.operation);
        }
        let batch = super::is_batch(method, plan);
        if hides(&plan.operation) {
            self.op_hides_missing = true;
            self.hides_missing = true;
        }
        if batch {
            if self.batch.is_some() {
                let denial = super::batch_denial(&self.domain, plan, &method.primary_key());
                self.tasks.push(Task::new(Obligation::BatchAliases, denial));
                return Ok(());
            }
            self.schedule_batch(server, auth, method, plan);
            return Ok(());
        }
        if !self.missing && (absent || self.invalid || plan.hidden || hides(&plan.operation)) {
            self.request_named_by_operation(&server.store.catalog, method, plan);
        }
        if absent {
            self.effects.push(Effect::NoChange);
            return Ok(());
        }
        self.singular(server, method, plan)
    }

    /// Reads need a storage version, and the grants to judge them by.
    fn launch(mut self, server: &Server, auth: &Authority) -> Result<Step, Status> {
        if self.tasks.is_empty() {
            return self.advance();
        }
        if self.revision.is_empty() {
            return Err(match self.verdict.refusal() {
                Some(denial) => denial.clone(),
                None => Status::failed_precondition(&self.domain),
            });
        }
        self.rules = auth.rules.clone();
        self.predicates = server.handlers.predicates.clone();
        self.advance()
    }

    fn schedule_checks(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        target: &Option<Address>,
        hidden: bool,
        checks: &[Check],
        item: Option<usize>,
    ) -> Result<(), Status> {
        let place = if hidden {
            None
        } else {
            addressed_row(target, method, checks)
        };
        if names_nothing(target, checks) {
            self.mark_absent(item);
        }
        let mut order = 0;
        while order < checks.len() {
            self.consider(server, auth, method, checks, &place, item, order)?;
            order += 1;
        }
        Ok(())
    }

    fn consider(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        checks: &[Check],
        place: &Option<Name>,
        item: Option<usize>,
        order: usize,
    ) -> Result<(), Status> {
        let check = &checks[order];
        let addressed = addressed_field(method, check);
        self.explain_absence(server, auth, check, addressed, place, item, order);
        let preview =
            super::method_check_preview(method, check, &check.address, &auth.rules, self.errors);
        if check.hidden.is_some() {
            if !self.pursue(server, auth, method, checks, preview, item, order) {
                self.lose(item, addressed);
            }
            return Ok(());
        }
        match preview {
            Preview::Pending => {
                self.schedule_check(server, auth, method, checks, place, item, order)
            }
            // What is refused before any lookup was reported before this.
            Preview::Allowed | Preview::Refuse => Ok(()),
        }
    }

    /// Whether a requirement on a hidden target can still hold. If it cannot,
    /// the name counts as unknown (§4.3).
    fn pursue(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        checks: &[Check],
        preview: Preview,
        item: Option<usize>,
        order: usize,
    ) -> bool {
        let check = &checks[order];
        if super::is_withheld(method, check, &check.address, server.boundaries()) {
            return false;
        }
        match preview {
            Preview::Allowed => true,
            Preview::Refuse => false,
            Preview::Pending => {
                match self.schedule_check(server, auth, method, checks, &None, item, order) {
                    Ok(()) => true,
                    Err(_) => false,
                }
            }
        }
    }

    /// What the request would say if the supplied name led nowhere. A name
    /// that did lead somewhere gives the same causes, and only then its own.
    fn explain_absence(
        &mut self,
        server: &Server,
        auth: &Authority,
        check: &Check,
        addressed: bool,
        place: &Option<Name>,
        item: Option<usize>,
        order: usize,
    ) {
        let group = if addressed { UNDISCLOSED } else { INDEPENDENT };
        let status = super::check_denial(&self.domain, check);
        match check.absent() {
            Address::Missing(ranges) => {
                let disclose = server.may_disclose_zero(auth, check, ranges);
                self.explain_if(!disclose || !addressed, item, group, order, &status);
                if disclose {
                    return;
                }
                if check.hidden.is_none() {
                    self.refuse(item);
                } else {
                    self.conceal(item);
                }
            }
            // The name hides which parent its target has. The parent it was
            // written under decides what a refusal says.
            Address::Concrete(parent) if check.hidden.is_some() => {
                let key = &check.permission.key;
                if let Preview::Pending = policy::preview(&auth.rules, key, parent, self.errors) {
                    let role = Role::Witness;
                    self.schedule_row(
                        server, auth, check, parent, addressed, place, item, order, role,
                    );
                }
            }
            _ => {}
        }
    }

    fn read_row(&mut self, auth: &Authority, name: &Name, need: Need) {
        let index = self.row_index(name, &need.denial);
        let task = &mut self.tasks[index];
        if let Obligation::Read(demand) = &mut task.work {
            demand.include(auth, &need.key);
        }
        task.needs.push(need);
    }

    fn schedule_check(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        checks: &[Check],
        place: &Option<Name>,
        item: Option<usize>,
        order: usize,
    ) -> Result<(), Status> {
        let check = &checks[order];
        let addressed = addressed_field(method, check);
        let status = super::check_denial(&self.domain, check);
        let key = &check.permission.key;
        match &check.address {
            Address::Concrete(name) => {
                if is_unsupported(server, auth, check, name) {
                    return Err(status);
                }
                let role = named_role(check);
                self.schedule_row(
                    server, auth, check, name, addressed, place, item, order, role,
                );
                Ok(())
            }
            Address::Wildcard(pattern) if check.target.is_resource() => {
                let mut ranges = Vec::new();
                ranges.push(pattern.clone());
                let need = Need {
                    key: key.clone(),
                    denial: status,
                    item,
                    group: matched_group(addressed),
                    order,
                    disclose: server.may_disclose_zero(auth, check, &ranges),
                    addressed,
                    role: named_role(check),
                };
                let primary = primary_denial(&self.domain, method, checks);
                let release = wildcard_release(method, item, is_acted_on(method, check, checks));
                self.resolve_range(pattern, need, primary, release);
                Ok(())
            }
            Address::Wildcard(pattern) if super::search_filter_check(method, check) => {
                let work = Obligation::FilterParents {
                    key: key.clone(),
                    candidates: pattern.clone(),
                };
                self.tasks.push(Task::new(work, status));
                Ok(())
            }
            _ => Err(status),
        }
    }

    fn schedule_row(
        &mut self,
        server: &Server,
        auth: &Authority,
        check: &Check,
        name: &Name,
        addressed: bool,
        place: &Option<Name>,
        item: Option<usize>,
        order: usize,
        role: Role,
    ) {
        let status = super::check_denial(&self.domain, check);
        let disclose = server.may_report_missing(&auth.rules, name);
        let group = denied_group(check, addressed, role);
        let shared = group == INDEPENDENT && is_place(place, name);
        let open = role != Role::Hidden;
        let kept = open && group == MATCHED && !disclose;
        self.explain_if(kept, item, UNDISCLOSED, order, &status);
        let doubled = open && shared;
        self.explain_if(doubled, item, INDEPENDENT, order, &status);
        let need = Need {
            key: check.permission.key.clone(),
            denial: status,
            item,
            group,
            order,
            disclose,
            addressed: group == MATCHED || shared,
            role,
        };
        self.read_row(auth, name, need);
    }

    /// One row must stand for the wildcard. Which one is not known yet.
    fn resolve_range(
        &mut self,
        candidates: &Pattern,
        need: Need,
        primary: Status,
        release: Release,
    ) {
        let kept = need.addressed && !need.disclose && need.role == Role::Known;
        self.explain_if(kept, need.item, UNDISCLOSED, need.order, &need.denial);
        let work = Obligation::Resolve {
            key: need.key.clone(),
            candidates: candidates.clone(),
        };
        let mut task = Task::new(work, primary);
        task.release = release;
        task.needs.push(need);
        self.tasks.push(task);
    }

    fn row_index(&mut self, name: &Name, denial: &Status) -> usize {
        let i = first_reading(&self.tasks, self.open, name);
        if i < self.tasks.len() {
            return i;
        }
        let status = match &self.batch_denial {
            Some(batch) if !self.partial => batch.clone(),
            _ => denial.clone(),
        };
        self.tasks
            .push(Task::new(Obligation::Read(Demand::new(name)), status));
        i
    }

    fn singular(&mut self, server: &Server, method: &Method, plan: &Plan) -> Result<(), Status> {
        let first = &plan.operation[0];
        let action = &plan.operation[super::action_check(&plan.operation)];
        let primary = primary_denial(&self.domain, method, &plan.operation);
        let target = match &plan.target {
            Some(address) => address,
            None => &action.address,
        };
        let catalog = &server.store.catalog;
        if let Some(filter) = &method.item_filter {
            // An item is a resource of the filter's type. Other methods can
            // check the key on parents, which are not items.
            let Some(patterns) = resource_patterns(catalog, &filter.resource_type) else {
                return Err(Status::fault(&self.domain));
            };
            self.parents = concrete_parents(first);
            self.tasks.push(Task::new(
                Obligation::FilterItems {
                    key: filter.key.clone(),
                    patterns: patterns.to_vec(),
                },
                primary,
            ));
            if method.server_streaming {
                self.effects.push(Effect::OpenStream);
            } else {
                self.effects.push(Effect::NoChange);
            }
            return Ok(());
        }
        if method.server_streaming {
            self.effects.push(Effect::OpenStream);
        } else if let Address::Wildcard(range) = target {
            if self.kind == ReadKind::List || !action.target.is_resource() {
                self.effects.push(Effect::ListRange(range.clone()));
            } else {
                // Only this field's unique authorized resolution can fill it.
                self.effects.push(Effect::NoChange);
            }
            return Ok(());
        } else if let Address::Concrete(name) = target {
            if self.kind == ReadKind::List {
                self.effects.push(Effect::List(name.clone()));
                return Ok(());
            }
            self.effects.push(effect(self.kind, name));
            self.request_membership(method, name, action, &primary);
        } else {
            self.invalid = true;
            return Ok(());
        }
        self.destination(
            catalog,
            method,
            target,
            &plan.operation,
            &plan.chosen_id,
            None,
        )
    }

    /// What the call acts on has to exist, unless the call can create it.
    fn request_membership(
        &mut self,
        method: &Method,
        name: &Name,
        action: &Check,
        primary: &Status,
    ) {
        if name.is_root() || creates_named(method, action) {
            return;
        }
        if self.upsert(None) {
            self.row_index(name, primary);
        } else {
            self.request_presence(name, primary, None, true);
        }
    }

    fn request_presence(
        &mut self,
        name: &Name,
        denial: &Status,
        item: Option<usize>,
        addressed: bool,
    ) {
        let index = self.row_index(name, denial);
        let need = Need::presence(denial, item, addressed);
        self.tasks[index].needs.push(need);
    }

    fn request_named_by_operation(&mut self, catalog: &Catalog, method: &Method, plan: &Plan) {
        let denial = primary_denial(&self.domain, method, &plan.operation);
        let (checks, upserts) = (&plan.operation, self.upsert(None));
        self.request_named(
            catalog,
            method,
            &plan.target,
            checks,
            upserts,
            &denial,
            None,
        );
    }

    fn request_named_by_item(
        &mut self,
        catalog: &Catalog,
        method: &Method,
        plan: &Plan,
        index: usize,
        denial: &Status,
    ) {
        let item = &plan.items[index];
        let (checks, upserts) = (&item.checks, item_upserts(plan, index));
        self.request_named(
            catalog,
            method,
            &item.address,
            checks,
            upserts,
            denial,
            Some(index),
        );
    }

    /// Ask for every row that has to be there for a request or one of its items.
    /// Its permissions can be on other names than the one that it acts on. What
    /// it creates need not exist.
    fn request_named(
        &mut self,
        catalog: &Catalog,
        method: &Method,
        address: &Option<Address>,
        checks: &[Check],
        upserts: bool,
        denial: &Status,
        item: Option<usize>,
    ) {
        if !upserts
            && let Some(Address::Concrete(name)) = address
            && is_represented(catalog, name)
        {
            self.request_presence(name, denial, item, true);
        }
        for check in checks {
            let addressed = addressed_field(method, check) && check.target.is_resource();
            if let Address::Concrete(name) = &check.address
                && !creates_target(check)
                && !(upserts && addressed)
                && is_represented(catalog, name)
            {
                let denial = super::check_denial(&self.domain, check);
                self.request_presence(name, &denial, item, addressed);
            }
        }
    }

    fn destination(
        &mut self,
        catalog: &Catalog,
        method: &Method,
        target: &Address,
        checks: &[Check],
        id: &str,
        item: Option<usize>,
    ) -> Result<(), Status> {
        if let Some(address) = &method.address {
            if matches!(address.operation, Standard::Create | Standard::BatchCreate) {
                // The shape, not the class of a custom provisioning key,
                // establishes that this call can collide with a stored name.
                let Address::Concrete(parent) = target else {
                    return Err(Status::denied(&self.domain, &method.primary_key(), ""));
                };
                let denial = creation_denial(&self.domain, method, checks);
                self.check_destination(
                    catalog,
                    &address.resource_type,
                    parent,
                    id,
                    item,
                    denial,
                    Release::CheckOnly,
                )?;
            }
            return Ok(());
        }
        let Some(index) = creation_check(catalog, checks) else {
            return Ok(());
        };
        let creation = &checks[index];
        let Address::Concrete(name) = &creation.address else {
            return Ok(());
        };
        let action = &checks[super::action_check(checks)];
        if creation.target.is_resource() {
            return self.named_destination(catalog, action, creation, name, item);
        }
        let ty = &creation.permission.resource_type;
        let release = creation_release(action, creation);
        let denial = super::check_denial(&self.domain, creation);
        self.check_destination(catalog, ty, name, id, item, denial, release)
    }

    /// The name itself is to be created, not something under it.
    fn named_destination(
        &mut self,
        catalog: &Catalog,
        action: &Check,
        creation: &Check,
        name: &Name,
        item: Option<usize>,
    ) -> Result<(), Status> {
        if remakes(action, creation) {
            // Both are about one name, which the call may find taken.
            let index = effect_index(item);
            self.effects[index] = replacing_effect(&self.effects[index], name);
            return Ok(());
        }
        let segments = name.segments();
        if segments.is_empty() {
            return Ok(());
        }
        let id = &segments[segments.len() - 1];
        let ty = &creation.permission.resource_type;
        let release = creation_release(action, creation);
        let denial = super::check_denial(&self.domain, creation);
        self.check_destination(catalog, ty, &name.parent(), id, item, denial, release)
    }

    fn check_destination(
        &mut self,
        catalog: &Catalog,
        ty: &str,
        parent: &Name,
        id: &str,
        item: Option<usize>,
        denial: Status,
        release: Release,
    ) -> Result<(), Status> {
        let Some(patterns) = resource_patterns(catalog, ty) else {
            return Err(denial);
        };
        let status = match &self.batch_denial {
            Some(batch) if !self.partial => batch.clone(),
            _ => denial,
        };
        let work = Obligation::Destination {
            parent: parent.clone(),
            patterns: patterns.to_vec(),
            id: String::from(id),
            item,
        };
        let mut task = Task::new(work, status);
        task.release = release;
        task.reads = served_reads(catalog, ty);
        self.tasks.push(task);
        Ok(())
    }

    /// Whether this pin judges as the one that began the call did. A server
    /// that is built anew numbers its policies from the start, so that number
    /// tells nothing.
    fn began_on(&self, server: &Server, auth: &Authority) -> bool {
        let Some(batch) = &self.batch else {
            return false;
        };
        self.revision == auth.revision
            && self.subject == auth.subject
            && self.errors == server.errors
            && same_texts(&self.predicates, &server.handlers.predicates)
            && policy::same_rules(&self.rules, &auth.rules)
            && batch.began_on(server, auth)
    }

    /// Bind the items of a call once its operation is authorized and their
    /// names are looked up.
    pub(super) fn resolve_batch(
        mut self,
        server: &Server,
        auth: &Authority,
        revision: &str,
        aliases: &[Alias],
    ) -> Result<Step, Status> {
        if !matches!(self.obligation(), Obligation::BatchAliases)
            || self.revision.as_str() != revision
            || !self.began_on(server, auth)
        {
            return Err(self.fault());
        }
        let catalog = server.store.catalog();
        let Some(plan) = self.bind_batch(catalog, aliases) else {
            return Err(self.fault());
        };
        let Some(method) = self.batch_method(catalog) else {
            return Err(self.fault());
        };
        self.cursor += 1;
        self.open = self.tasks.len();
        self.invalid = super::is_malformed(&plan);
        self.schedule_batch(server, auth, method, &plan);
        self.plan = Some(plan);
        self.advance()
    }

    fn batch_method<'a>(&self, catalog: &'a Catalog) -> Option<&'a Method> {
        match &self.batch {
            Some(batch) => catalog.method(&batch.call.rpc),
            None => None,
        }
    }

    /// The request with every name looked up, or nothing if the host's lookup
    /// is at fault. The operation is decided, so nothing new may be said of a
    /// name that it was decided by.
    fn bind_batch(&self, catalog: &Catalog, aliases: &[Alias]) -> Option<Plan> {
        let Some(method) = self.batch_method(catalog) else {
            return None;
        };
        let (Some(batch), Some(first)) = (&self.batch, &self.plan) else {
            return None;
        };
        let mut known = batch.aliases.to_vec();
        for alias in aliases {
            known.push(alias.clone());
        }
        let known = Aliases::Verified(&known);
        if !known.valid_for_catalog(catalog) {
            return None;
        }
        let Ok(plan) = bind_with_aliases(catalog, method, batch.call.as_call(), known) else {
            return None;
        };
        if !plan.same_operation(first) {
            return None;
        }
        Some(plan)
    }

    fn schedule_batch(&mut self, server: &Server, auth: &Authority, method: &Method, plan: &Plan) {
        let key = method.primary_key();
        let denial = super::batch_denial(&self.domain, plan, &key);
        self.batch_denial = Some(denial.clone());
        let outer = self.tasks.len();
        self.outer = outer;
        self.partial = super::is_partial(method, plan);
        if let Some(batch) = &method.batch {
            self.all_failed = batch.all_failed.clone();
        }
        let region = super::batch_region(method, plan);
        if plan.items.is_empty() {
            if let Some(blank) = &plan.blank
                && super::may_report_unbindable(&region, blank, &auth.rules, server.boundaries())
            {
                self.invalid = true;
                self.unbound = true;
                self.request_named_by_operation(server.store.catalog(), method, plan);
                if !self.partial {
                    self.request_parent(server, plan, &denial);
                }
                return;
            }
            self.refuse_after = Some(outer);
            return;
        }
        let op_fallback = self.operation_fallback();
        let mut index = 0;
        while index < plan.items.len() {
            let item = &plan.items[index];
            let unbound = super::item_unbound(item);
            if item_hides_missing(method, item) {
                self.hides_missing = true;
            }
            let status =
                super::item_status(server, method, &region, item, auth, &self.domain, &key);
            if !self.partial && is_denial(&status) {
                self.refuse_after = Some(outer);
                return;
            }
            if unbound {
                self.unbound = true;
            }
            let status = item_fallback(&op_fallback, status, item, unbound);
            self.statuses.push(status);
            self.verdicts.push(Verdict::open(item.allow_missing));
            self.effects.push(item_effect(method, item));
            index += 1;
        }
        if !self.schedule_items(server, auth, method, plan) {
            self.refuse_after = Some(outer);
            return;
        }
        if self.partial {
            self.mask_unbound_items(method, plan);
        }
        self.request_resources(server, auth, method, plan, &region, &denial);
        if method.address.is_none() || method.is_standard(Standard::BatchCreate) {
            self.batch_destinations(&server.store.catalog, method, plan);
        }
        if self.partial {
            self.tasks.push(Task::new(Obligation::PartialBatch, denial));
        }
    }

    /// Whether something that the whole call needs is known to be missing.
    fn lacks_resource(&self) -> bool {
        self.missing || (!self.partial && lacks_item(&self.statuses))
    }

    /// Whether a batch that is allowed has to be refused as invalid.
    fn is_wrong(&self) -> bool {
        if self.invalid {
            return true;
        }
        for status in self.statuses.iter() {
            if is_invalid(status) {
                return true;
            }
        }
        false
    }

    /// Ask for what has to exist, as far as the answer depends on it. That a
    /// resource is missing comes before whatever else is wrong with an atomic
    /// batch, with the operation of a partial one, or with an item of that, which
    /// has an answer of its own.
    /// If nothing else is, the handler finds out, unless the answer must not
    /// show that a name led to what the caller may not see (§4.3).
    fn request_resources(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        plan: &Plan,
        region: &Option<Pattern>,
        denial: &Status,
    ) {
        if self.lacks_resource() {
            return;
        }
        let catalog = server.store.catalog();
        let whole = !self.partial && (self.is_wrong() || veils_any(plan));
        let concealed_op = self.operation_fallback().is_some();
        if self.partial || whole {
            self.request_named_by_operation(catalog, method, plan);
        }
        let mut index = 0;
        while index < plan.items.len() {
            if whole
                || concealed_op
                || is_veiled(&plan.items[index])
                || is_invalid(&self.statuses[index])
            {
                self.request_named_by_item(catalog, method, plan, index, denial);
            }
            index += 1;
        }
        if whole && holds_throughout(server, auth, plan, region) {
            self.request_parent(server, plan, denial);
        }
    }

    /// Only for a caller who holds every key of the batch throughout the
    /// parent. To anyone else, it may not be said whether that exists.
    fn request_parent(&mut self, server: &Server, plan: &Plan, denial: &Status) {
        if let Some(parent) = &plan.parent
            && parent.hidden.is_none()
            && let Address::Concrete(name) = &parent.address
            && is_represented(server.store.catalog(), name)
        {
            self.request_presence(name, denial, None, true);
        }
    }

    // Only after screening every item can the handler be asked to do I/O.
    fn schedule_items(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        plan: &Plan,
    ) -> bool {
        let mut index = 0;
        while index < plan.items.len() {
            if needs_screening(&self.statuses[index])
                && let Err(error) = self.schedule_checks(
                    server,
                    auth,
                    method,
                    &plan.items[index].address,
                    plan.items[index].hidden,
                    &plan.items[index].checks,
                    Some(index),
                )
            {
                if !self.partial {
                    return false;
                }
                let status = match self.operation_fallback() {
                    Some(fallback) => fallback,
                    None => error,
                };
                self.statuses[index] = Some(status);
            }
            index += 1;
        }
        true
    }

    /// An unbindable item of a partial batch can never pass, so a hidden name
    /// on that same item ends it as an unknown name would.
    fn mask_unbound_items(&mut self, method: &Method, plan: &Plan) {
        let fallback = self.operation_fallback();
        let mut index = 0;
        while index < plan.items.len() {
            self.mask_unbound_item(method, &plan.items[index], index, &fallback);
            index += 1;
        }
    }

    fn mask_unbound_item(
        &mut self,
        method: &Method,
        item: &crate::request::Item,
        index: usize,
        fallback: &Option<Status>,
    ) {
        if !is_invalid(&self.statuses[index]) || !super::item_unbound(item) {
            return;
        }
        if self.verdicts[index].is_concealed() {
            if let Some(denial) = self.verdicts[index].cause() {
                let status = choose_fallback(fallback, denial.clone());
                self.statuses[index] = Some(status);
            }
            return;
        }
        if item_hides_missing(method, item) {
            let status = choose_fallback(fallback, Status::not_found(&self.domain));
            self.statuses[index] = Some(status);
        }
    }

    fn batch_destinations(&mut self, catalog: &Catalog, method: &Method, plan: &Plan) {
        let mut i = 0;
        while i < plan.items.len() {
            if self.statuses[i].is_none() {
                self.batch_destination(catalog, method, &plan.items[i], i);
            }
            i += 1;
        }
    }

    fn batch_destination(
        &mut self,
        catalog: &Catalog,
        method: &Method,
        item: &crate::request::Item,
        i: usize,
    ) {
        let address = match &item.address {
            Some(address) => address,
            None if method.address.is_some() => {
                self.statuses[i] = Some(Status::invalid_argument(&self.domain));
                return;
            }
            None if item.checks.is_empty() => return,
            None => &item.checks[super::action_check(&item.checks)].address,
        };
        if let Err(error) = self.destination(
            catalog,
            method,
            address,
            &item.checks,
            &item.chosen_id,
            Some(i),
        ) {
            self.statuses[i] = Some(error);
        }
    }

    fn advance(mut self) -> Result<Step, Status> {
        // A failed partial item cannot authorize any further I/O on its behalf.
        self.cursor = self.next_task();
        if let Err(mut status) = self.preflight() {
            status.alerts = self.alerts;
            return Err(status);
        }
        if self.cursor < self.tasks.len() {
            return Ok(Step::Pending(self));
        }
        let mut effects = Vec::new();
        let mut failed = Vec::new();
        // A delete whose resource may be gone, and is, leaves its items too.
        let is_idle = self.verdict.is_absent()
            || match &self.plan {
                Some(plan) => plan.validate_only,
                None => false,
            };
        let mut index = 0;
        while index < self.effects.len() {
            if !self.statuses.is_empty()
                && let Some(status) = &self.statuses[index]
            {
                failed.push((index, status.clone()));
            } else if is_idle {
                effects.push(Effect::NoChange);
            } else {
                effects.push(self.effects[index].clone());
            }
            index += 1;
        }
        Ok(Step::Ready(Ready {
            effects,
            failed,
            alerts: self.alerts,
            plan: self.plan,
            selected: self.selected,
        }))
    }

    fn next_task(&self) -> usize {
        let mut i = self.cursor;
        while i < self.tasks.len() {
            if !self.skip(&self.tasks[i]) {
                return i;
            }
            i += 1;
        }
        i
    }

    fn skip(&self, task: &Task) -> bool {
        if self.verdict.is_refused() {
            return !improves(&self.verdict, task);
        }
        if let Some(i) = created_item(task) {
            return self.statuses[i].is_some();
        }
        self.settles(task)
    }

    /// Whether every requirement that waits for this work is settled.
    fn settles(&self, task: &Task) -> bool {
        if task.needs.is_empty() {
            return false;
        }
        for need in task.needs.iter() {
            if !self.is_settled(task, need) {
                return false;
            }
        }
        true
    }

    /// Whether an item is denied already, for a cause that comes before this.
    fn is_settled(&self, task: &Task, need: &Need) -> bool {
        let Some(i) = need.item else {
            return false;
        };
        is_denial(&self.statuses[i]) && !explains_better(&self.verdicts[i], task, need)
    }

    fn awaiting_policy(&self) -> bool {
        if self.cursor >= self.tasks.len() {
            return false;
        }
        !matches!(
            self.tasks[self.cursor].work,
            Obligation::PartialBatch | Obligation::Destination { .. }
        )
    }

    // No validation result may escape while a policy check is outstanding.
    fn preflight(&self) -> Result<(), Status> {
        if let Some(denial) = self.final_refusal() {
            return Err(denial.clone());
        }
        if let Some(denial) = self.deferred_refusal() {
            return Err(denial.clone());
        }
        if self.awaiting_policy() {
            return Ok(());
        }
        if self.conceals_absence()
            && let Some(denial) = self.batch_refusal()
        {
            return Err(denial.clone());
        }
        self.validate()
    }

    /// The operation's own refusal, once nothing is left that could precede it.
    fn final_refusal(&self) -> Option<&Status> {
        if self.cursor < self.tasks.len() {
            return None;
        }
        self.verdict.refusal()
    }

    /// An atomic batch refuses for its items after its outer requirements.
    fn deferred_refusal(&self) -> Option<&Status> {
        let Some(outer) = self.refuse_after else {
            return None;
        };
        if self.cursor < outer {
            return None;
        }
        self.batch_refusal()
    }

    /// If an outer requirement is on a name whose target the caller may not
    /// see, the batch refuses as if that name led nowhere.
    fn batch_refusal(&self) -> Option<&Status> {
        if self.verdict.is_concealed()
            && let Some(denial) = self.verdict.cause()
        {
            return Some(denial);
        }
        self.batch_denial.as_ref()
    }

    /// Whether one request of an atomic batch lacks its row or is unbindable
    /// while another uses a concealed name. The batch has one answer for them
    /// all.
    fn conceals_absence(&self) -> bool {
        if self.partial || !(self.lacks_resource() || self.unbound) {
            return false;
        }
        for verdict in self.verdicts.iter() {
            if verdict.is_concealed() {
                return true;
            }
        }
        self.verdict.is_concealed()
    }

    /// A missing resource is reported before anything that is wrong with the
    /// request. An atomic batch has one answer, so the order of its items must
    /// not decide which of the two it is.
    fn validate(&self) -> Result<(), Status> {
        if self.lacks_resource() || (!self.partial && self.unbound && self.hides_missing) {
            return Err(Status::not_found(&self.domain));
        }
        if self.partial {
            return self.validate_items();
        }
        if self.invalid {
            return Err(Status::invalid_argument(&self.domain));
        }
        first_failure(&self.statuses)
    }

    fn validate_items(&self) -> Result<(), Status> {
        if every_item_failed(&self.statuses) {
            if self.cursor < self.tasks.len() {
                if let Some(fallback) = self.operation_fallback() {
                    return Err(fallback);
                }
            }
            return Err(Status::all_failed(
                &self.domain,
                &self.all_failed,
                &self.statuses,
            ));
        }
        if self.invalid {
            return Err(Status::invalid_argument(&self.domain));
        }
        Ok(())
    }
}

/// Whether the call's effect is on the target of this check. A custom method
/// can address one resource and create or change another.
fn is_acted_on(method: &Method, check: &Check, checks: &[Check]) -> bool {
    let target = match &method.address {
        Some(address) => &address.binding.target,
        None => &checks[super::action_check(checks)].target,
    };
    check.target.same_field(target)
}

/// Whether a check is on the field that the method addresses (§4.3).
fn addressed_field(method: &Method, check: &Check) -> bool {
    match method.addressed() {
        Some((target, _)) => check.target.same_field(target),
        None => false,
    }
}

/// Where a failure at the target itself belongs. A derived parent is not the
/// addressed row, so its failure says nothing about that row.
fn denied_group(check: &Check, addressed: bool, role: Role) -> u8 {
    if !addressed {
        return INDEPENDENT;
    }
    if role != Role::Hidden && matches!(check.target, Target::ParentOf(_)) {
        return UNDISCLOSED;
    }
    MATCHED
}

/// How the caller named the target of a check.
fn named_role(check: &Check) -> Role {
    if check.hidden.is_some() {
        Role::Hidden
    } else {
        Role::Known
    }
}

/// Whether a check is on a name that led to what the caller may not see.
fn hides(checks: &[Check]) -> bool {
    for check in checks {
        if check.hidden.is_some() {
            return true;
        }
    }
    false
}

/// Whether an item names what the caller may not see, or what does not exist
/// and need not. Its answer may not show which.
fn is_veiled(item: &crate::request::Item) -> bool {
    item.hidden
        || hides(&item.checks)
        || (item.allow_missing && names_nothing(&item.address, &item.checks))
}

fn veils_any(plan: &Plan) -> bool {
    for item in plan.items.iter() {
        if is_veiled(item) {
            return true;
        }
    }
    plan.hidden || hides(&plan.operation)
}

fn choose_fallback(fallback: &Option<Status>, status: Status) -> Status {
    match fallback {
        Some(op) => op.clone(),
        None => status,
    }
}

fn item_fallback(
    op_fallback: &Option<Status>,
    status: Option<Status>,
    item: &crate::request::Item,
    unbound: bool,
) -> Option<Status> {
    let Some(fallback) = op_fallback else {
        return status;
    };
    let missing = matches!(&status, Some(s) if s.code() == Code::NotFound);
    if is_denial(&status) || missing || unbound || names_nothing(&item.address, &item.checks) {
        return Some(fallback.clone());
    }
    status
}

fn item_hides_missing(method: &Method, item: &crate::request::Item) -> bool {
    for check in item.checks.iter() {
        if check.hidden.is_some() && !(item.allow_missing && addressed_field(method, check)) {
            return true;
        }
    }
    false
}

/// Whether the caller holds every key that the items need throughout the region
/// of the batch.
fn holds_throughout(
    server: &Server,
    auth: &Authority,
    plan: &Plan,
    region: &Option<Pattern>,
) -> bool {
    for item in plan.items.iter() {
        if !super::may_report_unbindable(region, item, &auth.rules, server.boundaries()) {
            return false;
        }
    }
    true
}

/// A parent need not be a resource of this API (§3.4), and then nobody could say
/// whether it exists.
fn is_represented(catalog: &Catalog, name: &Name) -> bool {
    for resource in catalog.resources() {
        if in_domain(resource.patterns(), name) {
            return true;
        }
    }
    false
}

fn is_place(place: &Option<Name>, name: &Name) -> bool {
    match place {
        Some(row) => *row == *name,
        None => false,
    }
}

/// The group of a denial that one matched row would give.
fn matched_group(addressed: bool) -> u8 {
    if addressed { MATCHED } else { INDEPENDENT }
}

/// A hidden target is refused outright if no handler can evaluate its grants.
fn is_unsupported(server: &Server, auth: &Authority, check: &Check, name: &Name) -> bool {
    check.hidden.is_some()
        && !super::supported(
            &auth.rules,
            &check.permission.key,
            name,
            &server.handlers.predicates,
        )
}

/// Whether a requirement is on an unknown name in another field than the one
/// the method addresses. Then the call fails even where its own resource may
/// be missing.
pub(super) fn misses_another(method: &Method, checks: &[Check]) -> bool {
    for check in checks {
        if check.missing && !addressed_field(method, check) {
            return true;
        }
    }
    false
}

/// The row the request is about, if the call names one openly.
fn addressed_row(target: &Option<Address>, method: &Method, checks: &[Check]) -> Option<Name> {
    match target {
        Some(Address::Concrete(name)) => return Some(name.clone()),
        Some(_) => return None,
        None => {}
    }
    for check in checks {
        if addressed_field(method, check) && !matches!(check.target, Target::ParentOf(_)) {
            return match &check.address {
                Address::Concrete(name) if check.hidden.is_none() => Some(name.clone()),
                _ => None,
            };
        }
    }
    None
}

/// The method's primary permission and the name supplied for it.
fn primary_denial(domain: &String, method: &Method, checks: &[Check]) -> Status {
    let key = method.primary_key();
    for check in checks {
        if check.permission.key == key {
            return super::check_denial(domain, check);
        }
    }
    if checks.is_empty() {
        return Status::denied(domain, &key, "");
    }
    super::check_denial(domain, &checks[0])
}

fn serves_operation(task: &Task) -> bool {
    for need in task.needs.iter() {
        if need.item.is_none() {
            return true;
        }
    }
    false
}

/// Whether a denial found here could be the one to report.
fn improves(verdict: &Verdict, task: &Task) -> bool {
    for need in task.needs.iter() {
        if need.item.is_none() && explains_better(verdict, task, need) {
            return true;
        }
    }
    false
}

/// A search through the addressed field finds more than its own failure: a
/// requirement on another field may name the same row.
fn explains_better(verdict: &Verdict, task: &Task, need: &Need) -> bool {
    if need.addressed && matches!(task.work, Obligation::Resolve { .. }) {
        return verdict.yields_to(INDEPENDENT, 0);
    }
    verdict.yields_to(need.group, need.order)
}

/// Whether a name that the call or an item supplies leads nowhere.
pub(super) fn names_nothing(target: &Option<Address>, checks: &[Check]) -> bool {
    matches!(target, Some(Address::Missing(_))) || super::has_missing(checks)
}

/// Whether a missing target is no failure. A flag of a custom method says
/// nothing on its own. Its requirements do.
fn allows_missing(method: &Method, plan: &Plan) -> bool {
    if method.address.is_none() {
        return super::declares_upsert(&plan.operation);
    }
    plan.allow_missing
        && (method.is_standard(Standard::Update) || method.is_standard(Standard::Delete))
}

/// Where a row is read from this task on, or the number of tasks if none
/// reads it.
fn first_reading(tasks: &[Task], from: usize, name: &Name) -> usize {
    let mut i = from;
    while i < tasks.len() {
        if reads_row(&tasks[i], name) {
            return i;
        }
        i += 1;
    }
    i
}

/// The item whose new name this task looks up.
fn created_item(task: &Task) -> Option<usize> {
    match &task.work {
        Obligation::Destination { item, .. } => *item,
        _ => None,
    }
}

fn is_independent(need: &Need) -> bool {
    !need.addressed && need.group == INDEPENDENT
}

fn reads_row(task: &Task, name: &Name) -> bool {
    match &task.work {
        Obligation::Read(demand) => demand.target == *name,
        _ => false,
    }
}

fn wildcard_release(method: &Method, item: Option<usize>, acted_on: bool) -> Release {
    if item.is_none()
        && method.batch.is_none()
        && method.item_filter.is_none()
        && !method.server_streaming
        && acted_on
    {
        Release::ResolveRead
    } else {
        Release::CheckOnly
    }
}

fn first_failure(statuses: &[Option<Status>]) -> Result<(), Status> {
    let mut i = 0;
    while i < statuses.len() {
        if let Some(error) = &statuses[i] {
            return Err(error.clone());
        }
        i += 1;
    }
    Ok(())
}

fn lacks_item(statuses: &[Option<Status>]) -> bool {
    for status in statuses {
        if matches!(status, Some(s) if s.code() == Code::NotFound) {
            return true;
        }
    }
    false
}

fn every_item_failed(statuses: &[Option<Status>]) -> bool {
    for status in statuses {
        if status.is_none() {
            return false;
        }
    }
    !statuses.is_empty()
}

fn needs_screening(status: &Option<Status>) -> bool {
    match status {
        None => true,
        Some(s) => matches!(s.code(), Code::InvalidArgument | Code::NotFound),
    }
}

fn is_invalid(status: &Option<Status>) -> bool {
    matches!(status, Some(s) if s.code() == Code::InvalidArgument)
}

fn is_denial(status: &Option<Status>) -> bool {
    matches!(status,Some(s) if s.code() == Code::PermissionDenied)
}

/// An item with a name that leads nowhere changes nothing, if it does not fail.
fn item_effect(method: &Method, item: &crate::request::Item) -> Effect {
    if names_nothing(&item.address, &item.checks) {
        return Effect::NoChange;
    }
    match super::item_target(item) {
        Some(name) => effect(super::item_kind(method, &item.checks), &name),
        None => Effect::NoChange,
    }
}

/// Whether the item creates the resource that it updates if it is missing.
fn item_upserts(plan: &Plan, index: usize) -> bool {
    let items = &plan.items;
    if index < items.len() && items[index].address.is_none() {
        return super::declares_upsert(&items[index].checks);
    }
    let writes = plan.writes();
    index < writes.len() && writes[index].upsert()
}

fn concrete_parents(check: &Check) -> Option<Vec<Name>> {
    if check.target.is_root() {
        return None;
    }
    let Address::Concrete(name) = &check.address else {
        return None;
    };
    let mut parents = Vec::new();
    parents.push(name.clone());
    Some(parents)
}

fn effect(kind: ReadKind, name: &Name) -> Effect {
    match kind {
        ReadKind::Read => Effect::Read(name.clone()),
        ReadKind::Write => Effect::Write(name.clone()),
        ReadKind::Delete => Effect::Delete(name.clone()),
        ReadKind::List => Effect::List(name.clone()),
        ReadKind::OpenStream => Effect::OpenStream,
    }
}

fn resource_patterns<'a>(catalog: &'a Catalog, ty: &str) -> Option<&'a [Pattern]> {
    for resource in catalog.resources() {
        if resource.resource_type == ty {
            return Some(resource.patterns());
        }
    }
    None
}

fn creation_denial(domain: &String, method: &Method, checks: &[Check]) -> Status {
    let primary = method.primary_key();
    for check in checks {
        if check.permission.key == primary {
            return super::check_denial(domain, check);
        }
    }
    Status::denied(domain, &primary, "")
}

/// Whether the name a call is about need not hold a resource yet.
fn creates_named(method: &Method, action: &Check) -> bool {
    if method.address.is_some() {
        return method.is_standard(Standard::Create);
    }
    creates_target(action)
}

fn creates_target(check: &Check) -> bool {
    check.permission.class == AccessClass::Create && check.target.is_resource()
}

/// The creation whose destination the host is asked about.
fn creation_check(catalog: &Catalog, checks: &[Check]) -> Option<usize> {
    let mut i = 0;
    while i < checks.len() {
        if has_destination(catalog, &checks[i]) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether a check is for a creation, of its target or of something that can
/// be right under it. The service has a permission for creating the resources
/// of any type, but only a top-level one is under the root, and none of the
/// service's own type. `ParentOf` is the parent of a name the call supplies,
/// which an upsert may find taken.
fn has_destination(catalog: &Catalog, creation: &Check) -> bool {
    if creation.permission.class != AccessClass::Create
        || matches!(creation.target, Target::ParentOf(_))
    {
        return false;
    }
    let Address::Concrete(name) = &creation.address else {
        return false;
    };
    match resource_patterns(catalog, &creation.permission.resource_type) {
        Some(_) if creation.target.is_resource() => true,
        Some(patterns) => holds_child(patterns, name),
        None => false,
    }
}

/// Whether one of these patterns has names right under this one.
fn holds_child(patterns: &[Pattern], name: &Name) -> bool {
    for pattern in patterns {
        if pattern.parent().matches(name) {
            return true;
        }
    }
    false
}

/// Whether the call changes the very name it asks to create.
fn remakes(action: &Check, creation: &Check) -> bool {
    creation_release(action, creation) == Release::Relocate
        && super::same_place(&action.address, &creation.address)
}

/// How a creation relates to the call's action. Updating or deleting a
/// resource of the type created moves it. Any other change is to an
/// independent target, and a call without one only creates.
fn creation_release(action: &Check, creation: &Check) -> Release {
    if matches!(
        action.permission.class,
        AccessClass::Create | AccessClass::Read
    ) {
        return Release::CheckOnly;
    }
    if action.target.is_resource()
        && matches!(
            action.permission.class,
            AccessClass::Update | AccessClass::Delete
        )
        && action.permission.resource_type == creation.permission.resource_type
    {
        return Release::Relocate;
    }
    Release::Beside
}

fn served_reads(catalog: &Catalog, ty: &str) -> Vec<Vec<(String, Target)>> {
    let mut reads = Vec::new();
    for method in catalog.methods() {
        if method.observes(ty, Standard::Get) || method.observes(ty, Standard::List) {
            reads.push(read_checks(method));
        }
    }
    reads
}

/// The served reads that can return this name.
pub(super) fn observable_reads(catalog: &Catalog, target: &Name) -> Vec<Vec<(String, Target)>> {
    let mut reads = Vec::new();
    for resource in catalog.resources() {
        if in_domain(resource.patterns(), target) {
            let ty = resource.resource_type();
            for method in catalog.methods() {
                if (method.observes(ty, Standard::Get) || method.observes(ty, Standard::List))
                    && binds_target(method, target)
                {
                    reads.push(read_checks(method));
                }
            }
        }
    }
    reads
}

/// Whether the requirements of a read have the target, or its parent, in their
/// domains.
fn binds_target(method: &Method, target: &Name) -> bool {
    for requirement in method.requirements.iter() {
        let site = match requirement.binding.target {
            Target::Root => continue,
            Target::Resource(_) => target.clone(),
            Target::Parent(_) | Target::ParentOf(_) => target.parent(),
        };
        if requirement.condition.is_none()
            && !in_domain(&requirement.binding.target_patterns(), &site)
        {
            return false;
        }
    }
    true
}

fn read_checks(method: &Method) -> Vec<(String, Target)> {
    let mut checks = Vec::new();
    for requirement in method.requirements.iter() {
        if requirement.condition.is_none() {
            checks.push((
                requirement.permission.key.clone(),
                requirement.binding.target.clone(),
            ));
        }
    }
    checks
}
