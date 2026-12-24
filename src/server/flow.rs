//! The handler protocol (§4.3). Compile a call once. A task can account
//! for several checks on one physical row, but each check retains its own
//! public denial and batch position. No effects escape before the last task.

use super::{
    Authority, Code, Demand, Effect, Method, Obligation, Observation, Presence, ReadKind, Server,
    Status,
};
use crate::descriptor::{AccessClass, Catalog, Standard, Target};
use crate::domain::in_domain;
use crate::policy::{self, Alert, Decision, ErrorPolicy, Facts, Preview, Rule};
use crate::request::{Address, Check, Plan};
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
        allowed: bool,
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
    /// Late storage or validation failures, not authorization decisions.
    Batch {
        revision: String,
        failures: Vec<(usize, Status)>,
    },
}

struct Need {
    key: String,
    denial: Status,
    item: Option<usize>,
    // Declaration order within the operation or item, not physical read order.
    order: usize,
    disclose_missing: bool,
    addressed: bool,
}

impl Need {
    fn belongs_to(&self, item: Option<usize>) -> bool {
        match (self.item, item) {
            (None, None) => true,
            (Some(left), Some(right)) => left == right,
            _ => false,
        }
    }
}

#[derive(PartialEq, Eq)]
enum Release {
    CheckOnly,
    ResolveRead,
    Relocate,
}

struct Task {
    work: Obligation,
    denial: Status,
    needs: Vec<Need>,
    // For a wildcard miss there may be no single name to check.
    disclose_zero: bool,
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
            disclose_zero: false,
            release: Release::CheckOnly,
            reads: Vec::new(),
        }
    }
}

/// An owned, single-use continuation. It has no effect accessor. Inspect
/// [`Self::obligation`], await the requested evidence, then call
/// [`Self::resume`]. A refusal or storage failure ends the call.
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
    failed_at: Vec<usize>,
    batch_denial: Option<Status>,
    outer: usize,
    // A known atomic refusal waits for the outer requirements, but never
    // schedules a row read for an item.
    refuse_after: Option<usize>,
    // Absence may be disclosed only after every independent check passes.
    missing: bool,
    partial: bool,
    all_failed: String,
    invalid: bool,
    allow_missing: bool,
    kind: ReadKind,
    parents: Option<Vec<Name>>,
    selected: Vec<Name>,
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
            Obligation::PartialBatch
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
            Obligation::PartialBatch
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

    fn destination_demand(&self, reads: &[Vec<(String, Target)>], target: &Name) -> Demand {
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
        let mut status = self.tasks[self.cursor].denial.clone();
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
                    allowed,
                },
            ) if name == *expected && revision == self.revision => {
                if allowed {
                    Ok(())
                } else {
                    Err(task.denial.clone())
                }
            }
            (Obligation::Resolve { key, candidates }, Evidence::Matches { revision, rows })
                if revision == self.revision =>
            {
                if rows.is_empty() {
                    if task.disclose_zero {
                        self.missing = true;
                        return Ok(());
                    }
                    return Err(task.denial.clone());
                }
                if rows.len() != 1 {
                    self.alerts.push(Alert::non_unique(key, Name::root()));
                    return Err(task.denial.clone());
                }
                let row = &rows[0];
                if row.revision != self.revision || !candidates.matches(&row.name) {
                    return Err(Status::fault(&self.domain));
                }
                if !passes(self, key, row) {
                    return Err(task.denial.clone());
                }
                // An operation-level wildcard in a batch authorizes the
                // operation; it does not address item zero (which may not exist).
                if task.release == Release::ResolveRead {
                    if self.effects.len() != 1 || self.batch_denial.is_some() {
                        return Err(Status::fault(&self.domain));
                    }
                    self.effects[0] = Effect::Read(row.name.clone());
                }
                Ok(())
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
            self.observe_requirement(&row, i, absent)?;
            i += 1;
        }
        if absent && count == 0 && !(self.allow_missing && self.kind == ReadKind::Write) {
            if self.kind == ReadKind::Delete && self.allow_missing {
                self.effects[0] = Effect::NoChange;
            } else {
                self.missing = true;
            }
        }
        Ok(())
    }

    /// Two fields can reference one physical row. A hidden match must
    /// fail with the same diagnostic as its absence, even when a check
    /// on the independent field was declared first (§4.3).
    fn opaque_refusal(needs: &[Need], item: Option<usize>) -> Option<Status> {
        for need in needs {
            if need.addressed && !need.disclose_missing && need.belongs_to(item) {
                return Some(need.denial.clone());
            }
        }
        None
    }

    fn observe_requirement(
        &mut self,
        row: &Observation,
        i: usize,
        missing: bool,
    ) -> Result<(), Status> {
        let task = &self.tasks[self.cursor];
        let need = &task.needs[i];
        if passes(self, &need.key, row) {
            return Ok(());
        }
        if !self.upsert(need.item)
            && let Some(denial) = Self::opaque_refusal(&task.needs, need.item)
        {
            if let Some(index) = need.item {
                if self.partial {
                    self.failed_at[index] = 0;
                    self.statuses[index] = Some(denial);
                } else {
                    self.refuse_after = Some(self.outer);
                }
                return Ok(());
            }
            return Err(denial);
        }
        if missing && need.disclose_missing && !self.upsert(need.item) {
            if let Some(index) = need.item {
                record_item(&mut self.statuses, index, Status::not_found(&self.domain));
                return Ok(());
            }
            if self.kind == ReadKind::Delete
                && self.allow_missing
                && need.addressed
                && self.effects.len() == 1
            {
                self.effects[0] = Effect::NoChange;
                return Ok(());
            }
            self.missing = true;
            return Ok(());
        }
        if let Some(index) = need.item {
            if !self.partial {
                // The evidence may have been requested for an outer
                // permission too. Finish the outer phase before reporting
                // a refusal due to any item sharing this physical row.
                self.refuse_after = Some(self.outer);
                return Ok(());
            }
            if need.order < self.failed_at[index] {
                self.failed_at[index] = need.order;
                self.statuses[index] = Some(need.denial.clone());
            }
            return Ok(());
        }
        Err(need.denial.clone())
    }

    fn upsert(&self, item: Option<usize>) -> bool {
        if self.kind != ReadKind::Write {
            return false;
        }
        let Some(index) = item else {
            return self.allow_missing;
        };
        let Some(plan) = &self.plan else {
            return false;
        };
        let writes = plan.writes();
        index < writes.len() && writes[index].upsert()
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

fn destination_effect(release: &Release, prior: &Effect, destination: Name) -> Option<Effect> {
    if *release == Release::Relocate {
        return match prior {
            Effect::Delete(source) | Effect::Write(source) => Some(Effect::Move {
                source: source.clone(),
                destination,
            }),
            _ => None,
        };
    }
    match prior {
        Effect::Write(_) => Some(Effect::Write(destination)),
        _ => None,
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
enum ReadVisibility {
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
            failed_at: Vec::new(),
            batch_denial: None,
            outer: 0,
            refuse_after: None,
            missing: false,
            partial: false,
            all_failed: String::new(),
            invalid: false,
            allow_missing: false,
            kind,
            parents: None,
            selected: Vec::new(),
        }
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
    ) -> Result<Step, Status> {
        let mut state = Self::start(
            auth,
            server.domain(),
            super::read_kind(method, &plan.operation),
            server.errors,
        );
        state.invalid = super::is_malformed(&plan);
        let batch = super::is_batch(method, &plan);
        // A field spelling alone does not turn a custom mutation (or
        // the source of a Move) into an upsert or an idempotent Delete.
        state.allow_missing = !batch
            && plan.allow_missing
            && (method.is_standard(Standard::Update) || method.is_standard(Standard::Delete));
        if !batch && plan.operation.is_empty() {
            return Err(Status::denied(&state.domain, &method.primary_key(), ""));
        }
        // Outer requirements always precede per-item decisions.
        if let Some(status) =
            super::first_static_denial(server, method, &plan.operation, auth, &state.domain, false)
        {
            return Err(status);
        }
        state.schedule_checks(server, auth, method, &plan.operation, None)?;
        if super::has_missing(&plan.operation) || matches!(plan.target, Some(Address::Missing(_))) {
            state.missing = !(state.allow_missing
                && state.kind == ReadKind::Delete
                && matches!(plan.target, Some(Address::Missing(_))));
            state.effects.push(Effect::NoChange);
        } else if batch {
            state.batch(server, auth, method, &plan);
        } else {
            state.singular(server, method, &plan)?;
        }
        state.plan = Some(plan);
        if !state.tasks.is_empty() {
            if state.revision.is_empty() {
                return Err(Status::failed_precondition(&state.domain));
            }
            state.rules = auth.rules.clone();
            state.predicates = server.handlers.predicates.clone();
        }
        state.advance()
    }

    fn schedule_checks(
        &mut self,
        server: &Server,
        auth: &Authority,
        method: &Method,
        checks: &[Check],
        item: Option<usize>,
    ) -> Result<(), Status> {
        let mut position = 0;
        while position < checks.len() {
            let order = position;
            let check = &checks[order];
            position += 1;
            if !matches!(
                super::method_check_preview(method, check, &auth.rules, self.errors),
                Preview::Pending
            ) {
                continue;
            }
            let status = super::check_denial(&self.domain, check);
            let key = &check.permission.key;
            match &check.address {
                Address::Concrete(name) => {
                    let index = self.row_index(name, &status);
                    let addressed = addressed_field(method, check, checks);
                    let task = &mut self.tasks[index];
                    let Obligation::Read(demand) = &mut task.work else {
                        return Err(Status::fault(&self.domain));
                    };
                    demand.include(auth, key);
                    task.needs.push(Need {
                        key: key.clone(),
                        denial: status,
                        item,
                        order,
                        addressed,
                        disclose_missing: server.may_report_missing(&auth.rules, check, name),
                    });
                }
                Address::Wildcard(pattern) if check.target.is_resource() => {
                    let release = wildcard_release(method, item, check, checks);
                    let work = Obligation::Resolve {
                        key: key.clone(),
                        candidates: pattern.clone(),
                    };
                    let mut task = Task::new(work, status);
                    task.release = release;
                    let mut ranges = Vec::new();
                    ranges.push(pattern.clone());
                    task.disclose_zero = super::may_disclose_zero(
                        &server.store.catalog,
                        &auth.rules,
                        server.boundaries(),
                        self.errors,
                        key,
                        &ranges,
                    );
                    self.tasks.push(task);
                }
                Address::Wildcard(pattern) if super::search_filter_check(method, check) => {
                    let work = Obligation::FilterParents {
                        key: key.clone(),
                        candidates: pattern.clone(),
                    };
                    self.tasks.push(Task::new(work, status));
                }
                _ => return Err(status),
            }
        }
        Ok(())
    }

    fn row_index(&mut self, name: &Name, denial: &Status) -> usize {
        let mut i = 0;
        while i < self.tasks.len() {
            if let Obligation::Read(demand) = &self.tasks[i].work
                && demand.target == *name
            {
                return i;
            }
            i += 1;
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
        let primary = super::check_denial(&self.domain, first);
        let target = match &plan.target {
            Some(address) => address,
            None => &action.address,
        };
        let catalog = &server.store.catalog;
        if let Some(filter) = &method.item_filter {
            let Some(key) = catalog.key(&filter.key) else {
                return Err(Status::fault(&self.domain));
            };
            self.parents = concrete_parents(first);
            self.tasks.push(Task::new(
                Obligation::FilterItems {
                    key: filter.key.clone(),
                    patterns: key.patterns.clone(),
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
            return Ok(());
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
            self.request_membership(method, name, &primary);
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

    fn request_membership(&mut self, method: &Method, name: &Name, primary: &Status) {
        if !method.is_standard(Standard::Create) && !name.is_root() {
            self.row_index(name, primary);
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
                    false,
                )?;
            }
            return Ok(());
        }
        for check in checks {
            if check.permission.class != AccessClass::Create
                || matches!(check.target, Target::ParentOf(_))
            {
                continue;
            }
            let Address::Concrete(parent) = &check.address else {
                continue;
            };
            let source = &checks[super::action_check(checks)];
            let moving = is_move(source, check);
            self.check_destination(
                catalog,
                &check.permission.resource_type,
                parent,
                id,
                item,
                super::check_denial(&self.domain, check),
                moving,
            )?;
            // Other write guards on the same destination do not introduce
            // a second collision check.
            break;
        }
        Ok(())
    }

    fn check_destination(
        &mut self,
        catalog: &Catalog,
        ty: &str,
        parent: &Name,
        id: &str,
        item: Option<usize>,
        denial: Status,
        moving: bool,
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
        if moving {
            task.release = Release::Relocate;
        }
        task.reads = served_reads(catalog, ty);
        self.tasks.push(task);
        Ok(())
    }

    fn batch(&mut self, server: &Server, auth: &Authority, method: &Method, plan: &Plan) {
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
                return;
            }
            self.refuse_after = Some(outer);
            return;
        }
        let mut index = 0;
        while index < plan.items.len() {
            let item = &plan.items[index];
            let status =
                super::item_status(server, method, &region, item, auth, &self.domain, &key);
            if !self.partial && is_denial(&status) {
                self.refuse_after = Some(outer);
                return;
            }
            self.statuses.push(status);
            self.failed_at.push(usize::MAX);
            self.effects.push(item_effect(method, item));
            index += 1;
        }
        if !self.schedule_items(server, auth, method, plan) {
            self.refuse_after = Some(outer);
            return;
        }
        if method.is_standard(Standard::BatchCreate) {
            self.batch_destinations(&server.store.catalog, method, plan);
        }
        if self.partial {
            self.tasks.push(Task::new(Obligation::PartialBatch, denial));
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
                    &plan.items[index].checks,
                    Some(index),
                )
            {
                if !self.partial {
                    return false;
                }
                self.statuses[index] = Some(error);
                self.failed_at[index] = 0;
            }
            index += 1;
        }
        true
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
        let Some(address) = &item.address else {
            self.statuses[i] = Some(Status::invalid_argument(&self.domain));
            return;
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
        let validate_only = match &self.plan {
            Some(plan) => plan.validate_only,
            None => false,
        };
        let mut index = 0;
        while index < self.effects.len() {
            if !self.statuses.is_empty()
                && let Some(status) = &self.statuses[index]
            {
                failed.push((index, status.clone()));
            } else if validate_only {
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
        if let Obligation::Destination { item: Some(i), .. } = &task.work {
            return self.statuses[*i].is_some();
        }
        if task.needs.is_empty() {
            return false;
        }
        for need in task.needs.iter() {
            let Some(i) = need.item else {
                return false;
            };
            if !is_denial(&self.statuses[i]) || need.order < self.failed_at[i] {
                return false;
            }
        }
        true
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
        if let Some(outer) = self.refuse_after
            && self.cursor >= outer
            && let Some(denial) = &self.batch_denial
        {
            return Err(denial.clone());
        }
        if self.awaiting_policy() {
            return Ok(());
        }
        if self.missing {
            return Err(Status::not_found(&self.domain));
        }
        if self.partial && every_item_failed(&self.statuses) {
            return Err(Status::all_failed(
                &self.domain,
                &self.all_failed,
                &self.statuses,
            ));
        }
        if self.invalid {
            return Err(Status::invalid_argument(&self.domain));
        }
        if !self.partial {
            let mut i = 0;
            while i < self.statuses.len() {
                if let Some(error) = &self.statuses[i] {
                    return Err(error.clone());
                }
                i += 1;
            }
        }
        Ok(())
    }
}

fn addressed_field(method: &Method, check: &Check, checks: &[Check]) -> bool {
    match &method.address {
        Some(address) => check.target.same_field(&address.binding.target),
        None => {
            !checks.is_empty()
                && check
                    .target
                    .same_field(&checks[super::action_check(checks)].target)
        }
    }
}

fn wildcard_release(
    method: &Method,
    item: Option<usize>,
    check: &Check,
    checks: &[Check],
) -> Release {
    if item.is_none()
        && method.batch.is_none()
        && method.item_filter.is_none()
        && !method.server_streaming
        && addressed_field(method, check, checks)
    {
        Release::ResolveRead
    } else {
        Release::CheckOnly
    }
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

fn is_denial(status: &Option<Status>) -> bool {
    matches!(status,Some(s) if s.code() == Code::PermissionDenied)
}

fn item_effect(method: &Method, item: &crate::request::Item) -> Effect {
    match super::item_target(item) {
        Some(name) => effect(super::read_kind(method, &item.checks), &name),
        None => Effect::NoChange,
    }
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

fn is_move(source: &Check, destination: &Check) -> bool {
    source.target.is_resource()
        && matches!(
            source.permission.class,
            AccessClass::Delete | AccessClass::Update
        )
        && source.permission.resource_type == destination.permission.resource_type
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
