//! The same effective grants serve the RPC interceptor, named policies,
//! per-row filters and the context endpoint. No synthetic request is needed
//! to check a key at a canonical name.

use super::flow::{Pending, ReadVisibility, observable_reads, shows, visibility};
use super::{
    Alias, Authority, Call, Evaluation, Observation, Pin, Presence, Query, QueryError, QueryOutput,
    Snapshot, Status, Step,
};
use crate::Name;
use crate::descriptor::Target;
use crate::domain::in_domain;
use crate::policy::{self, Alert, Decision, ErrorPolicy, Preview, Rule};
use alloc::{string::String, vec::Vec};

impl Pin<'_> {
    /// Operator diagnostics raised while compiling this pin.
    pub fn alerts(&self) -> &[Alert] {
        &self.authority.alerts
    }

    /// The pinned storage version. Check the version returned by the
    /// storage engine instead of copying this value into its observation.
    pub fn revision(&self) -> &str {
        &self.authority.revision
    }

    /// Enforce an RPC against this pin.
    pub fn authorize(&self, call: Call<'_>) -> Result<Step, Status> {
        self.server.enforce(&self.authority, call, &[], false)
    }

    /// Resolve indirect prefixes before applying policy. Supply the
    /// observations made by the host at this transaction's revision.
    pub fn authorize_with_aliases(
        &self,
        call: Call<'_>,
        aliases: &[Alias],
    ) -> Result<Step, Status> {
        self.server.enforce(&self.authority, call, aliases, false)
    }

    /// The same, but look up the names of the items in a batch only once the
    /// operation is authorized (§4.3). Supply the observations for the names
    /// of the operation, such as `parent`. If the call has items,
    /// [`Obligation::BatchAliases`] then asks for those of the items. The
    /// decision is the one that [`Self::authorize_with_aliases`] would make
    /// with all of them.
    ///
    /// [`Obligation::BatchAliases`]: super::Obligation::BatchAliases
    pub fn authorize_in_phases(&self, call: Call<'_>, aliases: &[Alias]) -> Result<Step, Status> {
        self.server.enforce(&self.authority, call, aliases, true)
    }

    /// Go on with a batch that waits for [`Obligation::BatchAliases`]. Supply
    /// only observations that were not supplied before, made at `revision`.
    /// The storage engine reports that version. These are server faults:
    ///
    /// - a repeated prefix, or another revision;
    /// - an alias that applies to a name of the operation, which was decided
    ///   without it;
    /// - a pin of another caller, credential, policy or deployment than the
    ///   one that began the call.
    ///
    /// [`Obligation::BatchAliases`]: super::Obligation::BatchAliases
    pub fn resolve_batch(
        &self,
        pending: Pending,
        revision: &str,
        aliases: &[Alias],
    ) -> Result<Step, Status> {
        pending.resolve_batch(self.server, &self.authority, revision, aliases)
    }

    /// Project from exactly the grants used for point and RPC decisions.
    pub fn query_permission_contexts(
        &self,
        query: &Query,
        snapshot: &Snapshot,
    ) -> Result<QueryOutput, QueryError> {
        self.query_with_aliases(query, snapshot, &[])
    }

    /// Resolve, check disclosure and group the supplied query anchors.
    pub fn query_with_aliases(
        &self,
        query: &Query,
        snapshot: &Snapshot,
        aliases: &[Alias],
    ) -> Result<QueryOutput, QueryError> {
        self.server.project(
            &self.authority,
            query,
            snapshot,
            aliases,
            String::new(),
            &[],
            snapshot.proof_expiry,
        )
    }

    /// Check **one** declared permission, not an entire Get or List RPC.
    /// Pass `None` for an unbindable target: the resulting denial names
    /// the key but not a resource. A root check requires `Some(&Name::root())`.
    /// Never pass the private canonical resolution of a caller-supplied alias
    /// as its public diagnostic spelling.
    pub fn check(&self, key: &str, target: Option<&Name>) -> Point {
        let auth = &self.authority;
        let Some(declared) = self.server.store.catalog.key(key) else {
            return Point::UnknownKey {
                alerts: auth.alerts.clone(),
            };
        };
        let key = &declared.permission.key;
        let Some(name) = target else {
            return Point::Denied(self.refusal(key, ""));
        };
        if !in_domain(&declared.patterns, name) {
            return Point::Denied(self.refusal(key, ""));
        }
        let refusal = self.refusal(key, name.as_str());
        match policy::preview(&auth.rules, key, name, self.server.errors) {
            Preview::Refuse => Point::Denied(refusal),
            Preview::Allowed => Point::Allowed {
                alerts: auth.alerts.clone(),
            },
            Preview::Pending => {
                if !super::supported(&auth.rules, key, name, &self.server.handlers.predicates) {
                    return Point::Denied(refusal);
                }
                let mut demand = Demand::new(name);
                demand.include(auth, key);
                Point::NeedsFacts(PointRead {
                    demand,
                    refusal,
                    revision: auth.revision.clone(),
                    subject: auth.subject.clone(),
                    rules: auth.rules.clone(),
                    errors: self.server.errors,
                })
            }
        }
    }

    /// Whether a Get or List that this API serves would show the caller this
    /// resource. A method that does not declare what it requires proves
    /// nothing. An [`Alias`] to the resource is [`Visibility::Readable`] in
    /// the first case and [`Visibility::Hidden`] in the second.
    ///
    /// [`Visibility::Readable`]: super::Visibility::Readable
    /// [`Visibility::Hidden`]: super::Visibility::Hidden
    pub fn check_served_read(&self, target: &Name) -> ServedRead {
        let state = Pending::judge(self.server, &self.authority);
        let reads = observable_reads(self.server.store.catalog(), target);
        match visibility(&state, &reads, target) {
            ReadVisibility::Allowed => ServedRead::Readable,
            ReadVisibility::Refused => ServedRead::Hidden,
            ReadVisibility::Pending => {
                let demand = state.destination_demand(&reads, target);
                ServedRead::NeedsFacts(ReadCheck {
                    state,
                    reads,
                    demand,
                })
            }
        }
    }

    /// Whether the caller may be told that there is no such resource, which is
    /// so if they could list the collection it would be in (§4.3). Otherwise
    /// answer as for a resource that is there and refused to them.
    pub fn may_report_missing(&self, target: &Name) -> bool {
        self.server
            .may_report_missing(&self.authority.rules, target)
    }

    pub(super) fn refusal(&self, key: &str, supplied: &str) -> Status {
        let mut denial = Status::denied(self.server.domain(), key, supplied);
        denial.alerts = self.authority.alerts.clone();
        denial
    }
}

/// A named handler's decision. Unknown keys are deployment errors. Never
/// treat them, missing facts, or an absent row as a successful decision.
#[must_use]
pub enum Point {
    #[non_exhaustive]
    UnknownKey {
        alerts: Vec<Alert>,
    },
    Denied(Status),
    #[non_exhaustive]
    Allowed {
        alerts: Vec<Alert>,
    },
    NeedsFacts(PointRead),
}

impl Point {
    pub fn alerts(&self) -> &[Alert] {
        match self {
            Self::UnknownKey { alerts } | Self::Allowed { alerts } => alerts,
            Self::Denied(status) => status.alerts(),
            Self::NeedsFacts(read) => read.refusal.alerts(),
        }
    }
}

/// What the reads that an API serves show of one resource.
#[must_use]
pub enum ServedRead {
    Readable,
    Hidden,
    NeedsFacts(ReadCheck),
}

/// A consuming continuation of [`Pin::check_served_read`] that waits for the
/// row. It may cross an async boundary.
#[must_use]
pub struct ReadCheck {
    state: Pending,
    // Each is a complete served read, never just its first key.
    reads: Vec<Vec<(String, Target)>>,
    demand: Demand,
}

impl ReadCheck {
    pub fn demand(&self) -> &Demand {
        &self.demand
    }
    pub fn revision(&self) -> &str {
        self.state.revision()
    }

    /// A row that is absent is hidden. A mismatched observation is a host
    /// fault.
    pub fn finish(self, observation: Observation) -> Result<ServedRead, Status> {
        if observation.revision.as_str() != self.state.revision()
            || self.demand.target != observation.name
        {
            return Err(self.state.fault());
        }
        if let Presence::Member(facts) = &observation.row
            && shows(&self.state, &self.reads, &observation.name, facts)
        {
            return Ok(ServedRead::Readable);
        }
        Ok(ServedRead::Hidden)
    }
}

/// One physical target may supply facts for several independent checks.
#[derive(Clone)]
pub struct Demand {
    pub(super) target: Name,
    predicates: Vec<String>,
    evaluations: Vec<Evaluation>,
}

impl Demand {
    pub(super) fn new(name: &Name) -> Self {
        Self {
            target: name.clone(),
            predicates: Vec::new(),
            evaluations: Vec::new(),
        }
    }

    pub fn target(&self) -> &Name {
        &self.target
    }
    pub fn predicates(&self) -> &[String] {
        &self.predicates
    }
    pub fn evaluations(&self) -> &[Evaluation] {
        &self.evaluations
    }

    fn includes(&self, source: usize) -> bool {
        for evaluation in self.evaluations.iter() {
            if evaluation.rule.source == source {
                return true;
            }
        }
        false
    }

    pub(super) fn include(&mut self, auth: &Authority, key: &String) {
        self.include_rules(&auth.rules, &auth.subject, &auth.revision, key);
    }

    pub(super) fn include_rules(
        &mut self,
        rules: &[Rule],
        subject: &String,
        revision: &String,
        key: &String,
    ) {
        for rule in rules.iter() {
            if !rule.scope.covers(&self.target) || !rule.selects(key) {
                continue;
            }
            if let Some(predicate) = &rule.predicate
                && !self.predicates.contains(predicate)
            {
                self.predicates.push(predicate.clone());
            }
            if rule.may_error && !self.includes(rule.source) {
                self.evaluations.push(Evaluation {
                    subject: subject.clone(),
                    revision: revision.clone(),
                    target: self.target.clone(),
                    rule: rule.clone(),
                });
            }
        }
    }
}

/// A consuming point continuation. It owns the observations required, the
/// effective rules and the diagnostic. It may cross an async boundary.
#[must_use]
pub struct PointRead {
    demand: Demand,
    refusal: Status,
    revision: String,
    subject: String,
    rules: Vec<Rule>,
    errors: ErrorPolicy,
}

impl PointRead {
    pub fn demand(&self) -> &Demand {
        &self.demand
    }
    pub fn revision(&self) -> &str {
        &self.revision
    }

    /// A mismatched observation is a host fault, not a policy denial.
    pub fn finish(self, observation: Observation) -> Result<Point, Status> {
        if self.revision != observation.revision || self.demand.target != observation.name {
            let mut status = Status::fault(&self.refusal.domain);
            status.alerts = self.refusal.alerts;
            return Err(status);
        }
        if let Presence::Member(facts) = observation.row
            && policy::decide(
                &self.rules,
                self.refusal.permission(),
                &self.demand.target,
                &facts,
                self.errors,
                &self.subject,
                &self.revision,
            ) == Decision::Allow
        {
            return Ok(Point::Allowed {
                alerts: self.refusal.alerts,
            });
        }
        Ok(Point::Denied(self.refusal))
    }
}
