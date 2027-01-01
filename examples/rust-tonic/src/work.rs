use crate::engine::{Engine, Reach, report};
use crate::route::{Items, New, Perform, Route, Sent, Turn};
use crate::service::Program;
use crate::{Access, Application, Failure, Identity, Row};
use authz::Name;
use authz::request::Call;
use authz::server::{
    Evidence, NamedCall, Obligation, Observation, Pending, Pin, Presence, Ready, Step,
};
use bytes::Bytes;
use prost::Message;
use std::collections::{BTreeMap, BTreeSet};
use std::time::SystemTime;

/// One call at work: who makes it, and the transaction that it is both decided
/// and done in.
pub struct Work<'a, A: Application> {
    program: &'a Program<A>,
    engine: &'a Engine,
    caller: &'a Identity,
    pin: Pin<'a>,
    /// Names the transaction, whether it has begun or not. The crate refuses
    /// evidence from any other.
    revision: String,
    access: Access,
    transaction: Option<A::Transaction>,
    changed: Vec<Name>,
    /// The names that a [`Route::naming`] has chosen, one for the call or for each
    /// of its items.
    chosen: BTreeMap<Option<usize>, Name>,
}

impl<'a, A: Application> Work<'a, A> {
    pub(crate) fn new(
        program: &'a Program<A>,
        engine: &'a Engine,
        caller: &'a Identity,
        authority: &authz::server::Caller,
        access: Access,
    ) -> Result<Self, Failure> {
        let revision = program.transaction();
        let pin = engine.server.pin(authority, &revision)?;
        Ok(Self {
            program,
            engine,
            caller,
            pin,
            revision,
            access,
            transaction: None,
            changed: Vec::new(),
            chosen: BTreeMap::new(),
        })
    }

    pub fn app(&self) -> &'a A {
        &self.program.app
    }

    pub fn caller(&self) -> &'a Identity {
        self.caller
    }

    /// The transaction, which begins when it is first needed. A call that is
    /// refused without a look at any resource never has one.
    pub fn tx(&mut self) -> Result<&mut A::Transaction, Failure> {
        let begun = match self.transaction.take() {
            Some(transaction) => transaction,
            None => (self.program.app.begin(self.access)).map_err(Failure::Fault)?,
        };
        Ok(self.transaction.insert(begun))
    }

    pub fn now(&self) -> SystemTime {
        (self.program.clock)()
    }

    /// The domain of every error of the API, for a [`Status`](authz::server::Status) of an item.
    pub fn domain(&self) -> &'a str {
        self.program.api.domain()
    }

    /// Reads a request that the crate has admitted.
    pub(crate) fn decode<M: Message + Default>(&self, call: Call<'_>) -> Result<M, Failure> {
        let decoded = self.program.api.decode(call);
        decoded.map_err(|_| Failure::invalid_argument())
    }

    /// The parts of the request that a named policy goes by.
    pub fn named(&self, call: Call<'_>) -> Result<NamedCall<'a>, Failure> {
        Ok(self.pin.named_call(call)?)
    }

    /// How far the caller holds a permission, for a policy that decides about more
    /// than one resource.
    pub fn reach(&self, key: &str) -> Result<Reach, Failure> {
        self.engine.reach(&self.pin, self.caller, key, self.now())
    }

    /// Tells the streams about it that a resource has changed, once the call has
    /// succeeded.
    pub fn changes(&mut self, name: Name) {
        self.changed.push(name);
    }

    /// The name of what this call creates. Nothing else has it.
    pub fn chosen(&mut self) -> Result<Name, Failure> {
        self.take_chosen(None)
    }

    /// The name of what an item of a batch creates, by its place in the request.
    pub fn chosen_for(&mut self, item: usize) -> Result<Name, Failure> {
        self.take_chosen(Some(item))
    }

    fn take_chosen(&mut self, item: Option<usize>) -> Result<Name, Failure> {
        let chosen = self.chosen.remove(&item);
        chosen.ok_or_else(|| Failure::fault("no name was chosen for what this call creates"))
    }

    /// Makes another call for the same caller, within this one. It is decided
    /// anew, in the same transaction, and returns the encoded response. If it
    /// fails, this call has to fail too.
    pub fn run(&mut self, rpc: &str, request: &impl Message) -> Result<Vec<u8>, Failure> {
        let body = request.encode_to_vec();
        let (response, is_trial) = self.perform(Call::protobuf(rpc, &body))?;
        if is_trial {
            return Err(Failure::fault("a call within another cannot be a trial"));
        }
        Ok(response)
    }

    /// Decides whether the same caller could make another call now, and makes none.
    pub fn admit(&mut self, rpc: &str, request: &impl Message) -> Result<Ready, Failure> {
        let body = request.encode_to_vec();
        self.decide(self.program.roster.route(rpc), Call::protobuf(rpc, &body))
    }

    /// Decides a call and has its effect.
    pub(crate) fn answer(&mut self, call: Call<'_>) -> Result<Vec<u8>, Failure> {
        let (response, is_trial) = self.perform(call)?;
        if is_trial {
            // Nothing of it stays.
            self.transaction = None;
            self.changed.clear();
        }
        Ok(response)
    }

    /// Returns the response, and whether the call was only to be tried out.
    fn perform(&mut self, call: Call<'_>) -> Result<(Vec<u8>, bool), Failure> {
        let route = self.program.roster.route(call.rpc);
        let ready = match self.decide(route, call) {
            Err(Failure::Refused(status)) if !status.failed_requests().is_empty() => {
                let record = route.and_then(|route| route.records.as_ref());
                let record = record.ok_or(Failure::Refused(status.clone()))?;
                let is_trial = self.program.api.is_trial(call).map_err(Failure::Fault)?;
                return Ok((record(self, &status)?, is_trial));
            }
            admitted => admitted?,
        };
        let Some(Route {
            perform: Perform::One(perform),
            access,
            ..
        }) = route
        else {
            return Err(Failure::fault("the crate admits what nothing serves"));
        };
        if *access == Access::Write {
            self.record(call.rpc, &ready)?;
        }
        let plan = ready.plan();
        let is_trial = plan.is_some_and(authz::request::Plan::validate_only);
        Ok((perform(self, call, &ready)?, is_trial))
    }

    /// Only decides a call, and returns the items that the caller may see, if they
    /// are filtered.
    pub(crate) fn allow(&mut self, call: Call<'_>) -> Result<BTreeSet<String>, Failure> {
        let route = self.program.roster.route(call.rpc);
        self.decide(route, call).map(|ready| selected(&ready))
    }

    /// Decides if a client may begin to send a stream.
    pub(crate) fn begin(&mut self, rpc: &str) -> Result<(), Failure> {
        self.allow(Call::protobuf(rpc, &[])).map(drop)
    }

    /// Has the effect of a call whose client has sent a stream.
    pub(crate) fn collect(&mut self, rpc: &str, messages: &[Bytes]) -> Result<Vec<u8>, Failure> {
        self.begin(rpc)?;
        match self.program.roster.route(rpc).map(|route| &route.perform) {
            // The handler makes a call for each message, and each is recorded.
            Some(Perform::Many(perform)) => perform(self, messages),
            _ => Err(Failure::fault("the crate admits what nothing serves")),
        }
    }

    /// Decides a call that is answered by a stream, and returns what there is to
    /// send and the items that the caller may see, if they are filtered.
    pub(crate) fn turn(
        &mut self,
        next: &mut Turn<A>,
        call: Call<'_>,
    ) -> Result<(Sent, BTreeSet<String>), Failure> {
        let ready = self.decide(self.program.roster.route(call.rpc), call)?;
        Ok((next(self, call, &ready)?, selected(&ready)))
    }

    /// Keeps what the call has changed, and returns which resources that is about.
    pub(crate) fn finish(self) -> Result<Vec<Name>, Failure> {
        match self.transaction {
            Some(transaction) if self.access == Access::Write => {
                self.program.goes_on()?;
                let committed = self.program.app.commit(transaction);
                committed.map_err(Failure::Fault)?;
            }
            _ => {}
        }
        Ok(self.changed)
    }

    fn record(&mut self, rpc: &str, ready: &Ready) -> Result<(), Failure> {
        let (app, caller) = (self.app(), self.caller);
        app.record(self.tx()?, caller, rpc, ready.effects())
            .map_err(Failure::Fault)
    }

    /// Decides a call, with whatever has to be looked up for it (§4.3).
    fn decide(&mut self, route: Option<&Route<A>>, call: Call<'_>) -> Result<Ready, Failure> {
        let step = self.pin.authorize(call);
        let mut step = step.inspect_err(|status| report(status.alerts()))?;
        report(step.alerts());
        loop {
            let pending = match step {
                Step::Ready(ready) => return Ok(ready),
                Step::Pending(pending) => pending,
            };
            let Some(route) = route else {
                return Err(Failure::Refused(pending.deny()));
            };
            let evidence = match self.evidence(route, call, &pending) {
                Ok(evidence) => evidence,
                Err(Failure::Fault(cause)) => {
                    tracing::error!(rpc = call.rpc, ?cause, "nothing could be looked up");
                    return Err(Failure::Refused(pending.unavailable()));
                }
                Err(failure) => return Err(failure),
            };
            step = pending.resume(evidence)?;
        }
    }

    fn evidence(
        &mut self,
        route: &Route<A>,
        call: Call<'_>,
        pending: &Pending,
    ) -> Result<Evidence, Failure> {
        let revision = pending.revision().to_owned();
        let predicates = pending.predicates();
        let unserved = || Failure::fault("the crate asks for what no route has");
        Ok(match pending.obligation() {
            Obligation::Read(demand) => {
                let row = self
                    .find(std::slice::from_ref(demand.target()), &predicates)?
                    .pop();
                Evidence::Row(self.observation(demand.target().clone(), row))
            }
            Obligation::Resolve { candidates, .. } => Evidence::Matches {
                revision,
                rows: self.all(std::slice::from_ref(candidates), &predicates)?,
            },
            Obligation::FilterParents { candidates, .. } => Evidence::Parents {
                revision,
                rows: self.all(std::slice::from_ref(candidates), &predicates)?,
            },
            Obligation::FilterItems { patterns, .. } => {
                let rows = match route.items.as_ref().ok_or_else(unserved)? {
                    Items::All => self.all(patterns, &predicates)?,
                    Items::Found(find) => {
                        let names = find(self, call, patterns)?;
                        let rows = self.find(&names, &predicates)?;
                        self.observations(rows)
                    }
                };
                Evidence::Items { revision, rows }
            }
            Obligation::Destination {
                parent, id, item, ..
            } => {
                let item = *item;
                let new = New { parent, id, item };
                let name = (route.names.as_ref().ok_or_else(unserved)?)(self, call, new)?;
                let row = self.find(std::slice::from_ref(&name), &predicates)?.pop();
                let destination = self.observation(name.clone(), row);
                self.chosen.insert(item, name);
                Evidence::Destination(destination)
            }
            Obligation::PartialBatch => {
                let before = pending.batch_failures().ok_or_else(unserved)?;
                Evidence::Batch {
                    revision,
                    failures: (route.fails.as_ref().ok_or_else(unserved)?)(self, call, before)?,
                }
            }
            Obligation::HandlerPolicy(name) => {
                let policies = &self.program.roster.policies;
                let (_, policy) = (policies.iter())
                    .find(|(known, _)| known == name)
                    .ok_or_else(unserved)?;
                Evidence::Policy {
                    name: name.clone(),
                    revision,
                    outcome: policy(self, call)?,
                }
            }
            Obligation::DeploymentPolicy(name) => Evidence::Policy {
                name: name.clone(),
                revision,
                outcome: (route.guard.ok_or_else(unserved)?)(self, call)?,
            },
            // The README says that names are taken as they are written.
            _ => return Err(unserved()),
        })
    }

    /// Returns the rows that exist, each once and in the order of the names.
    fn find(&mut self, names: &[Name], predicates: &[String]) -> Result<Vec<Row>, Failure> {
        let (app, caller) = (self.app(), self.caller);
        let found = app.find(self.tx()?, caller, names, predicates);
        let found = found.map_err(Failure::Fault)?;
        let entry = |row: Row| (row.name.as_str().to_owned(), row);
        let mut found: BTreeMap<_, _> = found.into_iter().map(entry).collect();
        let rows = names.iter().filter_map(|name| found.remove(name.as_str()));
        Ok(rows.collect())
    }

    fn all(
        &mut self,
        patterns: &[authz::Pattern],
        predicates: &[String],
    ) -> Result<Vec<Observation>, Failure> {
        let (app, caller) = (self.app(), self.caller);
        let (mut rows, mut seen) = (Vec::new(), BTreeSet::new());
        for pattern in patterns {
            let found = app.matching(self.tx()?, caller, pattern, predicates);
            for row in found.map_err(Failure::Fault)? {
                if pattern.matches(&row.name) && seen.insert(row.name.as_str().to_owned()) {
                    rows.push(row);
                }
            }
        }
        Ok(self.observations(rows))
    }

    fn observations(&self, rows: Vec<Row>) -> Vec<Observation> {
        let observe = |row: Row| self.observation(row.name.clone(), Some(row));
        rows.into_iter().map(observe).collect()
    }

    fn observation(&self, name: Name, row: Option<Row>) -> Observation {
        Observation {
            name,
            revision: self.revision.clone(),
            row: row.map_or(Presence::Absent, |row| Presence::Member(row.facts)),
        }
    }
}

fn selected(ready: &Ready) -> BTreeSet<String> {
    let names = ready.selected().iter();
    names.map(|name| name.as_str().to_owned()).collect()
}

/// A named policy's answer, with the resource that a refusal is about. Name only
/// what the caller has sent, as [`NamedCall::texts`] returns it.
pub fn decided(
    allowed: bool,
    resource: Option<authz::server::ReportSpelling>,
) -> authz::server::PolicyOutcome {
    if allowed {
        authz::server::PolicyOutcome::Allowed
    } else {
        authz::server::PolicyOutcome::Denied {
            permission: None,
            resource,
        }
    }
}
