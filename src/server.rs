//! Registration, the interceptor and the handler boundary (§§4.2–4.4).
//! Client snapshots never enter this module.

use crate::context::Projection;
use crate::descriptor::{Catalog, Disposition, Method, Standard};
use crate::policy::{
    self, Ceiling, Decision, ErrorPolicy, Evaluation, Facts, Grant, PolicyError, Preview, Rule,
};
use crate::request::{self, Address, Call, Check};
use crate::store::Policy;
use crate::{Name, Pattern, Text};

impl Caller {
    pub fn new(principal: &str, subject_context: &str) -> Self {
        Self {
            principal: Text::from(principal),
            subject_context: Text::from(subject_context),
            credential: Ceiling::Unrestricted,
            grants: Vec::new(),
        }
    }
}

/// Authenticated input, supplied on each call. `subject_context` identifies
/// the principal, session, delegation and credential ceiling together.
pub struct Caller {
    pub principal: Text,
    pub subject_context: Text,
    pub credential: Ceiling,
    pub grants: Vec<Grant>,
}

pub struct Handlers {
    pub policies: Vec<Text>,
    pub item_filters: Vec<Text>,
    pub wildcard_gets: Vec<Text>,
    pub partial_batches: Vec<Text>,
    pub predicates: Vec<Text>,
}

impl Handlers {
    pub fn none() -> Self {
        Self {
            policies: Vec::new(),
            item_filters: Vec::new(),
            wildcard_gets: Vec::new(),
            partial_batches: Vec::new(),
            predicates: Vec::new(),
        }
    }
}

pub struct Server {
    pub(crate) catalog: Catalog,
    pub(crate) policy: Policy,
    pub(crate) projection: Projection,
    pub(crate) handlers: Handlers,
    pub(crate) errors: ErrorPolicy,
}

/// One recognized indirect prefix. Unknown and hidden resolutions both
/// omit an anchor. A malformed canonical result is a server fault.
pub struct Alias {
    pub supplied: Name,
    pub resolved: Option<Name>,
    pub own_resource: bool,
    pub readable_now: bool,
}

pub struct Observation {
    pub name: Name,
    pub revision: Text,
    pub row: Presence,
}

/// A row found outside the addressed collection is not a member, even if
/// the same physical entity is visible by another path.
pub enum Presence {
    Absent,
    NonMember,
    Member(Facts),
}

pub enum Obligation {
    Predicate { key: Text, target: Name },
    Resolve { key: Text, candidates: Pattern },
    FilterParents { key: Text, candidates: Pattern },
    FilterItems { key: Text },
    PartialBatch,
    HandlerPolicy(Text),
    DeploymentPolicy,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    PermissionDenied,
    InvalidArgument,
    NotFound,
    AlreadyExists,
    Unimplemented,
    Unavailable,
    FailedPrecondition,
    Aborted,
    ServerFault,
}

/// All fields are observable. In particular the resource stays empty on
/// root denials; it cannot be populated from a resolved alias.
pub struct Status {
    pub code: Code,
    pub message: Text,
    pub reason: Text,
    pub domain: Text,
    pub permission: Text,
    pub resource: Text,
}

impl core::fmt::Debug for Status {
    // Debug logging should not inadvertently include caller-supplied names.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.code.fmt(f)
    }
}

impl Status {
    fn error(domain: &Text, code: Code, reason: &str, message: &str) -> Self {
        Self {
            code,
            message: Text::from(message),
            reason: Text::from(reason),
            domain: domain.clone(),
            permission: Text::from(""),
            resource: Text::from(""),
        }
    }

    fn fault(domain: &Text) -> Self {
        Self::error(
            domain,
            Code::ServerFault,
            "AUTHORIZATION_ERROR",
            "Authorization unavailable.",
        )
    }

    fn denied(domain: &Text, key: &Text, supplied: &Text) -> Self {
        let resource = supplied.diagnostic();
        let message = Text::from("Permission '").join("", key);
        let message = if resource.is_empty() {
            message.join(
                "",
                &Text::from("' denied (or the resource might not exist)."),
            )
        } else {
            message
                .join("' denied on resource '", &resource)
                .join("", &Text::from("' (or it might not exist)."))
        };
        Self {
            code: Code::PermissionDenied,
            message,
            reason: Text::from("PERMISSION_DENIED"),
            domain: domain.clone(),
            permission: key.clone(),
            resource,
        }
    }
}

/// The interceptor has not authorized a write. The handler still needs
/// membership, collision, validation and transaction checks.
#[must_use]
pub struct Proceed {
    obligations: Vec<Obligation>,
    next: Step,
}

impl Proceed {
    pub fn obligations(&self) -> &[Obligation] {
        &self.obligations
    }

    pub fn begin(self) -> Step {
        self.next
    }
}

#[must_use]
pub enum Step {
    Read(Read),
    Complete(Outcome),
}

/// A single-use request for membership and, only if necessary, row facts.
/// Return one coherent observation at the requested revision.
#[must_use]
pub struct Read {
    name: Name,
    revision: Text,
    subject: Text,
    predicates: Vec<Text>,
    evaluations: Vec<Evaluation>,
    rules: Vec<Rule>,
    errors: ErrorPolicy,
    denial: Status,
    disclose_missing: bool,
}

pub enum Effect {
    NoChange,
    Read(Name),
    List(Name),
    ListRange(Pattern),
    Write(Name),
    Delete(Name),
    OpenStream,
}

pub struct Outcome {
    effects: Vec<Effect>,
    failed_requests: Vec<(usize, Status)>,
}

impl Outcome {
    fn one(effect: Effect) -> Self {
        let mut effects = Vec::new();
        effects.push(effect);
        Self {
            effects,
            failed_requests: Vec::new(),
        }
    }

    pub fn effects(&self) -> &[Effect] {
        &self.effects
    }

    pub fn failed_requests(&self) -> &[(usize, Status)] {
        &self.failed_requests
    }
}

impl Read {
    pub fn target(&self) -> &Name {
        &self.name
    }

    pub fn revision(&self) -> &Text {
        &self.revision
    }

    pub fn subject_context(&self) -> &Text {
        &self.subject
    }

    pub fn predicates(&self) -> &[Text] {
        &self.predicates
    }

    pub fn evaluations(&self) -> &[Evaluation] {
        &self.evaluations
    }

    pub fn finish(self, observation: Observation) -> Result<Outcome, Status> {
        if observation.revision != self.revision || observation.name != self.name {
            return Err(Status::fault(&self.denial.domain));
        }
        match observation.row {
            Presence::Absent | Presence::NonMember => {
                if self.disclose_missing {
                    Err(Status::error(
                        &self.denial.domain,
                        Code::NotFound,
                        "NOT_FOUND",
                        "Resource not found.",
                    ))
                } else {
                    Err(self.denial)
                }
            }
            Presence::Member(facts) => {
                let decision = policy::decide(
                    &self.rules,
                    &self.denial.permission,
                    &self.name,
                    &facts,
                    self.errors,
                );
                if decision == Decision::Allow {
                    Ok(Outcome::one(Effect::Read(self.name)))
                } else {
                    Err(self.denial)
                }
            }
        }
    }
}

fn contains(values: &[Text], name: &Text) -> bool {
    for value in values {
        if *value == *name {
            return true;
        }
    }
    false
}

fn universal(rules: &[Rule], key: &Text, pattern: &Pattern) -> bool {
    let mut permitted = false;
    for rule in rules {
        if rule.selects(key) && pattern.reaches(&rule.scope) {
            if rule.effect == policy::Effect::Forbid {
                return false;
            }
            if !rule.may_error && rule.predicate.is_none() && pattern.covered_by(&rule.scope) {
                permitted = true;
            }
        }
    }
    permitted
}

fn preview(check: &Check, rules: &[Rule], errors: ErrorPolicy) -> Preview {
    match &check.address {
        Address::Concrete(target) => policy::preview(rules, &check.permission.key, target, errors),
        Address::Wildcard(pattern) if universal(rules, &check.permission.key, pattern) => {
            Preview::Allowed
        }
        _ => Preview::Refuse,
    }
}

fn can_disclose(rules: &[Rule], list: &Method, target: &Name, errors: ErrorPolicy) -> bool {
    if list.requirements.len() != 1 {
        return false;
    }
    let requirement = &list.requirements[0];
    let parent = target.parent();
    if !in_domain(&requirement.binding.patterns, &parent) {
        return false;
    }
    let view = policy::preview(rules, &requirement.permission.key, &parent, errors);
    matches!(view, Preview::Allowed)
}

fn in_domain(patterns: &[Pattern], name: &Name) -> bool {
    for pattern in patterns {
        if pattern.matches(name) {
            return true;
        }
    }
    false
}

impl Server {
    /// Simple deployment: one current policy and additive, error-free grants.
    pub fn new(catalog: Catalog, policy: Policy) -> Result<Self, PolicyError> {
        Self::register(
            catalog,
            policy,
            Projection::Direct,
            Handlers::none(),
            ErrorPolicy::FailClosed,
        )
    }

    pub fn register(
        catalog: Catalog,
        policy: Policy,
        projection: Projection,
        handlers: Handlers,
        errors: ErrorPolicy,
    ) -> Result<Self, PolicyError> {
        policy::validate(&catalog, &policy, &projection)?;
        for method in catalog.methods() {
            if let Disposition::HandlerPolicy(name) = &method.disposition {
                if !contains(&handlers.policies, name) {
                    return Err(PolicyError::MissingHandler);
                }
            }
        }
        Ok(Self {
            catalog,
            policy,
            projection,
            handlers,
            errors,
        })
    }

    pub fn catalog(&self) -> &Catalog {
        &self.catalog
    }

    fn may_report_missing(&self, rules: &[Rule], check: &Check, target: &Name) -> bool {
        for method in self.catalog.methods() {
            if let Some(address) = &method.address {
                if address.operation == Standard::List
                    && address.resource_type == check.permission.resource_type
                    && can_disclose(rules, method, target, self.errors)
                {
                    return true;
                }
            }
        }
        false
    }

    /// `revision` is the host's coherent snapshot of policy and application
    /// data. No row observation can be supplied before a returned read demand.
    pub fn authorize(
        &self,
        caller: &Caller,
        call: &Call,
        revision: &str,
    ) -> Result<Proceed, Status> {
        let domain = match &self.catalog.service {
            Some(service) => service.clone(),
            None => Text::from(""),
        };
        let empty = Text::from("");
        let Some(method) = self.catalog.lookup(call.rpc.as_bytes()) else {
            return Err(Status::denied(&domain, &empty, &empty));
        };
        if !matches!(method.disposition, Disposition::Requirements) {
            return Err(Status::denied(&domain, &empty, &empty));
        }
        let key = if method.requirements.is_empty() {
            return Err(Status::denied(&domain, &empty, &empty));
        } else {
            &method.requirements[0].permission.key
        };
        if revision.as_bytes().is_empty() {
            return Err(Status::fault(&domain));
        }
        let Ok(rules) =
            policy::effective_grants(&self.catalog, &self.policy, caller, &self.projection)
        else {
            return Err(Status::fault(&domain));
        };
        let Ok(mut plan) = request::bind(&self.catalog.schema, method, &call.body) else {
            return Err(Status::denied(&domain, key, &empty));
        };
        if plan.operation.len() != 1 {
            return Err(Status::denied(&domain, key, &empty));
        }
        let Some(check) = plan.operation.pop() else {
            return Err(Status::denied(&domain, key, &empty));
        };
        let denial = Status::denied(&domain, key, &check.supplied);
        let Some(address) = &method.address else {
            return Err(denial);
        };
        let view = preview(&check, &rules, self.errors);
        match (view, address.operation, &check.address) {
            (Preview::Refuse, _, _) => Err(denial),
            (view, Standard::Get, Address::Concrete(target)) => {
                let pending = matches!(view, Preview::Pending);
                let disclose_missing = !pending || self.may_report_missing(&rules, &check, target);
                let mut read = Read {
                    revision: Text::from(revision),
                    subject: caller.subject_context.clone(),
                    name: target.clone(),
                    rules,
                    errors: self.errors,
                    denial,
                    predicates: Vec::new(),
                    evaluations: Vec::new(),
                    disclose_missing,
                };
                let mut obligations = Vec::new();
                if pending {
                    if !read.require_facts(&self.handlers) {
                        return Err(read.denial);
                    }
                    obligations.push(Obligation::Predicate {
                        key: key.clone(),
                        target: target.clone(),
                    });
                }
                Ok(Proceed {
                    obligations,
                    next: Step::Read(read),
                })
            }
            (Preview::Allowed, Standard::List, _) => {
                let effect = match &check.address {
                    Address::Concrete(parent) => Effect::List(parent.clone()),
                    Address::Wildcard(range) => Effect::ListRange(range.clone()),
                    Address::Unbound => return Err(denial),
                };
                Ok(Proceed {
                    obligations: Vec::new(),
                    next: Step::Complete(Outcome::one(effect)),
                })
            }
            _ => Err(denial),
        }
    }
}

impl Read {
    fn require_facts(&mut self, handlers: &Handlers) -> bool {
        for rule in self.rules.iter() {
            if rule.scope.covers(&self.name) && rule.selects(&self.denial.permission) {
                if let Some(predicate) = &rule.predicate {
                    if !contains(&handlers.predicates, predicate) {
                        return false;
                    }
                    if !contains(&self.predicates, predicate) {
                        self.predicates.push(predicate.clone());
                    }
                }
                if rule.may_error {
                    self.evaluations.push(Evaluation {
                        source: rule.source,
                        scope: rule.scope.clone(),
                        predicate: rule.predicate.clone(),
                        effect: rule.effect,
                    });
                }
            }
        }
        true
    }
}
