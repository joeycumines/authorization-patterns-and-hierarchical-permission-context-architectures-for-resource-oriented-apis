//! Role selectors, ceilings and pointwise decisions (§§1.2, 3.2–3.3).

use crate::Name;
use crate::descriptor::{AccessClass, Permission, same_texts};
use alloc::string::String;
use alloc::vec::Vec;

mod document;
mod evolution;
mod expand;
pub(crate) mod spelling;
pub use document::{Assignment, Boundary, Membership, Policy, Recipient, Role, VisibleParent};
use evolution::same_text;
pub use evolution::{
    CapabilityDiff, Change, EffectChange, KeyChange, KeyPart, MethodChange, MethodPart,
    ResourceChange, ResourcePart, RoleChange, SelectorIssue, ServiceChange,
};
pub use expand::PolicyError;
pub(crate) use expand::{effective_grants, private_below, validate};

/// A policy problem for the operator, never for a wire response or an RPC
/// error detail. The key and scope may themselves be confidential.
#[derive(Clone)]
pub struct Alert {
    key: String,
    scope: Name,
    kind: AlertKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum AlertKind {
    PrivateRule,
    NonUniqueResource,
    /// A permit reaches a resource whose ceiling withholds one of its keys, so
    /// every call of its holder fails (§3.3).
    BroaderThanCeiling,
}

impl Alert {
    pub fn kind(&self) -> AlertKind {
        self.kind
    }

    pub(crate) fn non_unique(key: &str, prefix: Name) -> Self {
        Self {
            key: String::from(key),
            scope: prefix,
            kind: AlertKind::NonUniqueResource,
        }
    }
    /// The permission that the rule or the row is about.
    pub fn key(&self) -> &str {
        &self.key
    }

    /// Where the rule is attached, not necessarily the requested anchor.
    pub fn scope(&self) -> &Name {
        &self.scope
    }
}

impl core::fmt::Display for Alert {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self.kind {
            AlertKind::PrivateRule => "private rule outside the disclosure policy",
            AlertKind::NonUniqueResource => "resource ID is not unique across parents",
            AlertKind::BroaderThanCeiling => "a permit crosses a narrower descendant ceiling",
        })
    }
}

impl core::fmt::Debug for Alert {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.kind.fmt(f)
    }
}

/// An authority can ignore a reported error, never a missing observation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorPolicy {
    FailClosed,
    SkipErrors,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Permit,
    Forbid,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Succeeded,
    Failed,
}

/// Observations at one target in one snapshot. A fault belongs to the
/// originating grant, not a key produced by expanding that grant.
pub struct Facts {
    predicates: Vec<(String, bool)>,
    evaluations: Vec<(Evaluation, Fault)>,
}

impl Facts {
    pub fn unknown() -> Self {
        Self {
            predicates: Vec::new(),
            evaluations: Vec::new(),
        }
    }

    pub fn predicate_result(&mut self, name: &str, value: bool) {
        self.predicates.push((String::from(name), value));
    }

    pub fn evaluation_result(&mut self, grant: &Evaluation, result: Fault) {
        self.evaluations.push((grant.clone(), result));
    }

    pub(crate) fn predicate(&self, name: &String) -> Option<bool> {
        let mut seen = None;
        for (key, value) in self.predicates.iter() {
            if *key == *name {
                if let Some(prior) = seen {
                    if prior != *value {
                        return None;
                    }
                }
                seen = Some(*value);
            }
        }
        seen
    }

    fn evaluation(
        &self,
        rule: &Rule,
        key: &str,
        target: &Name,
        subject: &str,
        revision: &str,
    ) -> Option<Fault> {
        let mut seen = None;
        for (evaluation, value) in self.evaluations.iter() {
            if evaluation.rule.source == rule.source
                && evaluation.subject == subject
                && evaluation.revision == revision
                && evaluation.target == *target
                && evaluation.rule.scope == rule.scope
                && evaluation.rule.effect == rule.effect
                && evaluation.rule.selects(key)
            {
                if let Some(prior) = seen {
                    if prior != *value {
                        return None;
                    }
                }
                seen = Some(*value);
            }
        }
        seen
    }
}

/// Identifies one grant evaluation in the current read demand. Its keys
/// share a single observation, even if the grant names several roles. A
/// result cannot be carried to another target, subject context or revision.
#[derive(Clone)]
pub struct Evaluation {
    pub(crate) subject: String,
    pub(crate) revision: String,
    pub(crate) target: Name,
    pub(crate) rule: Rule,
}

impl Evaluation {
    pub fn scope(&self) -> &Name {
        &self.rule.scope
    }
    pub fn predicate(&self) -> Option<&str> {
        match &self.rule.predicate {
            Some(name) => Some(name),
            None => None,
        }
    }
    pub fn effect(&self) -> Effect {
        self.rule.effect
    }
    pub fn keys(&self) -> &[String] {
        &self.rule.keys
    }
}

/// The two selector arms are exclusive. Neither an access class nor a
/// credential ceiling is a permission key.
#[derive(Clone)]
pub enum Action {
    Class(AccessClass),
    Operation(String),
}

#[derive(Clone)]
pub enum ResourceType {
    Any,
    Exact(String),
}

impl ResourceType {
    fn matches(&self, name: &String) -> bool {
        match self {
            Self::Any => true,
            Self::Exact(value) => *value == *name,
        }
    }
}

#[derive(Clone)]
pub struct Selector {
    pub resource: ResourceType,
    pub action: Action,
}

impl Selector {
    pub fn class(resource_type: &str, class: AccessClass) -> Self {
        Self {
            resource: ResourceType::Exact(String::from(resource_type)),
            action: Action::Class(class),
        }
    }

    pub fn operation(resource_type: &str, operation: &str) -> Self {
        Self {
            resource: ResourceType::Exact(String::from(resource_type)),
            action: Action::Operation(String::from(operation)),
        }
    }

    pub fn selects(&self, permission: &Permission, effect: Effect) -> bool {
        if !self.resource.matches(&permission.resource_type) {
            return false;
        }
        match &self.action {
            Action::Class(class) => {
                *class == permission.class
                    && (!permission.explicit_only || effect == Effect::Forbid)
            }
            Action::Operation(name) => *name == permission.operation,
        }
    }
}

#[derive(Clone)]
pub struct Limit {
    pub resource: ResourceType,
    pub class: AccessClass,
}

/// An empty restriction excludes all operations. It is not an absent ceiling.
#[derive(Clone)]
pub enum Ceiling {
    Unrestricted,
    Restricted(Vec<Limit>),
}

impl Ceiling {
    pub fn permits(&self, permission: &Permission) -> bool {
        let Self::Restricted(entries) = self else {
            return true;
        };
        for entry in entries.iter() {
            if entry.class == permission.class && entry.resource.matches(&permission.resource_type)
            {
                return true;
            }
        }
        false
    }

    pub fn read_only(&self) -> bool {
        let Self::Restricted(entries) = self else {
            return false;
        };
        for entry in entries.iter() {
            if entry.class != AccessClass::Read {
                return false;
            }
        }
        true
    }
}

#[derive(Clone)]
pub struct ScopedCeiling {
    pub scope: Name,
    pub ceiling: Ceiling,
}

#[derive(Clone)]
pub enum Selection {
    Roles(Vec<String>),
    Selectors(Vec<Selector>),
}

/// A candidate grant. Its selection is resolved against a live catalog at
/// registration (durable policy) or pin time (credential grants).
#[derive(Clone)]
pub struct Grant {
    pub(crate) scope: Name,
    selection: Selection,
    pub(crate) effect: Effect,
    ceiling: Ceiling,
    pub(crate) predicate: Option<String>,
    may_error: bool,
    pub(crate) private: bool,
}

impl Grant {
    pub fn permit(scope: Name, selection: Selection) -> Self {
        Self {
            scope,
            selection,
            effect: Effect::Permit,
            ceiling: Ceiling::Unrestricted,
            predicate: None,
            may_error: false,
            private: false,
        }
    }

    pub fn forbid(scope: Name, selection: Selection) -> Self {
        let mut grant = Self::permit(scope, selection);
        grant.effect = Effect::Forbid;
        grant
    }

    pub fn scope(&self) -> &Name {
        &self.scope
    }
    pub fn effect(&self) -> Effect {
        self.effect
    }
    pub fn selection(&self) -> &Selection {
        &self.selection
    }

    /// Require an observed predicate before this grant applies.
    pub fn when(mut self, predicate: &str) -> Result<Self, PolicyError> {
        if predicate.is_empty() {
            return Err(PolicyError::InvalidPredicate);
        }
        self.predicate = Some(String::from(predicate));
        Ok(self)
    }

    /// The authority cannot establish that evaluating this rule is error-free.
    #[must_use]
    pub fn fallible(mut self) -> Self {
        self.may_error = true;
        self
    }

    /// Withhold the rule under the deployment's disclosure boundaries.
    #[must_use]
    pub fn private(mut self) -> Self {
        self.private = true;
        self
    }

    /// Validate even a forbid's raw ceiling, but attenuate only permits.
    #[must_use]
    pub fn with_ceiling(mut self, ceiling: Ceiling) -> Self {
        self.ceiling = ceiling;
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Evidence {
    Satisfied,
    Unsatisfied,
    Unresolved,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    Allow,
    Deny,
}

pub(crate) enum Preview {
    Refuse,
    Pending,
    Allowed,
}

/// Kept private: only grant expansion can issue permission keys.
#[derive(Clone)]
pub(crate) struct Rule {
    pub scope: Name,
    pub keys: Vec<String>,
    pub effect: Effect,
    pub predicate: Option<String>,
    pub may_error: bool,
    pub final_rule: bool,
    /// Whether the caller may not learn that this rule exists (§3.6).
    pub hidden: bool,
    pub source: usize,
}

impl Rule {
    /// The remaining fields follow from these and its place in the list.
    fn is_same(&self, other: &Rule) -> bool {
        self.scope == other.scope
            && same_texts(&self.keys, &other.keys)
            && self.effect == other.effect
            && same_text(&self.predicate, &other.predicate)
            && self.may_error == other.may_error
            && self.hidden == other.hidden
    }

    pub(crate) fn selects(&self, key: &str) -> bool {
        for candidate in self.keys.iter() {
            if candidate == key {
                return true;
            }
        }
        false
    }

    fn observe(
        &self,
        facts: &Facts,
        key: &str,
        target: &Name,
        subject: &str,
        revision: &str,
    ) -> Evidence {
        if self.may_error {
            match facts.evaluation(self, key, target, subject, revision) {
                Some(Fault::Succeeded) => {}
                Some(Fault::Failed) => return Evidence::Error,
                None => return Evidence::Unresolved,
            }
        }
        let Some(predicate) = &self.predicate else {
            return Evidence::Satisfied;
        };
        match facts.predicate(predicate) {
            Some(true) => Evidence::Satisfied,
            Some(false) => Evidence::Unsatisfied,
            None => Evidence::Unresolved,
        }
    }
}

pub(crate) fn same_rules(left: &[Rule], right: &[Rule]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if !left[i].is_same(&right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn same_boundaries(left: &[Boundary], right: &[Boundary]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if left[i].key != right[i].key || !left[i].level.is_same(&right[i].level) {
            return false;
        }
        i += 1;
    }
    true
}

/// Separate impossibility from an unresolved check. This walk does not
/// read storage and cannot turn a missing fault observation into success.
pub(crate) fn preview(rules: &[Rule], key: &str, target: &Name, errors: ErrorPolicy) -> Preview {
    let mut possible = false;
    let mut certain = false;
    let mut blocker = false;
    for rule in rules {
        if rule.scope.covers(target) && rule.selects(key) {
            match rule.effect {
                Effect::Forbid => {
                    if rule.predicate.is_none()
                        && (!rule.may_error || errors == ErrorPolicy::FailClosed)
                    {
                        return Preview::Refuse;
                    }
                    blocker = true;
                }
                Effect::Permit => {
                    possible = true;
                    if rule.predicate.is_none() && !rule.may_error {
                        certain = true;
                    }
                }
            }
        }
    }
    if !possible {
        Preview::Refuse
    } else if certain && !blocker {
        Preview::Allowed
    } else {
        Preview::Pending
    }
}

/// Decide one key against a single set of observations.
pub(crate) fn decide(
    rules: &[Rule],
    key: &str,
    target: &Name,
    facts: &Facts,
    errors: ErrorPolicy,
    subject: &str,
    revision: &str,
) -> Decision {
    let mut decision = Decision::Deny;
    for rule in rules {
        if !rule.scope.covers(target) || !rule.selects(key) {
            continue;
        }
        match (
            rule.effect,
            rule.observe(facts, key, target, subject, revision),
        ) {
            (_, Evidence::Unsatisfied) => {}
            (_, Evidence::Error) if errors == ErrorPolicy::SkipErrors => {}
            (Effect::Forbid, _) => return Decision::Deny,
            (Effect::Permit, Evidence::Satisfied) => decision = Decision::Allow,
            (Effect::Permit, _) => {}
        }
    }
    decision
}
