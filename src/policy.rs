//! Role selectors, ceilings and pointwise decisions (§§1.2, 3.2–3.3).

use crate::descriptor::{AccessClass, Permission};
use crate::{Name, Text};

mod evolution;
mod expand;
pub use evolution::{CapabilityDiff, EffectChange, RoleChange, SelectorIssue};
pub use expand::PolicyError;
pub(crate) use expand::{effective_grants, private_below, validate};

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
    predicates: Vec<(Text, bool)>,
    evaluations: Vec<(usize, Fault)>,
}

impl Facts {
    pub fn unknown() -> Self {
        Self {
            predicates: Vec::new(),
            evaluations: Vec::new(),
        }
    }

    pub fn predicate_result(&mut self, name: &str, value: bool) {
        self.predicates.push((Text::from(name), value));
    }

    pub fn evaluation_result(&mut self, grant: &Evaluation, result: Fault) {
        self.evaluations.push((grant.source, result));
    }

    pub(crate) fn predicate(&self, name: &Text) -> Option<bool> {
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

    pub(crate) fn evaluation(&self, source: usize) -> Option<Fault> {
        let mut seen = None;
        for (index, value) in self.evaluations.iter() {
            if *index == source {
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
/// share a single observation, even if the grant names several roles.
pub struct Evaluation {
    pub(crate) source: usize,
    pub scope: Name,
    pub predicate: Option<Text>,
    pub effect: Effect,
}

/// The two selector arms are exclusive. Neither an access class nor a
/// credential ceiling is a permission key.
#[derive(Clone)]
pub enum Action {
    Class(AccessClass),
    Operation(Text),
}

#[derive(Clone)]
pub enum ResourceType {
    Any,
    Exact(Text),
}

impl ResourceType {
    fn matches(&self, name: &Text) -> bool {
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
            resource: ResourceType::Exact(Text::from(resource_type)),
            action: Action::Class(class),
        }
    }

    pub fn operation(resource_type: &str, operation: &str) -> Self {
        Self {
            resource: ResourceType::Exact(Text::from(resource_type)),
            action: Action::Operation(Text::from(operation)),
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

pub struct ScopedCeiling {
    pub scope: Name,
    pub ceiling: Ceiling,
}

#[derive(Clone)]
pub enum Selection {
    Roles(Vec<Text>),
    Selectors(Vec<Selector>),
}

#[derive(Clone)]
pub struct Grant {
    pub scope: Name,
    pub selection: Selection,
    pub effect: Effect,
    pub ceiling: Ceiling,
    pub predicate: Option<Text>,
    pub may_error: bool,
    pub final_rule: bool,
    pub private: bool,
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
            final_rule: false,
            private: false,
        }
    }

    pub fn forbid(scope: Name, selection: Selection) -> Self {
        let mut grant = Self::permit(scope, selection);
        grant.effect = Effect::Forbid;
        grant.final_rule = true;
        grant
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
pub(crate) struct Rule {
    pub scope: Name,
    pub keys: Vec<Text>,
    pub effect: Effect,
    pub predicate: Option<Text>,
    pub may_error: bool,
    pub final_rule: bool,
    /// The keys for which the caller may not learn that this rule exists.
    pub hidden: Vec<Text>,
    pub source: usize,
}

impl Rule {
    pub(crate) fn selects(&self, key: &Text) -> bool {
        for candidate in self.keys.iter() {
            if *candidate == *key {
                return true;
            }
        }
        false
    }

    pub(crate) fn is_hidden(&self, key: &Text) -> bool {
        for candidate in self.hidden.iter() {
            if *candidate == *key {
                return true;
            }
        }
        false
    }

    pub(crate) fn observe(&self, facts: &Facts) -> Evidence {
        if self.may_error {
            match facts.evaluation(self.source) {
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

/// Separate impossibility from an unresolved check. This walk does not
/// read storage and cannot turn a missing fault observation into success.
pub(crate) fn preview(rules: &[Rule], key: &Text, target: &Name, errors: ErrorPolicy) -> Preview {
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
    key: &Text,
    target: &Name,
    facts: &Facts,
    errors: ErrorPolicy,
) -> Decision {
    let mut decision = Decision::Deny;
    for rule in rules {
        if !rule.scope.covers(target) || !rule.selects(key) {
            continue;
        }
        match (rule.effect, rule.observe(facts)) {
            (_, Evidence::Unsatisfied) => {}
            (_, Evidence::Error) if errors == ErrorPolicy::SkipErrors => {}
            (Effect::Forbid, _) => return Decision::Deny,
            (Effect::Permit, Evidence::Satisfied) => decision = Decision::Allow,
            (Effect::Permit, _) => {}
        }
    }
    decision
}
