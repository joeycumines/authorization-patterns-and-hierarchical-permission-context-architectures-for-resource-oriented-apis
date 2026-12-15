//! One expansion for request enforcement and permission contexts (§3.3).
//! A binding remains one rule: expanding a class or role must not give
//! each of its keys a separate chance to fail evaluation.

use super::{Action, Ceiling, Effect, Grant, ResourceType, Rule, Selection, Selector};
use crate::context::Projection;
use crate::descriptor::geometry::{ceiling_type, lower_camel};
use crate::descriptor::{Catalog, Key, Permission};
use crate::server::Caller;
use crate::store::{Policy, Recipient, Role};
use crate::{Name, Text};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyError {
    MissingHandler,
    Capacity,
    InvalidSubject,
    InvalidRole,
    InvalidScope,
    InvalidResourceType,
    InvalidOperation,
    EmptySelection,
    InvalidPredicate,
    BroaderThanCeiling,
    NotAdditive,
    InvalidPrivacy,
}

type Checked<T> = Result<T, PolicyError>;

impl Ceiling {
    /// Validate before intersection, even when no granted key would survive.
    pub fn validate(&self) -> Result<(), PolicyError> {
        if let Self::Restricted(limits) = self {
            for limit in limits.iter() {
                if let ResourceType::Exact(name) = &limit.resource
                    && !ceiling_type(name)
                {
                    return Err(PolicyError::InvalidResourceType);
                }
            }
        }
        Ok(())
    }
}

impl Catalog {
    fn resource_type(&self, value: &ResourceType) -> Checked<()> {
        let ResourceType::Exact(name) = value else {
            return Ok(());
        };
        if let Some(service) = &self.service {
            if service.join("/", &Text::from("service")) == *name {
                return Ok(());
            }
        }
        for resource in self.resources.iter() {
            if resource.resource_type == *name {
                return Ok(());
            }
        }
        Err(PolicyError::InvalidResourceType)
    }

    fn scope(&self, name: &Name) -> Checked<()> {
        if name.is_root() || self.is_resource(name) {
            Ok(())
        } else {
            Err(PolicyError::InvalidScope)
        }
    }

    fn declares(&self, selector: &Selector) -> bool {
        for key in self.keys() {
            if selector.selects(&key.permission, Effect::Permit) {
                return true;
            }
        }
        false
    }

    pub(super) fn selector(&self, selector: &Selector, authoring: bool) -> Checked<()> {
        self.resource_type(&selector.resource)?;
        // A retired operation is an authoring error, but an older deployment
        // may still see it during rollout. It expands to no local keys.
        if let Action::Operation(name) = &selector.action
            && (!lower_camel(name) || (authoring && !self.declares(selector)))
        {
            return Err(PolicyError::InvalidOperation);
        }
        Ok(())
    }

    /// Check an authored selector list before a role or claim mapping ships.
    /// Unlike runtime expansion this rejects undeclared operation names.
    pub fn validate_selectors(&self, selectors: &[Selector]) -> Result<(), PolicyError> {
        self.selectors(selectors, true)
    }

    pub(super) fn selectors(&self, selectors: &[Selector], authoring: bool) -> Checked<()> {
        if selectors.is_empty() {
            return Err(PolicyError::EmptySelection);
        }
        for selector in selectors {
            self.selector(selector, authoring)?;
        }
        Ok(())
    }
}

pub(super) fn selects(selectors: &[Selector], permission: &Permission, effect: Effect) -> bool {
    for selector in selectors {
        if selector.selects(permission, effect) {
            return true;
        }
    }
    false
}

impl Policy {
    fn role(&self, name: &Text) -> Option<&Role> {
        for role in self.roles.iter() {
            if role.name == *name {
                return Some(role);
            }
        }
        None
    }

    fn member(&self, recipient: &Recipient, principal: &Text) -> bool {
        let Recipient::Group(group) = recipient else {
            return matches!(recipient, Recipient::Subject(id) if id == principal);
        };
        for membership in self.memberships.iter() {
            if membership.group == *group && membership.subject == *principal {
                return true;
            }
        }
        false
    }

    fn validate_roles(&self, catalog: &Catalog) -> Checked<()> {
        let mut seen = Vec::new();
        for role in self.roles.iter() {
            if role.name.is_empty() || already_named(&seen, &role.name) {
                return Err(PolicyError::InvalidRole);
            }
            catalog.validate_selectors(&role.selectors)?;
            seen.push(role.name.clone());
        }
        Ok(())
    }

    fn validate_sites(&self, catalog: &Catalog) -> Checked<()> {
        for site in self.ceilings.iter() {
            catalog.scope(&site.scope)?;
            site.ceiling.validate()?;
        }
        Ok(())
    }

    fn validate_names(&self, names: &[Text]) -> Checked<()> {
        if names.is_empty() {
            return Err(PolicyError::EmptySelection);
        }
        for name in names {
            if self.role(name).is_none() {
                return Err(PolicyError::InvalidRole);
            }
        }
        Ok(())
    }

    fn roles_select(&self, names: &[Text], permission: &Permission, effect: Effect) -> bool {
        for name in names {
            if let Some(role) = self.role(name) {
                if selects(&role.selectors, permission, effect) {
                    return true;
                }
            }
        }
        false
    }

    fn matches(&self, grant: &Grant, permission: &Permission) -> bool {
        match &grant.selection {
            Selection::Selectors(list) => selects(list, permission, grant.effect),
            Selection::Roles(names) => self.roles_select(names, permission, grant.effect),
        }
    }

    fn permitted(&self, grant: &Grant, key: &Key, credential: &Ceiling) -> Checked<bool> {
        let permission = &key.permission;
        if grant.effect == Effect::Forbid {
            return Ok(true);
        }
        if !credential.permits(permission) || !grant.ceiling.permits(permission) {
            return Ok(false);
        }
        // Apply every ancestor limit first. Only a surviving key can
        // conflict with a narrower site, regardless of declaration order.
        if !self.survives(&grant.scope, permission) {
            return Ok(false);
        }
        for site in self.ceilings.iter() {
            if grant.scope.covers(&site.scope)
                && !site.ceiling.permits(permission)
                && key.reaches(&site.scope)
            {
                return Err(PolicyError::BroaderThanCeiling);
            }
        }
        Ok(true)
    }

    fn survives(&self, scope: &Name, permission: &Permission) -> bool {
        for site in self.ceilings.iter() {
            if site.scope.covers(scope) && !site.ceiling.permits(permission) {
                return false;
            }
        }
        true
    }

    fn expand(
        &self,
        catalog: &Catalog,
        grant: &Grant,
        credential: &Ceiling,
        origin: usize,
    ) -> Checked<Rule> {
        let mut keys = Vec::new();
        for key in catalog.keys() {
            if key.reaches(&grant.scope)
                && self.matches(grant, &key.permission)
                && self.permitted(grant, key, credential)?
            {
                keys.push(key.permission.key.clone());
            }
        }
        Ok(Rule {
            scope: grant.scope.clone(),
            keys,
            effect: grant.effect,
            predicate: grant.predicate.clone(),
            may_error: grant.may_error,
            final_rule: grant.final_rule && grant.predicate.is_none() && !grant.may_error,
            private: grant.private,
            source: origin,
        })
    }
}

pub(super) fn already_named(names: &[Text], candidate: &Text) -> bool {
    for name in names {
        if name == candidate {
            return true;
        }
    }
    false
}

fn check_grant(
    catalog: &Catalog,
    policy: &Policy,
    grant: &Grant,
    direct: bool,
    authoring: bool,
) -> Checked<()> {
    catalog.scope(&grant.scope)?;
    grant.ceiling.validate()?;
    match &grant.selection {
        Selection::Selectors(selectors) => catalog.selectors(selectors, authoring)?,
        Selection::Roles(names) => policy.validate_names(names)?,
    }
    if direct
        && (grant.effect == Effect::Forbid
            || grant.predicate.is_some()
            || grant.may_error
            || grant.private)
    {
        return Err(PolicyError::NotAdditive);
    }
    if let Some(predicate) = &grant.predicate {
        if predicate.is_empty() {
            return Err(PolicyError::InvalidPredicate);
        }
    }
    Ok(())
}

pub(crate) fn validate(catalog: &Catalog, policy: &Policy, mode: &Projection) -> Checked<()> {
    if policy.bindings.len() > 262_144 {
        return Err(PolicyError::Capacity);
    }
    policy.validate_roles(catalog)?;
    policy.validate_sites(catalog)?;
    let direct = matches!(mode, Projection::Direct);
    for assignment in policy.bindings.iter() {
        let recipient = match &assignment.recipient {
            Recipient::Subject(id) | Recipient::Group(id) => id,
        };
        if recipient.is_empty() {
            return Err(PolicyError::InvalidSubject);
        }
        check_grant(catalog, policy, &assignment.grant, direct, true)?;
        policy.expand(catalog, &assignment.grant, &Ceiling::Unrestricted, 0)?;
    }
    Ok(())
}

fn assigned(catalog: &Catalog, policy: &Policy, caller: &Caller) -> Checked<Vec<Rule>> {
    let mut rules = Vec::new();
    for assignment in policy.bindings.iter() {
        if policy.member(&assignment.recipient, &caller.principal) {
            let rule =
                policy.expand(catalog, &assignment.grant, &caller.credential, rules.len())?;
            rules.push(rule);
        }
    }
    Ok(rules)
}

pub(crate) fn effective_grants(
    catalog: &Catalog,
    policy: &Policy,
    caller: &Caller,
    mode: &Projection,
) -> Checked<Vec<Rule>> {
    if caller.principal.is_empty() || caller.subject_context.is_empty() {
        return Err(PolicyError::InvalidSubject);
    }
    caller.credential.validate()?;
    // The server owns a validated policy. Dynamic grants still need their
    // own validation, even when attenuation will remove every selected key.
    let direct = matches!(mode, Projection::Direct);
    let mut rules = assigned(catalog, policy, caller)?;
    for grant in caller.grants.iter() {
        check_grant(catalog, policy, grant, direct, false)?;
        let rule = policy.expand(catalog, grant, &caller.credential, rules.len())?;
        rules.push(rule);
    }
    Ok(rules)
}
