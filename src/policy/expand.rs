//! One expansion for request enforcement and permission contexts (§3.3).
//! A binding remains one rule: expanding a class or role must not give
//! each of its keys a separate chance to fail evaluation.

use super::{
    Action, Ceiling, Effect, Grant, ResourceType, Rule, ScopedCeiling, Selection, Selector,
};
use super::{Assignment, Boundary, Policy, Recipient, Role};
use crate::descriptor::geometry::{ceiling_type, lower_camel};
use crate::descriptor::{Catalog, Key, Method, Permission, Standard, Target};
use crate::{Atom, Name, Pattern};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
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

impl core::fmt::Display for PolicyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::MissingHandler => "a required policy, predicate or RPC handler is missing",
            Self::Capacity => "policy size or revision limit reached",
            Self::InvalidSubject => "empty principal, group or subject context",
            Self::InvalidRole => "empty, duplicate or unresolved role",
            Self::InvalidScope => "grant site is outside the permitted resource hierarchy",
            Self::InvalidResourceType => "invalid resource type",
            Self::InvalidOperation => "invalid or undeclared operation",
            Self::EmptySelection => "empty role or selector list",
            Self::InvalidPredicate => "empty predicate",
            Self::BroaderThanCeiling => "a permit crosses a narrower descendant ceiling",
            Self::NotAdditive => {
                "direct projection takes only unconditional error-free permits and no boundary"
            }
            Self::InvalidPrivacy => "private rule violates the disclosure policy",
        })
    }
}

impl core::error::Error for PolicyError {}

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
            if crate::descriptor::service_member(service, "service") == *name {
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

fn atom_overlaps(left: &Atom, right: &Atom) -> bool {
    match (left, right) {
        (Atom::Literal(a), Atom::Literal(b)) => *a == *b,
        _ => true,
    }
}

fn patterns_overlap(left: &Pattern, right: &Pattern) -> bool {
    let mut i = 0;
    while i < left.atoms.len() && i < right.atoms.len() {
        if !atom_overlaps(&left.atoms[i], &right.atoms[i]) {
            return false;
        }
        i += 1;
    }
    true
}
/// Whether the deployment permits private rules for `key` below part of
/// `region`. This reads the declaration and never the rules, so a universal
/// answer withheld here says nothing about whether one exists (§3.6).
pub(crate) fn private_below(boundaries: &[Boundary], key: &String, region: &Pattern) -> bool {
    for boundary in boundaries {
        if boundary.key == *key
            && boundary.level.atoms.len() > region.fixed()
            && patterns_overlap(&boundary.level, region)
        {
            return true;
        }
    }
    false
}

fn valid_pattern_token(segment: &String) -> bool {
    if segment.is_empty() || !crate::name::valid_segment(segment.as_bytes()) {
        return false;
    }
    for &byte in segment.as_bytes() {
        if matches!(byte, b'{' | b'}' | b'*') {
            return false;
        }
    }
    true
}

fn duplicate_variable(pattern: &Pattern, name: &String, limit: usize) -> bool {
    let mut i = 0;
    while i < limit {
        if let Atom::Id(existing) = &pattern.atoms[i] {
            if existing == name {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn valid_resource_pattern(pattern: &Pattern) -> bool {
    let length = pattern.atoms.len();
    if length == 0 || length > 256 {
        return false;
    }
    let mut size = 0usize;
    let mut i = 0;
    while i < length {
        match &pattern.atoms[i] {
            Atom::Literal(value) => {
                if i % 2 != 0 || !valid_pattern_token(value) {
                    return false;
                }
                if i > 0 {
                    size += 1;
                }
                size += value.len();
            }
            Atom::Id(name) => {
                if i % 2 == 0 || !valid_pattern_token(name) {
                    return false;
                }
                if duplicate_variable(pattern, name, i) {
                    return false;
                }
                if i > 0 {
                    size += 1;
                }
                size += 1;
            }
        }
        if size > 65_536 {
            return false;
        }
        i += 1;
    }
    true
}

fn strict_descendant(parent: &Name, child: &Name) -> bool {
    parent.covers(child) && parent != child
}

fn key_patterns_overlap_level(patterns: &[Pattern], level: &Pattern) -> bool {
    for pattern in patterns.iter() {
        if level.atoms.len() <= pattern.atoms.len() && patterns_overlap(level, pattern) {
            return true;
        }
    }
    false
}

fn boundary_level_ok(catalog: &Catalog, boundary: &Boundary) -> bool {
    let Some(key) = catalog.key(&boundary.key) else {
        return false;
    };
    if !valid_resource_pattern(&boundary.level) {
        return false;
    }
    key_patterns_overlap_level(&key.patterns, &boundary.level)
}

fn as_written_pattern_covers(pattern: &Pattern, scope: &Name) -> bool {
    if scope.segments().len() < pattern.atoms.len() {
        return false;
    }
    let mut i = 0;
    while i < pattern.atoms.len() {
        if let Atom::Literal(value) = &pattern.atoms[i] {
            if *value != scope.segments()[i] {
                return false;
            }
        }
        i += 1;
    }
    true
}

fn as_written_resource_covers(resource: &crate::descriptor::Resource, scope: &Name) -> bool {
    for pattern in resource.patterns.iter() {
        if as_written_pattern_covers(pattern, scope) {
            return true;
        }
    }
    false
}

fn as_written_type_covers(catalog: &Catalog, name: &String, scope: &Name) -> bool {
    for resource in catalog.resources.iter() {
        if resource.resource_type == *name {
            return as_written_resource_covers(resource, scope);
        }
    }
    false
}

impl Policy {
    fn role(&self, name: &String) -> Option<&Role> {
        for role in self.roles.iter() {
            if role.name == *name {
                return Some(role);
            }
        }
        None
    }

    fn subject_member(&self, subject: &String, recipient: &Recipient) -> bool {
        match recipient {
            Recipient::Subject(id) => id == subject,
            Recipient::Group(group) => self.group_contains(group, subject),
        }
    }

    fn group_contains(&self, group: &String, subject: &String) -> bool {
        for membership in self.memberships.iter() {
            if membership.group == *group && membership.subject == *subject {
                return true;
            }
        }
        false
    }

    fn validate_roles(&self, catalog: &Catalog) -> Checked<()> {
        let mut seen = Vec::new();
        for role in self.roles.iter() {
            if role.name.is_empty() || seen.contains(&role.name) {
                return Err(PolicyError::InvalidRole);
            }
            catalog.validate_selectors(&role.selectors)?;
            seen.push(role.name.clone());
        }
        Ok(())
    }

    fn validate_boundaries(&self, catalog: &Catalog) -> Checked<()> {
        for boundary in self.boundaries.iter() {
            if !boundary_level_ok(catalog, boundary) {
                return Err(PolicyError::InvalidPrivacy);
            }
        }
        Ok(())
    }

    fn validate_visible_parents(&self, catalog: &Catalog) -> Checked<()> {
        for parent in self.visible_parents.iter() {
            if parent.subject.is_empty() {
                return Err(PolicyError::InvalidSubject);
            }
            if parent.scope.is_root()
                || !catalog.is_resource(&parent.scope)
                || has_served_read(catalog, &parent.scope)
            {
                return Err(PolicyError::InvalidScope);
            }
        }
        Ok(())
    }

    fn validate_memberships(&self) -> Checked<()> {
        for membership in self.memberships.iter() {
            if membership.group.is_empty() || membership.subject.is_empty() {
                return Err(PolicyError::InvalidSubject);
            }
        }
        Ok(())
    }

    fn validate_as_written(&self, catalog: &Catalog) -> Checked<()> {
        for name in self.as_written_types.iter() {
            let mut declared = false;
            for resource in catalog.resources.iter() {
                if resource.resource_type == *name {
                    declared = true;
                }
            }
            if !declared {
                return Err(PolicyError::InvalidResourceType);
            }
        }
        Ok(())
    }

    fn validate_names(&self, names: &[String]) -> Checked<()> {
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

    fn roles_select(&self, names: &[String], permission: &Permission, effect: Effect) -> bool {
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

    fn expand(
        &self,
        catalog: &Catalog,
        grant: &Grant,
        credential: &Ceiling,
        sites: &[ScopedCeiling],
        origin: usize,
    ) -> Checked<Rule> {
        let mut keys = Vec::new();
        for key in catalog.keys() {
            if key.reaches(&grant.scope)
                && self.matches(grant, &key.permission)
                && permitted(grant, key, credential, sites)?
            {
                keys.push(key.permission.key.clone());
            }
        }
        let final_rule = is_final(grant);
        Ok(Rule {
            scope: grant.scope.clone(),
            keys,
            effect: grant.effect,
            predicate: grant.predicate.clone(),
            may_error: grant.may_error,
            final_rule,
            hidden: false,
            source: origin,
        })
    }

    /// Whether a permit leaves its holder a key at or below its scope, once
    /// the stored ceilings have narrowed it. No credential is involved: what a
    /// caller can name is settled when a policy is written (§3.6).
    fn grants_any(&self, catalog: &Catalog, grant: &Grant) -> bool {
        for key in catalog.keys() {
            if key.reaches(&grant.scope)
                && self.matches(grant, &key.permission)
                && matches!(
                    permitted(grant, key, &Ceiling::Unrestricted, &self.ceilings),
                    Ok(true)
                )
            {
                return true;
            }
        }
        false
    }

    /// A caller can name the scope of a permit they hold directly, if it
    /// grants anything there. A group permit shows its scope only to members
    /// who can see it otherwise.
    fn direct_visibility(&self, catalog: &Catalog, subject: &String, scope: &Name) -> bool {
        for assignment in self.bindings.iter() {
            let grant = &assignment.grant;
            if let Recipient::Subject(id) = &assignment.recipient
                && id == subject
                && names_own_scope(grant, true)
                && !grant.private
                && grant.scope == *scope
                && self.grants_any(catalog, grant)
            {
                return true;
            }
        }
        false
    }

    fn declared_visible(&self, subject: &String, scope: &Name) -> bool {
        for entry in self.visible_parents.iter() {
            if entry.subject == *subject && entry.scope == *scope {
                return true;
            }
        }
        false
    }

    fn local_parent(catalog: &Catalog, scope: &Name) -> bool {
        scope.is_root()
            || !catalog.is_resource(scope)
            || !Self::resource_matches_exact(catalog, scope)
    }

    fn resource_matches_exact(catalog: &Catalog, scope: &Name) -> bool {
        for resource in catalog.resources.iter() {
            if crate::domain::in_domain(&resource.patterns, scope) {
                return true;
            }
        }
        false
    }
    fn read_target(requirement: &crate::descriptor::Requirement, scope: &Name) -> Name {
        match &requirement.binding.target {
            Target::Root => Name::root(),
            Target::Parent(_) | Target::ParentOf(_) => scope.parent(),
            Target::Resource(_) => scope.clone(),
        }
    }

    fn private_capable(&self, key: &String, scope: &Name) -> bool {
        for boundary in self.boundaries.iter() {
            if boundary.key == *key && boundary.level.reaches(scope) {
                return true;
            }
        }
        false
    }

    /// Whether one assignment proves a read for visibility. Its permit must
    /// survive every stored ceiling, and a group's must come from a strict
    /// ancestor the subject can already name (§3.6).
    fn proves_read(
        &self,
        assignment: &Assignment,
        key: &Key,
        candidate: &Name,
        visible_prefixes: &[Name],
    ) -> bool {
        let grant = &assignment.grant;
        if grant.private || grant.predicate.is_some() || grant.may_error {
            return false;
        }
        if !matches!(
            permitted(grant, key, &Ceiling::Unrestricted, &self.ceilings),
            Ok(true)
        ) {
            return false;
        }
        match &assignment.recipient {
            Recipient::Subject(_) => true,
            Recipient::Group(_) => {
                strict_descendant(&grant.scope, candidate)
                    && visible_prefixes.contains(&grant.scope)
            }
        }
    }

    fn requirement_readable(
        &self,
        subject: &String,
        candidate: &Name,
        target: &Name,
        key: &Key,
        visible_prefixes: &[Name],
    ) -> bool {
        let mut permit = false;
        for assignment in self.bindings.iter() {
            if !self.subject_member(subject, &assignment.recipient) {
                continue;
            }
            if !assignment.grant.scope.covers(target)
                || !self.matches(&assignment.grant, &key.permission)
            {
                continue;
            }
            if assignment.grant.effect == Effect::Forbid {
                return false;
            }
            if self.proves_read(assignment, key, candidate, visible_prefixes) {
                permit = true;
            }
        }
        permit
    }

    /// Whether the subject can invoke this read without setting a condition.
    fn method_observes_read(
        &self,
        catalog: &Catalog,
        subject: &String,
        candidate: &Name,
        method: &Method,
        visible_prefixes: &[Name],
    ) -> bool {
        let mut proved = false;
        for requirement in method.requirements.iter() {
            if requirement.condition.is_some() {
                continue;
            }
            let Some(key) = catalog.key(&requirement.permission.key) else {
                return false;
            };
            let target = Self::read_target(requirement, candidate);
            if !crate::domain::in_domain(&requirement.binding.target_patterns(), &target) {
                return false;
            }
            if !self.requirement_readable(subject, candidate, &target, key, visible_prefixes) {
                return false;
            }
            proved = true;
        }
        proved
    }

    fn any_read_method_allowed(
        &self,
        catalog: &Catalog,
        subject: &String,
        candidate: &Name,
        resource_type: &String,
        operation: Standard,
        visible_prefixes: &[Name],
    ) -> bool {
        for method in catalog.methods() {
            if !method.observes(resource_type, operation) {
                continue;
            }
            if self.method_observes_read(catalog, subject, candidate, method, visible_prefixes) {
                return true;
            }
        }
        false
    }

    fn type_read_allowed(
        &self,
        catalog: &Catalog,
        subject: &String,
        candidate: &Name,
        resource_type: &String,
        visible_prefixes: &[Name],
    ) -> bool {
        self.any_read_method_allowed(
            catalog,
            subject,
            candidate,
            resource_type,
            Standard::Get,
            visible_prefixes,
        ) || self.any_read_method_allowed(
            catalog,
            subject,
            candidate,
            resource_type,
            Standard::List,
            visible_prefixes,
        )
    }

    fn observed_read(
        &self,
        catalog: &Catalog,
        subject: &String,
        candidate: &Name,
        visible_prefixes: &[Name],
    ) -> bool {
        for resource in catalog.resources.iter() {
            if crate::domain::in_domain(&resource.patterns, candidate)
                && self.type_read_allowed(
                    catalog,
                    subject,
                    candidate,
                    &resource.resource_type,
                    visible_prefixes,
                )
            {
                return true;
            }
        }
        false
    }

    fn visible_step(
        &self,
        catalog: &Catalog,
        subject: &String,
        scope: &Name,
        visible_prefixes: &[Name],
    ) -> bool {
        if self.direct_visibility(catalog, subject, scope) {
            return true;
        }
        if self.declared_visible(subject, scope) {
            return true;
        }
        if !scope.is_root() && !catalog.is_resource(scope) {
            if catalog.is_collection(scope) {
                return visible_prefixes.contains(&scope.parent());
            }
            return false;
        }
        if Self::local_parent(catalog, scope) {
            return false;
        }
        self.observed_read(catalog, subject, scope, visible_prefixes)
    }

    fn visible_prefixes(&self, catalog: &Catalog, subject: &String, scope: &Name) -> Vec<Name> {
        let mut visible = Vec::new();
        visible.push(Name::root());
        let mut depth = 1;
        while depth <= scope.segments().len() {
            let prefix = scope.prefix(depth);
            if self.visible_step(catalog, subject, &prefix, &visible) {
                visible.push(prefix);
            }
            depth += 1;
        }
        visible
    }

    fn is_visible(&self, catalog: &Catalog, subject: &String, scope: &Name) -> bool {
        if scope.is_root() {
            return true;
        }
        let visible = self.visible_prefixes(catalog, subject, scope);
        visible.contains(scope)
    }

    /// Whether this rule must be hidden from its subject: it is declared
    /// private, or sits where the subject may not look.
    fn is_private_for_subject(
        &self,
        catalog: &Catalog,
        subject: &String,
        grant: &Grant,
        held_directly: bool,
    ) -> bool {
        grant.private
            || !names_own_scope(grant, held_directly)
                && !self.is_visible(catalog, subject, &grant.scope)
    }

    fn any_group_member_unnameable(&self, catalog: &Catalog, group: &String, scope: &Name) -> bool {
        for membership in self.memberships.iter() {
            if membership.group == *group && !self.is_visible(catalog, &membership.subject, scope) {
                return true;
            }
        }
        false
    }

    fn check_assignment_privacy(
        &self,
        catalog: &Catalog,
        assignment: &Assignment,
        direct_mode: bool,
        keys: &[String],
    ) -> Checked<()> {
        let grant = &assignment.grant;
        let (visible, direct) = match &assignment.recipient {
            Recipient::Subject(id) => (self.is_visible(catalog, id, &grant.scope), true),
            Recipient::Group(group) => (
                !self.any_group_member_unnameable(catalog, group, &grant.scope),
                false,
            ),
        };
        let unnameable = !visible && !names_own_scope(grant, direct);
        if grant.private && grant.effect == Effect::Permit && direct && !visible {
            return Err(PolicyError::InvalidPrivacy);
        }
        self.check_grant_privacy(keys, grant, unnameable, direct_mode)
    }

    /// A private rule sits at or above a declared boundary of each key it
    /// selects, and is unconditional and error-free. So does a rule its
    /// subject cannot name, even one that is unnameable only because it
    /// forbids the subject's own read (§3.6).
    fn check_grant_privacy(
        &self,
        keys: &[String],
        grant: &Grant,
        unnameable: bool,
        direct_mode: bool,
    ) -> Checked<()> {
        let private = grant.private || unnameable;
        if !private {
            return Ok(());
        }
        let conditional = grant.predicate.is_some() || grant.may_error;
        for key in keys {
            if direct_mode || conditional || !self.private_capable(key, &grant.scope) {
                return Err(PolicyError::InvalidPrivacy);
            }
        }
        Ok(())
    }

    fn as_written_forbids_scope(&self, catalog: &Catalog, scope: &Name) -> bool {
        for name in self.as_written_types.iter() {
            if as_written_type_covers(catalog, name, scope) {
                return true;
            }
        }
        false
    }
}

/// Every site must name a scope of this API, and hold no unknown entry.
fn validate_sites(catalog: &Catalog, sites: &[ScopedCeiling]) -> Checked<()> {
    for site in sites {
        catalog.scope(&site.scope)?;
        site.ceiling.validate()?;
    }
    Ok(())
}

/// Whether no site at or above this scope excludes the permission.
fn survives(sites: &[ScopedCeiling], scope: &Name, permission: &Permission) -> bool {
    for site in sites {
        if site.scope.covers(scope) && !site.ceiling.permits(permission) {
            return false;
        }
    }
    true
}

/// Whether a permit still grants this key under the credential's ceiling, its
/// own, and every site at or above it. A site below it that excludes the key
/// cannot narrow the permit, which is an error (§3.3).
fn permitted(
    grant: &Grant,
    key: &Key,
    credential: &Ceiling,
    sites: &[ScopedCeiling],
) -> Checked<bool> {
    let permission = &key.permission;
    if grant.effect == Effect::Forbid {
        return Ok(true);
    }
    if !credential.permits(permission) || !grant.ceiling.permits(permission) {
        return Ok(false);
    }
    // Apply every ancestor limit first. Only a surviving key can
    // conflict with a narrower site, regardless of declaration order.
    if !survives(sites, &grant.scope, permission) {
        return Ok(false);
    }
    for site in sites {
        if grant.scope.covers(&site.scope)
            && !site.ceiling.permits(permission)
            && key.reaches(&site.scope)
        {
            return Err(PolicyError::BroaderThanCeiling);
        }
    }
    Ok(true)
}

fn check_assignment(
    catalog: &Catalog,
    policy: &Policy,
    assignment: &Assignment,
    direct: bool,
) -> Checked<()> {
    let recipient = match &assignment.recipient {
        Recipient::Subject(id) | Recipient::Group(id) => id,
    };
    if recipient.is_empty() {
        return Err(PolicyError::InvalidSubject);
    }
    if direct && assignment.grant.private {
        return Err(PolicyError::InvalidPrivacy);
    }
    check_grant(catalog, policy, &assignment.grant, direct, true)?;
    // A broad role can also select root-only keys. Only K(g), the keys
    // that can actually bind at or below the site, form materialized rules.
    let rule = policy.expand(
        catalog,
        &assignment.grant,
        &Ceiling::Unrestricted,
        &policy.ceilings,
        0,
    )?;
    policy.check_assignment_privacy(catalog, assignment, direct, &rule.keys)
}

fn check_grant(
    catalog: &Catalog,
    policy: &Policy,
    grant: &Grant,
    direct: bool,
    authoring: bool,
) -> Checked<()> {
    catalog.scope(&grant.scope)?;
    if policy.as_written_forbids_scope(catalog, &grant.scope) {
        return Err(PolicyError::InvalidScope);
    }
    grant.ceiling.validate()?;
    match &grant.selection {
        Selection::Selectors(selectors) => catalog.selectors(selectors, authoring)?,
        Selection::Roles(names) => policy.validate_names(names)?,
    }
    if direct && (grant.effect == Effect::Forbid || grant.predicate.is_some() || grant.may_error) {
        return Err(PolicyError::NotAdditive);
    }
    Ok(())
}

pub(crate) fn validate(catalog: &Catalog, policy: &Policy, direct: bool) -> Checked<()> {
    if policy.bindings.len() > 262_144 {
        return Err(PolicyError::Capacity);
    }
    policy.validate_roles(catalog)?;
    validate_sites(catalog, &policy.ceilings)?;
    // A boundary withholds claims that a direct projection would send (§3.5).
    if direct && !policy.boundaries.is_empty() {
        return Err(PolicyError::NotAdditive);
    }
    policy.validate_boundaries(catalog)?;
    policy.validate_visible_parents(catalog)?;
    policy.validate_memberships()?;
    policy.validate_as_written(catalog)?;
    for assignment in policy.bindings.iter() {
        check_assignment(catalog, policy, assignment, direct)?;
    }
    Ok(())
}

/// Whether the API declares a Get or List of this resource. Its permissions
/// then decide who can name it, and the deployment has no say (§3.6).
fn has_served_read(catalog: &Catalog, scope: &Name) -> bool {
    for method in catalog.methods() {
        if let Some(address) = &method.address
            && (address.operation == Standard::Get || address.operation == Standard::List)
            && names_type(catalog, &address.resource_type, scope)
        {
            return true;
        }
    }
    false
}

fn names_type(catalog: &Catalog, resource_type: &String, scope: &Name) -> bool {
    for resource in catalog.resources.iter() {
        if resource.resource_type == *resource_type
            && crate::domain::in_domain(&resource.patterns, scope)
        {
            return true;
        }
    }
    false
}

/// A permit held directly shows its own scope, where it grants its keys.
fn names_own_scope(grant: &Grant, held_directly: bool) -> bool {
    held_directly && grant.effect == Effect::Permit
}

/// Only an unconditional, error-free rule can settle a request by itself.
fn is_final(grant: &Grant) -> bool {
    grant.effect == Effect::Forbid && grant.predicate.is_none() && !grant.may_error
}

/// Expand a grant for a caller, and tell the operator which permit reaches
/// over a ceiling.
fn expanded(
    catalog: &Catalog,
    policy: &Policy,
    grant: &Grant,
    credential: &Ceiling,
    sites: &[ScopedCeiling],
    origin: usize,
    alerts: &mut Vec<super::Alert>,
) -> Checked<Rule> {
    let result = policy.expand(catalog, grant, credential, sites, origin);
    if let Err(_) = &result {
        for key in catalog.keys() {
            if key.reaches(&grant.scope)
                && policy.matches(grant, &key.permission)
                && let Err(_) = permitted(grant, key, credential, sites)
            {
                alerts.push(super::Alert {
                    kind: super::AlertKind::BroaderThanCeiling,
                    key: key.permission.key.clone(),
                    scope: grant.scope.clone(),
                });
            }
        }
    }
    result
}

fn assigned(
    catalog: &Catalog,
    policy: &Policy,
    principal: &String,
    credential: &Ceiling,
    sites: &[ScopedCeiling],
    alerts: &mut Vec<super::Alert>,
) -> Checked<Vec<Rule>> {
    let mut rules = Vec::new();
    for assignment in policy.bindings.iter() {
        if policy.subject_member(principal, &assignment.recipient) {
            let mut rule = expanded(
                catalog,
                policy,
                &assignment.grant,
                credential,
                sites,
                rules.len(),
                alerts,
            )?;
            let direct = matches!(assignment.recipient, Recipient::Subject(_));
            rule.hidden =
                policy.is_private_for_subject(catalog, principal, &assignment.grant, direct);
            rules.push(rule);
        }
    }
    Ok(rules)
}

pub(crate) fn effective_grants(
    catalog: &Catalog,
    policy: &Policy,
    principal: &String,
    credential: &Ceiling,
    caller_sites: &[ScopedCeiling],
    grants: &[Grant],
    direct: bool,
    alerts: &mut Vec<super::Alert>,
) -> Checked<Vec<Rule>> {
    credential.validate()?;
    validate_sites(catalog, caller_sites)?;
    let mut sites = policy.ceilings.clone();
    for site in caller_sites {
        sites.push(site.clone());
    }
    let mut rules = assigned(catalog, policy, principal, credential, &sites, alerts)?;
    for grant in grants.iter() {
        check_grant(catalog, policy, grant, false, false)?;
        let mut rule = expanded(
            catalog,
            policy,
            grant,
            credential,
            &sites,
            rules.len(),
            alerts,
        )?;
        rule.hidden = policy.is_private_for_subject(catalog, principal, grant, true);
        // Session grants are not durable policy writes. Keep every forbid
        // in the decision, withhold unsafe claims, and report the problem
        // even if a later grant or the request itself causes a refusal.
        report_private(policy, &rule, alerts);
        // A *declared* private grant must still satisfy the deployment
        // guardrails, even if the requested operation never consults it.
        if direct && rule.hidden {
            return Err(PolicyError::InvalidPrivacy);
        }
        if direct
            && (grant.effect == Effect::Forbid || grant.predicate.is_some() || grant.may_error)
        {
            return Err(PolicyError::NotAdditive);
        }
        if grant.private
            && grant.effect == Effect::Permit
            && !policy.is_visible(catalog, principal, &grant.scope)
        {
            return Err(PolicyError::InvalidPrivacy);
        }
        policy.check_grant_privacy(&rule.keys, grant, false, direct)?;
        rules.push(rule);
    }
    Ok(rules)
}

fn report_private(policy: &Policy, rule: &Rule, alerts: &mut Vec<super::Alert>) {
    if !rule.hidden {
        return;
    }
    for key in rule.keys.iter() {
        if rule.may_error || rule.predicate.is_some() || !policy.private_capable(key, &rule.scope) {
            alerts.push(super::Alert {
                kind: super::AlertKind::PrivateRule,
                key: key.clone(),
                scope: rule.scope.clone(),
            });
        }
    }
}
