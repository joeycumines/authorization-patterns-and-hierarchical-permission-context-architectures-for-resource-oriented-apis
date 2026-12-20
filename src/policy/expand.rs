//! One expansion for request enforcement and permission contexts (§3.3).
//! A binding remains one rule: expanding a class or role must not give
//! each of its keys a separate chance to fail evaluation.

use super::{Action, Ceiling, Effect, Grant, ResourceType, Rule, Selection, Selector};
use crate::context::Projection;
use crate::descriptor::Disposition;
use crate::descriptor::geometry::{ceiling_type, lower_camel};
use crate::descriptor::{Binding, Catalog, Key, Method, Permission, Standard, Target};
use crate::server::Caller;
use crate::store::{Assignment, Boundary, Policy, Recipient, Role};
use crate::{Atom, Name, Pattern, Text};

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

    pub(super) fn lookup_key(&self, name: &Text) -> Option<&Key> {
        for key in self.keys() {
            if key.permission.key == *name {
                return Some(key);
            }
        }
        None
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
pub(crate) fn private_below(boundaries: &[Boundary], key: &Text, region: &Pattern) -> bool {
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

fn valid_pattern_token(segment: &Text) -> bool {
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

fn duplicate_variable(pattern: &Pattern, name: &Text, limit: usize) -> bool {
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
                size += value.as_bytes().len();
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

/// `scope` is a prefix-compatible prefix of the pattern's completions.
fn covered_by_pattern(pattern: &Pattern, scope: &Name) -> bool {
    if scope.segments().len() > pattern.atoms.len() {
        return false;
    }
    let mut i = 0;
    while i < scope.segments().len() {
        if let Atom::Literal(value) = &pattern.atoms[i] {
            if *value != scope.segments()[i] {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// `scope` lies strictly below the level pattern's represented names.
fn below_pattern(pattern: &Pattern, scope: &Name) -> bool {
    if scope.segments().len() <= pattern.atoms.len() {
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

fn pattern_matches_name(pattern: &Pattern, name: &Name) -> bool {
    pattern.atoms.len() == name.segments().len() && covered_by_pattern(pattern, name)
}

fn patterns_match_name(patterns: &[Pattern], name: &Name) -> bool {
    for pattern in patterns {
        if pattern_matches_name(pattern, name) {
            return true;
        }
    }
    false
}

fn key_reaches_name(key: &Key, name: &Name) -> bool {
    for pattern in key.patterns.iter() {
        if covered_by_pattern(pattern, name) {
            return true;
        }
    }
    false
}

fn contains_name(names: &[Name], candidate: &Name) -> bool {
    for name in names {
        if name == candidate {
            return true;
        }
    }
    false
}

fn same_name(left: &Name, right: &Name) -> bool {
    left == right
}

fn strict_descendant(parent: &Name, child: &Name) -> bool {
    parent.covers(child) && !same_name(parent, child)
}

fn binding_matches_target(binding: &Binding, target: &Name) -> bool {
    let patterns = binding.target_patterns();
    for pattern in patterns.iter() {
        if pattern_matches_name(pattern, target) {
            return true;
        }
    }
    false
}

fn resource_patterns_match(resource: &crate::descriptor::Resource, scope: &Name) -> bool {
    patterns_match_name(&resource.patterns, scope)
}

fn any_pattern_covers(patterns: &[Pattern], scope: &Name) -> bool {
    for pattern in patterns.iter() {
        if covered_by_pattern(pattern, scope) {
            return true;
        }
    }
    false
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
    let Some(key) = catalog.lookup_key(&boundary.key) else {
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

fn as_written_type_covers(catalog: &Catalog, name: &Text, scope: &Name) -> bool {
    for resource in catalog.resources.iter() {
        if resource.resource_type == *name {
            return as_written_resource_covers(resource, scope);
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

    fn subject_member(&self, subject: &Text, recipient: &Recipient) -> bool {
        match recipient {
            Recipient::Subject(id) => id == subject,
            Recipient::Group(group) => self.group_contains(group, subject),
        }
    }

    fn group_contains(&self, group: &Text, subject: &Text) -> bool {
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
            if parent.scope.is_root() || !catalog.is_resource(&parent.scope) {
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
        let final_rule = is_final(grant);
        Ok(Rule {
            scope: grant.scope.clone(),
            keys,
            effect: grant.effect,
            predicate: grant.predicate.clone(),
            may_error: grant.may_error,
            final_rule,
            hidden: Vec::new(),
            source: origin,
        })
    }

    /// All keys selected by a stored binding, including keys whose binding
    /// domain does not reach the scope. Validation rejects those keys.
    fn selected_keys(&self, catalog: &Catalog, grant: &Grant) -> Vec<Text> {
        let mut keys = Vec::new();
        for key in catalog.keys() {
            if self.matches(grant, &key.permission) {
                keys.push(key.permission.key.clone());
            }
        }
        keys
    }

    fn keys_valid_for_scope(&self, catalog: &Catalog, grant: &Grant, scope: &Name) -> bool {
        for name in self.selected_keys(catalog, grant).iter() {
            if let Some(key) = catalog.lookup_key(name) {
                if !key_reaches_name(key, scope) {
                    return false;
                }
            }
        }
        true
    }

    /// A caller can always name the scope of a permit they hold directly. A
    /// group permit shows its scope only to members who can see it otherwise.
    fn direct_visibility(&self, subject: &Text, scope: &Name) -> bool {
        for assignment in self.bindings.iter() {
            let grant = &assignment.grant;
            if let Recipient::Subject(id) = &assignment.recipient
                && id == subject
                && names_own_scope(grant, true)
                && !grant.private
                && same_name(&grant.scope, scope)
            {
                return true;
            }
        }
        false
    }

    fn declared_visible(&self, subject: &Text, scope: &Name) -> bool {
        for entry in self.visible_parents.iter() {
            if entry.subject == *subject && same_name(&entry.scope, scope) {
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
            if resource_patterns_match(resource, scope) {
                return true;
            }
        }
        false
    }
    fn is_collection_prefix(catalog: &Catalog, scope: &Name) -> bool {
        if scope.is_root() || scope.segments().len() % 2 == 0 {
            return false;
        }
        for resource in catalog.resources.iter() {
            if any_pattern_covers(&resource.patterns, scope) {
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

    fn is_private_rule_for_key(&self, key: &Text, scope: &Name, explicit_private: bool) -> bool {
        crate::store::is_private_rule(self, key, scope, explicit_private)
    }

    fn private_capable(&self, key: &Text, scope: &Name) -> bool {
        for boundary in self.boundaries.iter() {
            if boundary.key == *key && covered_by_pattern(&boundary.level, scope) {
                return true;
            }
        }
        false
    }

    fn below_boundary(&self, key: &Text, scope: &Name) -> bool {
        for boundary in self.boundaries.iter() {
            if boundary.key == *key && below_pattern(&boundary.level, scope) {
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
        if self.is_private_rule_for_key(&key.permission.key, &grant.scope, false) {
            return false;
        }
        if !matches!(self.permitted(grant, key, &Ceiling::Unrestricted), Ok(true)) {
            return false;
        }
        match &assignment.recipient {
            Recipient::Subject(_) => true,
            Recipient::Group(_) => {
                strict_descendant(&grant.scope, candidate)
                    && contains_name(visible_prefixes, &grant.scope)
            }
        }
    }

    fn requirement_readable(
        &self,
        subject: &Text,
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
        subject: &Text,
        candidate: &Name,
        method: &Method,
        visible_prefixes: &[Name],
    ) -> bool {
        let mut proved = false;
        for requirement in method.requirements.iter() {
            if requirement.condition.is_some() {
                continue;
            }
            let Some(key) = catalog.lookup_key(&requirement.permission.key) else {
                return false;
            };
            let target = Self::read_target(requirement, candidate);
            if !binding_matches_target(&requirement.binding, &target) {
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
        subject: &Text,
        candidate: &Name,
        resource_type: &Text,
        operation: Standard,
        visible_prefixes: &[Name],
    ) -> bool {
        for method in catalog.methods() {
            let Some(address) = &method.address else {
                continue;
            };
            if address.operation != operation || address.resource_type != *resource_type {
                continue;
            }
            if !matches!(method.disposition, Disposition::Requirements) {
                continue;
            }
            if method.item_filter.is_some() || method.batch.is_some() {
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
        subject: &Text,
        candidate: &Name,
        resource_type: &Text,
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
        subject: &Text,
        candidate: &Name,
        visible_prefixes: &[Name],
    ) -> bool {
        for resource in catalog.resources.iter() {
            if resource_patterns_match(resource, candidate)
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
        subject: &Text,
        scope: &Name,
        visible_prefixes: &[Name],
    ) -> bool {
        if self.direct_visibility(subject, scope) {
            return true;
        }
        if self.declared_visible(subject, scope) {
            return true;
        }
        if !scope.is_root() && !catalog.is_resource(scope) {
            if Self::is_collection_prefix(catalog, scope) {
                return contains_name(visible_prefixes, &scope.parent());
            }
            return false;
        }
        if Self::local_parent(catalog, scope) {
            return false;
        }
        self.observed_read(catalog, subject, scope, visible_prefixes)
    }

    fn visible_prefixes(&self, catalog: &Catalog, subject: &Text, scope: &Name) -> Vec<Name> {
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

    fn is_visible(&self, catalog: &Catalog, subject: &Text, scope: &Name) -> bool {
        if scope.is_root() {
            return true;
        }
        let visible = self.visible_prefixes(catalog, subject, scope);
        contains_name(&visible, scope)
    }

    /// Whether this rule must be hidden from its subject: it is declared
    /// private, crosses a boundary, or sits where the subject may not look.
    fn is_private_for_subject_and_key(
        &self,
        catalog: &Catalog,
        subject: &Text,
        grant: &Grant,
        held_directly: bool,
        key: &Text,
    ) -> bool {
        if self.is_private_rule_for_key(key, &grant.scope, grant.private) {
            return true;
        }
        !names_own_scope(grant, held_directly) && !self.is_visible(catalog, subject, &grant.scope)
    }

    fn any_group_member_unnameable(&self, catalog: &Catalog, group: &Text, scope: &Name) -> bool {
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
    ) -> Checked<()> {
        let grant = &assignment.grant;
        if !self.keys_valid_for_scope(catalog, grant, &grant.scope) {
            return Err(PolicyError::InvalidScope);
        }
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
        self.check_grant_privacy(catalog, grant, unnameable, direct_mode)
    }

    /// A private rule sits at or above a declared boundary of each key it
    /// selects, and is unconditional and error-free. So does a rule its
    /// subject cannot name, even one that is unnameable only because it
    /// forbids the subject's own read (§3.6).
    fn check_grant_privacy(
        &self,
        catalog: &Catalog,
        grant: &Grant,
        unnameable: bool,
        direct_mode: bool,
    ) -> Checked<()> {
        let conditional = grant.predicate.is_some() || grant.may_error;
        for key in self.selected_keys(catalog, grant).iter() {
            if !grant.private && !self.below_boundary(key, &grant.scope) && !unnameable {
                continue;
            }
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
    policy.expand(catalog, &assignment.grant, &Ceiling::Unrestricted, 0)?;
    if policy.as_written_forbids_scope(catalog, &assignment.grant.scope) {
        return Err(PolicyError::InvalidScope);
    }
    policy.check_assignment_privacy(catalog, assignment, direct)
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
    if direct && (grant.effect == Effect::Forbid || grant.predicate.is_some() || grant.may_error) {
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
    policy.validate_boundaries(catalog)?;
    policy.validate_visible_parents(catalog)?;
    policy.validate_memberships()?;
    policy.validate_as_written(catalog)?;
    let direct = matches!(mode, Projection::Direct);
    for assignment in policy.bindings.iter() {
        check_assignment(catalog, policy, assignment, direct)?;
    }
    Ok(())
}

/// A caller can always name the scope of a permit they hold directly.
fn names_own_scope(grant: &Grant, held_directly: bool) -> bool {
    held_directly && grant.effect == Effect::Permit
}

/// Only an unconditional, error-free rule can settle a request by itself.
fn is_final(grant: &Grant) -> bool {
    grant.final_rule && grant.predicate.is_none() && !grant.may_error
}

/// The keys of a rule that its subject may not learn it applies to.
fn hidden_keys(
    catalog: &Catalog,
    policy: &Policy,
    caller: &Caller,
    grant: &Grant,
    held_directly: bool,
    keys: &[Text],
) -> Vec<Text> {
    let mut hidden = Vec::new();
    for key in keys {
        if policy.is_private_for_subject_and_key(
            catalog,
            &caller.principal,
            grant,
            held_directly,
            key,
        ) {
            hidden.push(key.clone());
        }
    }
    hidden
}

fn assigned(catalog: &Catalog, policy: &Policy, caller: &Caller) -> Checked<Vec<Rule>> {
    let mut rules = Vec::new();
    for assignment in policy.bindings.iter() {
        if policy.member(&assignment.recipient, &caller.principal) {
            let mut rule =
                policy.expand(catalog, &assignment.grant, &caller.credential, rules.len())?;
            let direct = matches!(assignment.recipient, Recipient::Subject(_));
            rule.hidden = hidden_keys(
                catalog,
                policy,
                caller,
                &assignment.grant,
                direct,
                &rule.keys,
            );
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
    let direct = matches!(mode, Projection::Direct);
    let mut rules = assigned(catalog, policy, caller)?;
    for grant in caller.grants.iter() {
        if direct && grant.private {
            return Err(PolicyError::InvalidPrivacy);
        }
        check_grant(catalog, policy, grant, direct, false)?;
        if grant.private
            && grant.effect == Effect::Permit
            && !policy.is_visible(catalog, &caller.principal, &grant.scope)
        {
            return Err(PolicyError::InvalidPrivacy);
        }
        // This grant came with the request, not from a policy write, so one its
        // subject cannot name is withheld from contexts instead (§3.6).
        policy.check_grant_privacy(catalog, grant, false, direct)?;
        let mut rule = policy.expand(catalog, grant, &caller.credential, rules.len())?;
        rule.hidden = hidden_keys(catalog, policy, caller, grant, true, &rule.keys);
        rules.push(rule);
    }
    Ok(rules)
}
