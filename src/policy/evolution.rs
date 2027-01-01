//! Review descriptor changes against the roles that will actually be deployed.
//! This compares selectors, not a particular principal's scoped assignments.

use super::expand::selects;
use super::{Effect, PolicyError};
use crate::descriptor::{
    Address, Batch, Binding, Catalog, Disposition, Key, Method, MethodEffect, Permission,
    Requirement, Resource, WriteField, Writer, same_texts,
};
use crate::domain::same_patterns;
use crate::policy::Role;
use alloc::string::String;
use alloc::vec::Vec;

/// What a release changes. Nothing here is itself an error. AIP-180 decides
/// what a released API may still change, and people review what roles gain.
pub struct CapabilityDiff {
    /// The logical API name, if it changed.
    pub service: Option<ServiceChange>,
    /// One entry per input role in input order, including unchanged roles.
    pub roles: Vec<RoleChange>,
    /// In-place changes are breaking for hosts that gate consent on effect.
    pub effects: Vec<EffectChange>,
    /// The RPCs served now or before. An unimplemented one is not served, so
    /// implementing it is an addition.
    pub methods: Vec<MethodChange>,
    pub keys: Vec<KeyChange>,
    /// The types that the API has or refers to.
    pub resources: Vec<ResourceChange>,
}

pub struct ServiceChange {
    pub before: Option<String>,
    pub after: Option<String>,
}

pub struct EffectChange {
    pub rpc: String,
    pub before: MethodEffect,
    pub after: MethodEffect,
}

pub struct RoleChange {
    pub role: String,
    /// Keys selected as permits, in the new catalog's declaration order.
    pub gained: Vec<String>,
    /// Keys no longer selected, in the old catalog's declaration order.
    pub lost: Vec<String>,
    /// RPCs of which the role now has every unconditional permission and did
    /// not before. A new RPC can reuse a key that the role already had.
    pub opened: Vec<String>,
    /// RPCs of which it no longer has them, or which are no longer served.
    pub closed: Vec<String>,
    /// All selector errors against the new catalog, not just the first one.
    pub issues: Vec<SelectorIssue>,
}

#[non_exhaustive]
pub enum SelectorIssue {
    EmptySelection,
    Invalid { index: usize, reason: PolicyError },
}

/// What happened to one entry of a catalog.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    Added,
    Removed,
    Edited,
}

pub struct MethodChange {
    pub rpc: String,
    pub change: Change,
    /// What was edited. Empty for an added or removed entry.
    pub parts: Vec<MethodPart>,
}

pub struct KeyChange {
    pub key: String,
    pub change: Change,
    /// What was edited. Empty for an added or removed entry.
    pub parts: Vec<KeyPart>,
}

pub struct ResourceChange {
    pub resource_type: String,
    pub change: Change,
    /// What was edited. Empty for an added or removed entry.
    pub parts: Vec<ResourcePart>,
}

/// A part of how an RPC is authorized. For its effect see
/// [`CapabilityDiff::effects`].
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodPart {
    /// Whether it declares requirements, a policy (and which), or nothing.
    Disposition,
    /// The type of its request, or whether it streams its responses.
    Signature,
    /// The standard method whose shape it has, with its resource, or what an
    /// Update can do: replace the whole resource, or create a missing one.
    Shape,
    /// The keys it needs, and their order. If this changed, the next four
    /// parts are not compared.
    Permissions,
    /// The request fields that name what a permission is checked on.
    Targets,
    /// The names that a permission can be checked on.
    Patterns,
    /// The request fields that turn a permission on.
    Conditions,
    /// The ID variables that accept a wildcard.
    Wildcards,
    /// The permission that a search checks on each result.
    ItemFilter,
    /// Its items, the parent and the fields they share, the wildcards that the
    /// parent accepts, or whether items can fail separately.
    Batch,
    /// The fields that it can write, where any of them has a guard, or those
    /// guards.
    Guards,
}

#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyPart {
    ResourceType,
    Class,
    /// `explicit_grant_only`: whether class selectors leave the key out.
    ExplicitGrantOnly,
    Patterns,
}

#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourcePart {
    Plural,
    Patterns,
}

impl Catalog {
    /// Check an authored role and list the selected permit keys before
    /// applying any grant-site restrictions.
    pub fn expand_role(&self, role: &Role) -> Result<Vec<String>, PolicyError> {
        if role.name.is_empty() {
            return Err(PolicyError::InvalidRole);
        }
        self.validate_selectors(&role.selectors)?;
        Ok(self.role_keys(role))
    }

    /// Compare this proposed release with the deployed catalog (§3.7), or
    /// with nothing before the first one.
    /// Retiring a type makes the whole role unusable. Retiring an operation
    /// leaves other selectors effective but still requires a policy review.
    pub fn capability_diff(&self, previous: Option<&Self>, roles: &[Role]) -> CapabilityDiff {
        CapabilityDiff {
            service: service_change(previous, self),
            roles: role_changes(previous, self, roles),
            effects: effect_changes(methods(previous), &self.methods),
            methods: method_changes(methods(previous), &self.methods),
            keys: key_changes(keys(previous), &self.keys),
            resources: resource_changes(resources(previous), &self.resources),
        }
    }

    fn role_keys(&self, role: &Role) -> Vec<String> {
        let mut keys = Vec::new();
        if let Err(_) = self.selectors(&role.selectors, false) {
            return keys;
        }
        for key in self.keys() {
            if selects(&role.selectors, &key.permission, Effect::Permit) {
                keys.push(key.permission.key.clone());
            }
        }
        keys
    }

    fn issues(&self, role: &Role) -> Vec<SelectorIssue> {
        let mut issues = Vec::new();
        if role.selectors.is_empty() {
            issues.push(SelectorIssue::EmptySelection);
        }
        let mut index = 0;
        for selector in role.selectors.iter() {
            if let Err(reason) = self.selector(selector, true) {
                issues.push(SelectorIssue::Invalid { index, reason });
            }
            index += 1;
        }
        issues
    }
}

fn methods(catalog: Option<&Catalog>) -> &[Method] {
    match catalog {
        Some(catalog) => &catalog.methods,
        None => &[],
    }
}

fn keys(catalog: Option<&Catalog>) -> &[Key] {
    match catalog {
        Some(catalog) => &catalog.keys,
        None => &[],
    }
}

fn resources(catalog: Option<&Catalog>) -> &[Resource] {
    match catalog {
        Some(catalog) => &catalog.resources,
        None => &[],
    }
}

pub(super) fn same_text(left: &Option<String>, right: &Option<String>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => *left == *right,
        (None, None) => true,
        _ => false,
    }
}

fn service_change(previous: Option<&Catalog>, next: &Catalog) -> Option<ServiceChange> {
    let before = match previous {
        Some(previous) => previous.service.clone(),
        None => None,
    };
    if same_text(&before, &next.service) {
        return None;
    }
    Some(ServiceChange {
        before,
        after: next.service.clone(),
    })
}

fn role_changes(previous: Option<&Catalog>, next: &Catalog, roles: &[Role]) -> Vec<RoleChange> {
    let mut changes = Vec::new();
    for role in roles {
        let before = match previous {
            Some(previous) => previous.role_keys(role),
            None => Vec::new(),
        };
        let after = next.role_keys(role);
        let open = open(methods(previous), &before);
        let opens = self::open(&next.methods, &after);
        changes.push(RoleChange {
            role: role.name.clone(),
            gained: difference(&after, &before),
            lost: difference(&before, &after),
            opened: difference(&opens, &open),
            closed: difference(&open, &opens),
            issues: next.issues(role),
        });
    }
    changes
}

/// The served RPCs whose unconditional permissions are all among `keys`.
fn open(methods: &[Method], keys: &[String]) -> Vec<String> {
    let mut open = Vec::new();
    for method in methods {
        if matches!(method.disposition, Disposition::Requirements)
            && holds(&method.requirements, keys)
        {
            open.push(method.rpc.clone());
        }
    }
    open
}

fn holds(requirements: &[Requirement], keys: &[String]) -> bool {
    for requirement in requirements {
        if requirement.condition.is_none() && !keys.contains(&requirement.permission.key) {
            return false;
        }
    }
    true
}

fn difference(left: &[String], right: &[String]) -> Vec<String> {
    let mut keys = Vec::new();
    for key in left {
        if !right.contains(key) {
            keys.push(key.clone());
        }
    }
    keys
}

/// The method of this name, if it is served.
fn served<'a>(methods: &'a [Method], rpc: &str) -> Option<&'a Method> {
    for method in methods {
        if method.rpc == *rpc && !matches!(method.disposition, Disposition::Unimplemented) {
            return Some(method);
        }
    }
    None
}

fn effect_changes(before: &[Method], after: &[Method]) -> Vec<EffectChange> {
    let mut changes = Vec::new();
    for old in before {
        if matches!(old.disposition, Disposition::Unimplemented) {
            continue;
        }
        if let Some(new) = served(after, &old.rpc)
            && old.effect != new.effect
        {
            changes.push(EffectChange {
                rpc: old.rpc.clone(),
                before: old.effect,
                after: new.effect,
            });
        }
    }
    changes
}

fn method_changes(before: &[Method], after: &[Method]) -> Vec<MethodChange> {
    let mut changes = Vec::new();
    for old in before {
        if !matches!(old.disposition, Disposition::Unimplemented)
            && let Some(change) = method_change(old, after)
        {
            changes.push(change);
        }
    }
    for new in after {
        if !matches!(new.disposition, Disposition::Unimplemented)
            && served(before, &new.rpc).is_none()
        {
            changes.push(MethodChange {
                rpc: new.rpc.clone(),
                change: Change::Added,
                parts: Vec::new(),
            });
        }
    }
    changes
}

fn method_change(old: &Method, after: &[Method]) -> Option<MethodChange> {
    let Some(new) = served(after, &old.rpc) else {
        return Some(MethodChange {
            rpc: old.rpc.clone(),
            change: Change::Removed,
            parts: Vec::new(),
        });
    };
    let parts = method_parts(old, new);
    if parts.is_empty() {
        return None;
    }
    Some(MethodChange {
        rpc: old.rpc.clone(),
        change: Change::Edited,
        parts,
    })
}

fn method_parts(old: &Method, new: &Method) -> Vec<MethodPart> {
    let mut parts = Vec::new();
    if !same_disposition(&old.disposition, &new.disposition) {
        parts.push(MethodPart::Disposition);
    }
    if old.input != new.input || old.server_streaming != new.server_streaming {
        parts.push(MethodPart::Signature);
    }
    if !same_address(&old.address, &new.address) || !same_writer(&old.writer, &new.writer) {
        parts.push(MethodPart::Shape);
    }
    if same_keys(&old.requirements, &new.requirements) {
        requirement_parts(&old.requirements, &new.requirements, &mut parts);
    } else {
        parts.push(MethodPart::Permissions);
    }
    if !same_filter(&old.item_filter, &new.item_filter) {
        parts.push(MethodPart::ItemFilter);
    }
    if !same_batch(&old.batch, &new.batch) {
        parts.push(MethodPart::Batch);
    }
    if !same_guards(&old.writer, &new.writer) {
        parts.push(MethodPart::Guards);
    }
    parts
}

fn same_disposition(old: &Disposition, new: &Disposition) -> bool {
    match (old, new) {
        (Disposition::HandlerPolicy(old), Disposition::HandlerPolicy(new)) => *old == *new,
        (Disposition::Requirements, Disposition::Requirements)
        | (Disposition::Unimplemented, Disposition::Unimplemented)
        | (Disposition::Undeclared, Disposition::Undeclared) => true,
        _ => false,
    }
}

fn same_address(old: &Option<Address>, new: &Option<Address>) -> bool {
    match (old, new) {
        (Some(old), Some(new)) => {
            old.operation == new.operation
                && old.resource_type == new.resource_type
                && old.binding.target.is_same(&new.binding.target)
        }
        (None, None) => true,
        _ => false,
    }
}

fn same_writer(old: &Option<Writer>, new: &Option<Writer>) -> bool {
    match (old, new) {
        (Some(old), Some(new)) => {
            old.operation == new.operation
                && old.upsert_declared == new.upsert_declared
                && old.body == new.body
        }
        (None, None) => true,
        _ => false,
    }
}

fn same_keys(old: &[Requirement], new: &[Requirement]) -> bool {
    if old.len() != new.len() {
        return false;
    }
    let mut i = 0;
    while i < old.len() {
        if old[i].permission.key != new[i].permission.key {
            return false;
        }
        i += 1;
    }
    true
}

/// Compare two lists of requirements that need the same keys.
fn requirement_parts(old: &[Requirement], new: &[Requirement], parts: &mut Vec<MethodPart>) {
    if !same_requirements(old, new, MethodPart::Targets) {
        parts.push(MethodPart::Targets);
    }
    if !same_requirements(old, new, MethodPart::Patterns) {
        parts.push(MethodPart::Patterns);
    }
    if !same_requirements(old, new, MethodPart::Conditions) {
        parts.push(MethodPart::Conditions);
    }
    if !same_requirements(old, new, MethodPart::Wildcards) {
        parts.push(MethodPart::Wildcards);
    }
}

fn same_requirements(old: &[Requirement], new: &[Requirement], part: MethodPart) -> bool {
    let mut i = 0;
    while i < old.len() && i < new.len() {
        if !same_requirement(&old[i], &new[i], part) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_requirement(old: &Requirement, new: &Requirement, part: MethodPart) -> bool {
    let (was, is) = (&old.binding, &new.binding);
    match part {
        MethodPart::Targets => was.target.is_same(&is.target) && was.per_item == is.per_item,
        MethodPart::Patterns => same_patterns(&was.patterns, &is.patterns),
        MethodPart::Conditions => same_text(&old.condition, &new.condition),
        _ => same_texts(&was.wildcard_variables, &is.wildcard_variables),
    }
}

fn same_filter(old: &Option<Permission>, new: &Option<Permission>) -> bool {
    match (old, new) {
        (Some(old), Some(new)) => old.key == new.key,
        (None, None) => true,
        _ => false,
    }
}

fn same_batch(old: &Option<Batch>, new: &Option<Batch>) -> bool {
    match (old, new) {
        (Some(old), Some(new)) => {
            old.items == new.items
                && same_texts(&old.hoisted, &new.hoisted)
                && old.partial == new.partial
                && same_parent(&old.parent, &new.parent)
                && same_text(&old.item_id, &new.item_id)
        }
        (None, None) => true,
        _ => false,
    }
}

fn same_parent(old: &Option<Binding>, new: &Option<Binding>) -> bool {
    match (old, new) {
        (Some(old), Some(new)) => {
            old.target.is_same(&new.target)
                && same_patterns(&old.patterns, &new.patterns)
                && same_texts(&old.wildcard_variables, &new.wildcard_variables)
        }
        (None, None) => true,
        _ => false,
    }
}

fn is_guarded(writer: &Option<Writer>) -> bool {
    match writer {
        Some(writer) => !writer.shape.guards().is_empty(),
        None => false,
    }
}

/// Every other field that a guarded writer writes decides which guards a mask
/// needs. Without a guard none of them matter.
fn same_guards(old: &Option<Writer>, new: &Option<Writer>) -> bool {
    let before = is_guarded(old);
    let after = is_guarded(new);
    match (old, new) {
        (Some(old), Some(new)) if before || after => {
            same_shape(&old.shape.messages, &new.shape.messages)
        }
        _ => before == after,
    }
}

fn same_shape(old: &[Vec<WriteField>], new: &[Vec<WriteField>]) -> bool {
    if old.len() != new.len() {
        return false;
    }
    let mut i = 0;
    while i < old.len() {
        if !same_fields(&old[i], &new[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_child(old: Option<usize>, new: Option<usize>) -> bool {
    match (old, new) {
        (Some(old), Some(new)) => old == new,
        (None, None) => true,
        _ => false,
    }
}

fn same_fields(old: &[WriteField], new: &[WriteField]) -> bool {
    if old.len() != new.len() {
        return false;
    }
    let mut i = 0;
    while i < old.len() {
        let (was, is) = (&old[i], &new[i]);
        if was.name != is.name
            || !same_child(was.child, is.child)
            || was.collection != is.collection
            || was.excluded != is.excluded
            || !same_text(&was.oneof, &is.oneof)
            || !same_filter(&was.guard, &is.guard)
        {
            return false;
        }
        i += 1;
    }
    true
}

fn find_key<'a>(keys: &'a [Key], id: &str) -> Option<&'a Key> {
    for key in keys {
        if key.permission.key == *id {
            return Some(key);
        }
    }
    None
}

fn key_changes(before: &[Key], after: &[Key]) -> Vec<KeyChange> {
    let mut changes = Vec::new();
    for old in before {
        if let Some(change) = key_change(old, after) {
            changes.push(change);
        }
    }
    for new in after {
        if find_key(before, &new.permission.key).is_none() {
            changes.push(KeyChange {
                key: new.permission.key.clone(),
                change: Change::Added,
                parts: Vec::new(),
            });
        }
    }
    changes
}

fn key_change(old: &Key, after: &[Key]) -> Option<KeyChange> {
    let Some(new) = find_key(after, &old.permission.key) else {
        return Some(KeyChange {
            key: old.permission.key.clone(),
            change: Change::Removed,
            parts: Vec::new(),
        });
    };
    let parts = key_parts(old, new);
    if parts.is_empty() {
        return None;
    }
    Some(KeyChange {
        key: old.permission.key.clone(),
        change: Change::Edited,
        parts,
    })
}

fn key_parts(old: &Key, new: &Key) -> Vec<KeyPart> {
    let mut parts = Vec::new();
    if old.permission.resource_type != new.permission.resource_type {
        parts.push(KeyPart::ResourceType);
    }
    if old.permission.class != new.permission.class {
        parts.push(KeyPart::Class);
    }
    if old.permission.explicit_only != new.permission.explicit_only {
        parts.push(KeyPart::ExplicitGrantOnly);
    }
    if !same_set(&old.patterns, &new.patterns) {
        parts.push(KeyPart::Patterns);
    }
    parts
}

/// The patterns of a key are in order of the methods that use it, which says
/// nothing about it.
fn same_set(old: &[crate::Pattern], new: &[crate::Pattern]) -> bool {
    old.len() == new.len() && includes(old, new) && includes(new, old)
}

fn includes(all: &[crate::Pattern], some: &[crate::Pattern]) -> bool {
    for pattern in some {
        if !has(all, pattern) {
            return false;
        }
    }
    true
}

fn has(all: &[crate::Pattern], pattern: &crate::Pattern) -> bool {
    for other in all {
        if other.is_same(pattern) {
            return true;
        }
    }
    false
}

fn find_type<'a>(resources: &'a [Resource], name: &str) -> Option<&'a Resource> {
    for resource in resources {
        if resource.resource_type == *name {
            return Some(resource);
        }
    }
    None
}

fn resource_changes(before: &[Resource], after: &[Resource]) -> Vec<ResourceChange> {
    let mut changes = Vec::new();
    for old in before {
        if let Some(change) = resource_change(old, after) {
            changes.push(change);
        }
    }
    for new in after {
        if find_type(before, &new.resource_type).is_none() {
            changes.push(ResourceChange {
                resource_type: new.resource_type.clone(),
                change: Change::Added,
                parts: Vec::new(),
            });
        }
    }
    changes
}

fn resource_change(old: &Resource, after: &[Resource]) -> Option<ResourceChange> {
    let Some(new) = find_type(after, &old.resource_type) else {
        return Some(ResourceChange {
            resource_type: old.resource_type.clone(),
            change: Change::Removed,
            parts: Vec::new(),
        });
    };
    let parts = resource_parts(old, new);
    if parts.is_empty() {
        return None;
    }
    Some(ResourceChange {
        resource_type: old.resource_type.clone(),
        change: Change::Edited,
        parts,
    })
}

fn resource_parts(old: &Resource, new: &Resource) -> Vec<ResourcePart> {
    let mut parts = Vec::new();
    if old.plural != new.plural {
        parts.push(ResourcePart::Plural);
    }
    if !same_patterns(&old.patterns, &new.patterns) {
        parts.push(ResourcePart::Patterns);
    }
    parts
}
