//! Review descriptor changes against the roles that will actually be deployed.
//! This compares selectors, not a particular principal's scoped assignments.

use super::expand::selects;
use super::{Effect, PolicyError};
use crate::descriptor::{Catalog, Disposition, MethodEffect};
use crate::policy::Role;
use alloc::string::String;
use alloc::vec::Vec;

pub struct CapabilityDiff {
    /// One entry per input role in input order, including unchanged roles.
    pub roles: Vec<RoleChange>,
    /// In-place changes are breaking for hosts that gate consent on effect.
    pub effects: Vec<EffectChange>,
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
    /// All selector errors against the new catalog, not just the first one.
    pub issues: Vec<SelectorIssue>,
}

pub enum SelectorIssue {
    EmptySelection,
    Invalid { index: usize, reason: PolicyError },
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

    /// Compare this proposed release with the deployed catalog (§3.7).
    /// Retiring a type makes the whole role unusable. Retiring an operation
    /// leaves other selectors effective but still requires a policy review.
    pub fn capability_diff(&self, previous: &Self, roles: &[Role]) -> CapabilityDiff {
        let mut changes = Vec::new();
        for role in roles {
            let before = previous.role_keys(role);
            let after = self.role_keys(role);
            changes.push(RoleChange {
                role: role.name.clone(),
                gained: difference(&after, &before),
                lost: difference(&before, &after),
                issues: self.issues(role),
            });
        }
        CapabilityDiff {
            roles: changes,
            effects: self.effect_changes(previous),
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

    fn effect_changes(&self, previous: &Self) -> Vec<EffectChange> {
        let mut changes = Vec::new();
        for before in previous.methods() {
            if let Some(after) = self.method(&before.rpc)
                && !matches!(before.disposition, Disposition::Unimplemented)
                && !matches!(after.disposition, Disposition::Unimplemented)
                && before.effect != after.effect
            {
                changes.push(EffectChange {
                    rpc: before.rpc.clone(),
                    before: before.effect,
                    after: after.effect,
                });
            }
        }
        changes
    }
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
