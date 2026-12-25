//! One candidate policy. A store validates the entire document, including
//! the visibility effects of changing roles or group membership.
use super::{Grant, ScopedCeiling, Selector};
use crate::{Name, Pattern};
use alloc::{string::String, vec::Vec};

#[derive(Clone)]
pub enum Recipient {
    Subject(String),
    Group(String),
}

#[derive(Clone)]
pub struct Role {
    pub name: String,
    pub selectors: Vec<Selector>,
}

impl Role {
    pub fn new(name: &str, selectors: Vec<Selector>) -> Self {
        Self {
            name: String::from(name),
            selectors,
        }
    }
}

#[derive(Clone)]
pub struct Assignment {
    pub recipient: Recipient,
    pub grant: Grant,
}

#[derive(Clone)]
pub struct Membership {
    pub group: String,
    pub subject: String,
}

#[derive(Clone)]
pub struct Boundary {
    pub key: String,
    pub level: Pattern,
}

/// Only for a resource that the API declares no Get or List of. Those say who
/// can name any other (§3.6).
#[derive(Clone)]
pub struct VisibleParent {
    pub subject: String,
    pub scope: Name,
}

/// An editable draft, not yet authorized to serve requests. Registration
/// validates the whole document, including indirect visibility changes.
#[derive(Clone)]
pub struct Policy {
    pub roles: Vec<Role>,
    pub bindings: Vec<Assignment>,
    pub memberships: Vec<Membership>,
    pub boundaries: Vec<Boundary>,
    pub visible_parents: Vec<VisibleParent>,
    pub ceilings: Vec<ScopedCeiling>,
    pub as_written_types: Vec<String>,
}

impl Default for Policy {
    fn default() -> Self {
        Self::new()
    }
}

impl Policy {
    /// An empty draft. No subject has any permissions.
    pub fn new() -> Self {
        Self {
            roles: Vec::new(),
            bindings: Vec::new(),
            memberships: Vec::new(),
            boundaries: Vec::new(),
            visible_parents: Vec::new(),
            ceilings: Vec::new(),
            as_written_types: Vec::new(),
        }
    }

    pub fn assign_subject(&mut self, subject: &str, grant: Grant) {
        self.bindings.push(Assignment {
            recipient: Recipient::Subject(String::from(subject)),
            grant,
        });
    }

    /// Keep the service's role, ceiling and disclosure configuration but
    /// remove every assignment when the mapper replaces stored authority.
    pub(crate) fn without_assignments(&self) -> Self {
        Self {
            roles: self.roles.clone(),
            bindings: Vec::new(),
            memberships: Vec::new(),
            boundaries: self.boundaries.clone(),
            visible_parents: self.visible_parents.clone(),
            ceilings: self.ceilings.clone(),
            as_written_types: self.as_written_types.clone(),
        }
    }
}
