//! Policy authoring (§3.6). A role or membership change can make an existing
//! binding private, so the unit of validation is the complete proposed state.

use crate::policy::{Grant, ScopedCeiling, Selector};
use crate::{Name, Pattern, Text};

pub enum Recipient {
    Subject(Text),
    Group(Text),
}

pub struct Role {
    pub name: Text,
    pub selectors: Vec<Selector>,
}

impl Role {
    pub fn new(name: &str, selectors: Vec<Selector>) -> Self {
        Self {
            name: Text::from(name),
            selectors,
        }
    }
}

pub struct Assignment {
    pub recipient: Recipient,
    pub grant: Grant,
}

pub struct Membership {
    pub group: Text,
    pub subject: Text,
}

pub struct Boundary {
    pub key: Text,
    pub level: Pattern,
}

/// Only for local parents that do not have a served Get or List.
pub struct VisibleParent {
    pub subject: Text,
    pub scope: Name,
}

pub struct Policy {
    pub roles: Vec<Role>,
    pub bindings: Vec<Assignment>,
    pub memberships: Vec<Membership>,
    pub boundaries: Vec<Boundary>,
    pub visible_parents: Vec<VisibleParent>,
    pub ceilings: Vec<ScopedCeiling>,
    pub as_written_types: Vec<Text>,
}

impl Policy {
    pub fn empty() -> Self {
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

    pub fn assign(&mut self, subject: &str, grant: Grant) {
        self.bindings.push(Assignment {
            recipient: Recipient::Subject(Text::from(subject)),
            grant,
        });
    }
}
