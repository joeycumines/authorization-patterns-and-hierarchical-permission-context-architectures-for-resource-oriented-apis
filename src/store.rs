//! Policy authoring (§3.6). A role or membership change can make an existing
//! binding private, so the unit of validation is the complete proposed state.

use crate::context::Projection;
use crate::descriptor::Catalog;
use crate::policy::{self, Ceiling, Grant, PolicyError, ScopedCeiling, Selector};
use crate::{Atom, Name, Pattern, Text};

fn pattern_below(pattern: &Pattern, scope: &Name) -> bool {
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

/// True when a policy authoring rule is private for `key` at `scope`, either
/// because it was explicitly marked or because its scope crosses a declared
/// privacy boundary strictly below its level (§3.6).
pub(crate) fn is_private_rule(
    policy: &Policy,
    key: &Text,
    scope: &Name,
    explicit_private: bool,
) -> bool {
    if explicit_private {
        return true;
    }
    for boundary in policy.boundaries.iter() {
        if boundary.key == *key && pattern_below(&boundary.level, scope) {
            return true;
        }
    }
    false
}

#[derive(Clone)]
pub enum Recipient {
    Subject(Text),
    Group(Text),
}

impl Recipient {
    fn same(&self, other: &Recipient) -> bool {
        match (self, other) {
            (Self::Subject(a), Self::Subject(b)) => *a == *b,
            (Self::Group(a), Self::Group(b)) => *a == *b,
            _ => false,
        }
    }
}

#[derive(Clone)]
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

#[derive(Clone)]
pub struct Assignment {
    pub recipient: Recipient,
    pub grant: Grant,
}

#[derive(Clone)]
pub struct Membership {
    pub group: Text,
    pub subject: Text,
}

#[derive(Clone)]
pub struct Boundary {
    pub key: Text,
    pub level: Pattern,
}

/// Only for local parents that do not have a served Get or List.
#[derive(Clone)]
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

    fn clone_limits(limits: &[crate::policy::Limit]) -> Vec<crate::policy::Limit> {
        let mut copy = Vec::new();
        for limit in limits.iter() {
            copy.push(limit.clone());
        }
        copy
    }

    fn clone_ceiling(ceiling: &Ceiling) -> Ceiling {
        match ceiling {
            Ceiling::Unrestricted => Ceiling::Unrestricted,
            Ceiling::Restricted(limits) => Ceiling::Restricted(Self::clone_limits(limits)),
        }
    }

    fn clone_ceilings(sites: &[ScopedCeiling]) -> Vec<ScopedCeiling> {
        let mut copy = Vec::new();
        for site in sites.iter() {
            copy.push(ScopedCeiling {
                scope: site.scope.clone(),
                ceiling: Self::clone_ceiling(&site.ceiling),
            });
        }
        copy
    }

    fn clone_roles(roles: &[Role]) -> Vec<Role> {
        let mut copy = Vec::new();
        for role in roles.iter() {
            copy.push(role.clone());
        }
        copy
    }

    fn clone_assignments(bindings: &[Assignment]) -> Vec<Assignment> {
        let mut copy = Vec::new();
        for assignment in bindings.iter() {
            copy.push(assignment.clone());
        }
        copy
    }

    fn clone_memberships(memberships: &[Membership]) -> Vec<Membership> {
        let mut copy = Vec::new();
        for membership in memberships.iter() {
            copy.push(membership.clone());
        }
        copy
    }

    fn clone_boundaries(boundaries: &[Boundary]) -> Vec<Boundary> {
        let mut copy = Vec::new();
        for boundary in boundaries.iter() {
            copy.push(boundary.clone());
        }
        copy
    }

    fn clone_visible_parents(parents: &[VisibleParent]) -> Vec<VisibleParent> {
        let mut copy = Vec::new();
        for parent in parents.iter() {
            copy.push(parent.clone());
        }
        copy
    }

    fn clone_types(types: &[Text]) -> Vec<Text> {
        let mut copy = Vec::new();
        for name in types.iter() {
            copy.push(name.clone());
        }
        copy
    }

    fn clone_from(&self) -> Self {
        Self {
            roles: Self::clone_roles(&self.roles),
            bindings: Self::clone_assignments(&self.bindings),
            memberships: Self::clone_memberships(&self.memberships),
            boundaries: Self::clone_boundaries(&self.boundaries),
            visible_parents: Self::clone_visible_parents(&self.visible_parents),
            ceilings: Self::clone_ceilings(&self.ceilings),
            as_written_types: Self::clone_types(&self.as_written_types),
        }
    }
}

/// A validated policy snapshot plus its monotonic revision. Every edit
/// validates the complete proposed post-edit state before becoming visible.
pub struct Store {
    policy: Policy,
    revision: u64,
    mode: Projection,
}

impl Store {
    pub fn new(catalog: &Catalog, policy: Policy, mode: Projection) -> Result<Self, PolicyError> {
        policy::validate(catalog, &policy, &mode)?;
        Ok(Self {
            policy,
            revision: 0,
            mode,
        })
    }

    pub fn policy(&self) -> &Policy {
        &self.policy
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn replace(&mut self, catalog: &Catalog, proposed: Policy) -> Result<u64, PolicyError> {
        policy::validate(catalog, &proposed, &self.mode)?;
        if self.revision == u64::MAX {
            return Err(PolicyError::Capacity);
        }
        let next = self.revision + 1;
        self.policy = proposed;
        self.revision = next;
        Ok(next)
    }

    pub fn upsert_role(&mut self, catalog: &Catalog, role: Role) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        let mut roles = Vec::new();
        let mut replaced = false;
        let mut i = 0;
        while i < proposed.roles.len() {
            if !replaced && proposed.roles[i].name == role.name {
                roles.push(role.clone());
                replaced = true;
            } else {
                roles.push(proposed.roles[i].clone());
            }
            i += 1;
        }
        if !replaced {
            roles.push(role);
        }
        proposed.roles = roles;
        self.replace(catalog, proposed)
    }

    pub fn remove_role(&mut self, catalog: &Catalog, name: &Text) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        let mut kept = Vec::new();
        for role in proposed.roles.iter() {
            if role.name != *name {
                kept.push(role.clone());
            }
        }
        proposed.roles = kept;
        self.replace(catalog, proposed)
    }

    pub fn add_assignment(
        &mut self,
        catalog: &Catalog,
        assignment: Assignment,
    ) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        proposed.bindings.push(assignment);
        self.replace(catalog, proposed)
    }

    pub fn remove_assignment(
        &mut self,
        catalog: &Catalog,
        recipient: &Recipient,
        scope: &Name,
    ) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        let mut kept = Vec::new();
        for assignment in proposed.bindings.iter() {
            if assignment.recipient.same(recipient) && assignment.grant.scope == *scope {
                continue;
            }
            kept.push(assignment.clone());
        }
        proposed.bindings = kept;
        self.replace(catalog, proposed)
    }

    pub fn add_membership(
        &mut self,
        catalog: &Catalog,
        membership: Membership,
    ) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        proposed.memberships.push(membership);
        self.replace(catalog, proposed)
    }

    pub fn remove_membership(
        &mut self,
        catalog: &Catalog,
        group: &Text,
        subject: &Text,
    ) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        let mut kept = Vec::new();
        for membership in proposed.memberships.iter() {
            if membership.group == *group && membership.subject == *subject {
                continue;
            }
            kept.push(membership.clone());
        }
        proposed.memberships = kept;
        self.replace(catalog, proposed)
    }

    pub fn add_ceiling(
        &mut self,
        catalog: &Catalog,
        ceiling: ScopedCeiling,
    ) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        proposed.ceilings.push(ceiling);
        self.replace(catalog, proposed)
    }

    pub fn add_boundary(
        &mut self,
        catalog: &Catalog,
        boundary: Boundary,
    ) -> Result<u64, PolicyError> {
        let mut proposed = self.policy.clone_from();
        proposed.boundaries.push(boundary);
        self.replace(catalog, proposed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::Projection;
    use crate::descriptor::AccessClass;
    use crate::descriptor::Catalog;
    use crate::policy::{Grant, Selection};
    use crate::store::Role;

    const GET: &[u8] = include_bytes!("../tests/fixtures/get.pb");
    const WIDGETS: &[u8] = include_bytes!("../tests/fixtures/widgets.pb");
    const SERVICE: &str = "widgets.v1.WidgetService";
    const TYPE: &str = "widgets.example/Widget";

    fn name(value: &str) -> Name {
        Name::parse(value.as_bytes()).unwrap()
    }

    fn catalog(bytes: &[u8]) -> Catalog {
        Catalog::interpret(bytes, SERVICE).unwrap()
    }

    fn viewer(scope: &str) -> Policy {
        let mut policy = Policy::empty();
        policy.roles.push(Role::new(
            "viewer",
            vec![Selector::class(TYPE, AccessClass::Read)],
        ));
        policy.assign(
            "alice",
            Grant::permit(name(scope), Selection::Roles(vec!["viewer".into()])),
        );
        policy
    }

    #[test]
    fn replace_validates_atomically_and_advances_revision() {
        let cat = catalog(GET);
        let mut store =
            Store::new(&cat, viewer("companies/A/teams/B"), Projection::Direct).unwrap();
        assert_eq!(store.revision(), 0);
        let before = store.policy().roles.len();

        let invalid = Policy::empty();
        let mut bad = invalid.clone_from();
        bad.assign(
            "alice",
            Grant::permit(
                Name::root(),
                Selection::Selectors(vec![Selector::operation("widgets.example/Widget", "get")]),
            ),
        );
        // Using a forbid in Direct mode must fail and preserve the old state.
        let mut bad = store.policy().clone_from();
        bad.bindings[0].grant.effect = crate::policy::Effect::Forbid;
        let err = store.replace(&cat, bad).unwrap_err();
        assert_eq!(err, PolicyError::NotAdditive);
        assert_eq!(store.revision(), 0);
        assert_eq!(store.policy().roles.len(), before);

        let valid = viewer("companies/A/teams/B");
        assert_eq!(store.replace(&cat, valid).unwrap(), 1);
        assert_eq!(store.revision(), 1);
    }

    #[test]
    fn convenience_edits_are_transactional() {
        let cat = catalog(GET);
        let mut store =
            Store::new(&cat, viewer("companies/A/teams/B"), Projection::Direct).unwrap();
        let role = Role::new("reader", vec![Selector::class(TYPE, AccessClass::Read)]);
        assert_eq!(store.upsert_role(&cat, role).unwrap(), 1);
        assert_eq!(store.revision(), 1);
        let group = Assignment {
            recipient: Recipient::Group(Text::from("team")),
            grant: Grant::permit(
                name("companies/A/teams/B"),
                Selection::Roles(vec!["reader".into()]),
            ),
        };
        // With no members yet, a private group permit has no affected holder.
        assert_eq!(store.add_assignment(&cat, group.clone()).unwrap(), 2);
        assert_eq!(store.revision(), 2);

        let membership = Membership {
            group: Text::from("team"),
            subject: Text::from("bob"),
        };
        // Adding a holder who cannot name the group's scope must reject atomically.
        assert_eq!(
            store.add_membership(&cat, membership.clone()).unwrap_err(),
            PolicyError::InvalidPrivacy
        );
        assert_eq!(store.revision(), 2);
        assert_eq!(store.policy().memberships.len(), 0);

        // Give Bob an independent direct naming permit, then the membership works.
        let bob = Assignment {
            recipient: Recipient::Subject(Text::from("bob")),
            grant: Grant::permit(
                name("companies/A/teams/B"),
                Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
            ),
        };
        assert_eq!(store.add_assignment(&cat, bob.clone()).unwrap(), 3);
        assert_eq!(store.add_membership(&cat, membership.clone()).unwrap(), 4);
        assert_eq!(store.revision(), 4);

        // Revoking Bob's direct naming evidence must also revalidate existing
        // group rules and fail rather than silently making one private.
        let removed = store.remove_assignment(
            &cat,
            &Recipient::Subject(Text::from("bob")),
            &name("companies/A/teams/B"),
        );
        assert_eq!(removed.unwrap_err(), PolicyError::InvalidPrivacy);
        assert_eq!(store.revision(), 4);

        assert_eq!(
            store
                .remove_membership(&cat, &Text::from("team"), &Text::from("bob"))
                .unwrap(),
            5
        );
        assert_eq!(store.revision(), 5);
        assert_eq!(
            store
                .add_ceiling(
                    &cat,
                    ScopedCeiling {
                        scope: Name::root(),
                        ceiling: Ceiling::Unrestricted,
                    },
                )
                .unwrap(),
            6
        );
        assert_eq!(store.revision(), 6);
        // Removing a role still referenced by a binding must fail atomically.
        assert_eq!(
            store.remove_role(&cat, &Text::from("reader")).unwrap_err(),
            PolicyError::InvalidRole
        );
        assert_eq!(store.revision(), 6);
    }

    #[test]
    fn boundary_and_visibility_are_validated_on_full_state() {
        let cat = catalog(WIDGETS);
        let mut policy = Policy::empty();
        policy.bindings.push(Assignment {
            recipient: Recipient::Subject(Text::from("alice")),
            grant: Grant::permit(
                name("companies/A/teams/B/widgets/w1"),
                Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
            ),
        });
        policy.boundaries.push(Boundary {
            key: Text::from("widgets.get"),
            level: Pattern {
                atoms: vec![
                    Atom::Literal(Text::from("companies")),
                    Atom::Id(Text::from("company")),
                    Atom::Literal(Text::from("teams")),
                    Atom::Id(Text::from("team")),
                    Atom::Literal(Text::from("widgets")),
                    Atom::Id(Text::from("widget")),
                ],
            },
        });
        // Direct subject permit at the full widget scope is nameable.
        let store = Store::new(&cat, policy, Projection::Direct);
        assert!(store.is_ok());
    }

    #[test]
    fn private_rule_in_direct_mode_is_rejected() {
        let cat = catalog(WIDGETS);
        let mut policy = Policy::empty();
        let mut grant = Grant::permit(
            name("companies/A/teams/B/widgets/w1"),
            Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
        );
        grant.private = true;
        policy.bindings.push(Assignment {
            recipient: Recipient::Subject(Text::from("alice")),
            grant,
        });
        assert_eq!(
            Store::new(&cat, policy, Projection::Direct).err(),
            Some(PolicyError::InvalidPrivacy)
        );
    }

    #[test]
    fn indexed_private_rule_requires_declared_boundary_and_visible_holder() {
        let cat = catalog(WIDGETS);
        let mut policy = Policy::empty();
        let mut grant = Grant::forbid(
            name("companies/A/teams/B/widgets/w1"),
            Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
        );
        grant.private = true;
        policy.bindings.push(Assignment {
            recipient: Recipient::Subject(Text::from("alice")),
            grant,
        });
        assert_eq!(
            Store::new(
                &cat,
                policy.clone_from_policy(),
                Projection::Indexed {
                    maximum: crate::context::Profile::ScopedClaims,
                    descendant_budget: None
                }
            )
            .err(),
            Some(PolicyError::InvalidPrivacy)
        );
    }

    #[test]
    fn replacing_invalid_indexed_policy_preserves_state_and_revision() {
        let cat = catalog(WIDGETS);
        let mut store = Store::new(
            &cat,
            viewer("companies/A/teams/B"),
            Projection::Indexed {
                maximum: crate::context::Profile::ScopedClaims,
                descendant_budget: None,
            },
        )
        .unwrap();
        assert_eq!(store.revision(), 0);
        let mut bad = store.policy().clone_from_policy();
        bad.bindings[0].grant.scope = name("nowhere/x");
        assert_eq!(
            store.replace(&cat, bad).unwrap_err(),
            PolicyError::InvalidScope
        );
        assert_eq!(store.revision(), 0);
    }

    impl Policy {
        fn clone_from_policy(&self) -> Policy {
            self.clone_from()
        }
    }
}
