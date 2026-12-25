//! Policy authoring (§3.6). A role or membership change can make an existing
//! binding private, so the unit of validation is the complete proposed state.

use crate::context::Projection;
use crate::descriptor::Catalog;
use crate::policy::{self, Policy, PolicyError};

/// One validated deployment. Edit a clone of [`Store::policy`] and publish
/// it in one transaction. A store never accepts a different catalog for a
/// later edit; changes to descriptor semantics require a new deployment.
pub struct Store {
    pub(crate) catalog: Catalog,
    pub(crate) policy: Policy,
    revision: u64,
    pub(crate) projection: Projection,
}

impl Store {
    /// Validate the initial policy, before any credential-specific narrowing.
    pub fn new(
        catalog: Catalog,
        policy: Policy,
        projection: Projection,
    ) -> Result<Self, PolicyError> {
        policy::validate(&catalog, &policy, projection.is_direct())?;
        Ok(Self {
            catalog,
            policy,
            revision: 0,
            projection,
        })
    }

    /// The strict interpretation used for every edit.
    pub fn catalog(&self) -> &Catalog {
        &self.catalog
    }

    /// Last accepted policy. Use `store.policy().clone()` to stage edits.
    pub fn policy(&self) -> &Policy {
        &self.policy
    }

    /// Increases on every publication. Use a new authority epoch after a
    /// restart or deployment change if cached proofs outlive this store.
    pub fn revision(&self) -> u64 {
        self.revision
    }

    /// Validate the proposed state before modifying any live field.
    pub fn replace(&mut self, proposed: Policy) -> Result<u64, PolicyError> {
        policy::validate(&self.catalog, &proposed, self.projection.is_direct())?;
        if self.revision == u64::MAX {
            return Err(PolicyError::Capacity);
        }
        self.policy = proposed;
        self.revision += 1;
        Ok(self.revision)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Name;
    use crate::context::Projection;
    use crate::descriptor::AccessClass;
    use crate::descriptor::Catalog;
    use crate::policy::Selector;
    use crate::policy::{Assignment, Boundary, Membership, Recipient, Role};
    use crate::policy::{Grant, Selection};
    use crate::{Atom, Pattern};
    use alloc::string::String;

    const GET: &[u8] = include_bytes!("../tests/fixtures/get.pb");
    const WIDGETS: &[u8] = include_bytes!("../tests/fixtures/widgets.pb");
    const SERVICE: &str = "widgets.v1.WidgetService";
    const TYPE: &str = "widgets.example/Widget";

    fn name(value: &str) -> Name {
        Name::parse(value).unwrap()
    }

    fn catalog(bytes: &[u8]) -> Catalog {
        Catalog::interpret(bytes, SERVICE).unwrap()
    }

    fn viewer(scope: &str) -> Policy {
        let mut policy = Policy::new();
        policy.roles.push(Role::new(
            "viewer",
            vec![Selector::class(TYPE, AccessClass::Read)],
        ));
        policy.assign_subject(
            "alice",
            Grant::permit(name(scope), Selection::Roles(vec!["viewer".into()])),
        );
        policy
    }

    #[test]
    fn replace_validates_atomically_and_advances_revision() {
        let cat = catalog(GET);
        let mut store = Store::new(cat, viewer("companies/A/teams/B"), Projection::Direct).unwrap();
        assert_eq!(store.revision(), 0);
        let before = store.policy().roles.len();

        // Using a forbid in Direct mode must fail and preserve the old state.
        let mut bad = store.policy().clone();
        bad.bindings[0].grant.effect = crate::policy::Effect::Forbid;
        let err = store.replace(bad).unwrap_err();
        assert_eq!(err, PolicyError::NotAdditive);
        assert_eq!(store.revision(), 0);
        assert_eq!(store.policy().roles.len(), before);

        let valid = viewer("companies/A/teams/B");
        assert_eq!(store.replace(valid).unwrap(), 1);
        assert_eq!(store.revision(), 1);
    }

    #[test]
    fn membership_changes_recheck_every_affected_binding() {
        let mut initial = viewer("companies/A/teams/B");
        initial.bindings.push(Assignment {
            recipient: Recipient::Group("team".into()),
            grant: Grant::permit(
                name("companies/A/teams/B"),
                Selection::Roles(vec!["viewer".into()]),
            ),
        });
        let mut store = Store::new(catalog(GET), initial, Projection::Direct).unwrap();
        let mut proposed = store.policy().clone();
        proposed.memberships.push(Membership {
            group: "team".into(),
            subject: "bob".into(),
        });
        assert_eq!(
            store.replace(proposed.clone()),
            Err(PolicyError::InvalidPrivacy)
        );
        assert_eq!(store.revision(), 0);
        assert!(store.policy().memberships.is_empty());
        proposed.assign_subject(
            "bob",
            Grant::permit(
                name("companies/A/teams/B"),
                Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
            ),
        );
        assert_eq!(store.replace(proposed.clone()), Ok(1));
        proposed.bindings.pop();
        assert_eq!(store.replace(proposed), Err(PolicyError::InvalidPrivacy));
        assert_eq!(store.revision(), 1);
        let mut staged = store.policy().clone();
        staged.roles.clear();
        assert_eq!(store.replace(staged), Err(PolicyError::InvalidRole));
        assert_eq!(store.revision(), 1);
    }

    #[test]
    fn exhausted_revision_never_publishes() {
        let mut store =
            Store::new(catalog(GET), viewer("companies/A"), Projection::Direct).unwrap();
        store.revision = u64::MAX;
        assert_eq!(store.replace(Policy::new()), Err(PolicyError::Capacity));
        assert_eq!(store.revision(), u64::MAX);
        assert_eq!(store.policy().bindings.len(), 1);
    }

    #[test]
    fn boundary_and_visibility_are_validated_on_full_state() {
        let cat = catalog(WIDGETS);
        let mut policy = Policy::new();
        policy.bindings.push(Assignment {
            recipient: Recipient::Subject(String::from("alice")),
            grant: Grant::permit(
                name("companies/A/teams/B/widgets/w1"),
                Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
            ),
        });
        policy.boundaries.push(Boundary {
            key: String::from("widgets.get"),
            level: Pattern {
                atoms: vec![
                    Atom::Literal(String::from("companies")),
                    Atom::Id(String::from("company")),
                    Atom::Literal(String::from("teams")),
                    Atom::Id(String::from("team")),
                    Atom::Literal(String::from("widgets")),
                    Atom::Id(String::from("widget")),
                ],
            },
        });
        // Direct subject permit at the full widget scope is nameable.
        let store = Store::new(
            cat,
            policy,
            Projection::Indexed {
                maximum: crate::context::Profile::ScopedClaims,
                descendant_budget: None,
            },
        );
        assert!(store.is_ok());
    }

    #[test]
    fn private_rule_in_direct_mode_is_rejected() {
        let cat = catalog(WIDGETS);
        let mut policy = Policy::new();
        let mut grant = Grant::permit(
            name("companies/A/teams/B/widgets/w1"),
            Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
        );
        grant.private = true;
        policy.bindings.push(Assignment {
            recipient: Recipient::Subject(String::from("alice")),
            grant,
        });
        assert_eq!(
            Store::new(cat, policy, Projection::Direct).err(),
            Some(PolicyError::InvalidPrivacy)
        );
    }

    #[test]
    fn indexed_private_rule_requires_declared_boundary_and_visible_holder() {
        let cat = catalog(WIDGETS);
        let mut policy = Policy::new();
        let mut grant = Grant::forbid(
            name("companies/A/teams/B/widgets/w1"),
            Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
        );
        grant.private = true;
        policy.bindings.push(Assignment {
            recipient: Recipient::Subject(String::from("alice")),
            grant,
        });
        assert_eq!(
            Store::new(
                cat,
                policy.clone(),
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
            cat,
            viewer("companies/A/teams/B"),
            Projection::Indexed {
                maximum: crate::context::Profile::ScopedClaims,
                descendant_budget: None,
            },
        )
        .unwrap();
        assert_eq!(store.revision(), 0);
        let mut bad = store.policy().clone();
        bad.bindings[0].grant.scope = name("nowhere/x");
        assert_eq!(store.replace(bad).unwrap_err(), PolicyError::InvalidScope);
        assert_eq!(store.revision(), 0);
    }
}
