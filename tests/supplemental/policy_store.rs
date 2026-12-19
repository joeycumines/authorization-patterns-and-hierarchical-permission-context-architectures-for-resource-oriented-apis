use authz::context::{Profile, Projection};
use authz::descriptor::AccessClass;
use authz::policy::{
    Ceiling, ErrorPolicy, Grant, Limit, PolicyError, ResourceType, Selection, Selector,
};
use authz::server::{Caller, Code, Handlers, Server, Step};
use authz::store::{
    Assignment, Boundary, Membership, Policy, Recipient, Role, Store, VisibleParent,
};
use authz::{Name, Text};

use crate::support::*;

#[test]
fn roles_and_scoped_grants_cover_only_their_declared_scope() {
    let server = server_with(get_catalog(), viewer_policy(nm(TEAM)));
    let allowed = server.authorize(&caller(), &get_call(CHILD), "r1").unwrap();
    assert!(matches!(allowed.begin(), Step::Read(read) if read.target() == &nm(CHILD)));
    for target in [OTHER, TEAM, "companies/A/teams/B/widgets/-", ""] {
        let status = server
            .authorize(&caller(), &get_call(target), "r1")
            .err()
            .unwrap();
        assert_eq!(status.code, Code::PermissionDenied, "{target}");
    }
    let root = server_with(get_catalog(), viewer_policy(Name::root()));
    assert!(root.authorize(&caller(), &get_call(OTHER), "r1").is_ok());
}

#[test]
fn selectors_split_by_class_and_operation_at_authoring_time() {
    let catalog = widgets_catalog();
    assert_eq!(
        catalog.validate_selectors(&[Selector::class(TYPE, AccessClass::Read)]),
        Ok(())
    );
    assert_eq!(
        catalog.validate_selectors(&[Selector::operation(TYPE, "get")]),
        Ok(())
    );
    assert_eq!(
        catalog.validate_selectors(&[Selector::operation(TYPE, "futureMethod")]),
        Err(PolicyError::InvalidOperation)
    );
    assert_eq!(
        catalog.validate_selectors(&[]),
        Err(PolicyError::EmptySelection)
    );
    assert_eq!(
        catalog.validate_selectors(&[Selector::class("wrong.example/Widget", AccessClass::Read)]),
        Err(PolicyError::InvalidResourceType)
    );

    let mut role = Policy::empty();
    role.roles
        .push(Role::new("getter", vec![operation_selector("get")]));
    role.assign(
        "alice",
        Grant::permit(nm(TEAM), Selection::Roles(vec![text("getter")])),
    );
    let server = server_with(widgets_catalog(), role);
    assert!(server.authorize(&caller(), &get_call(CHILD), "r1").is_ok());
    let list_status = server
        .authorize(
            &caller(),
            &call(LIST, bytes_field(1, TEAM.as_bytes())),
            "r1",
        )
        .err()
        .unwrap();
    assert_eq!(list_status.code, Code::PermissionDenied);

    let mut retired = Policy::empty();
    retired.roles.push(Role::new(
        "retired",
        vec![Selector::operation(TYPE, "futureMethod")],
    ));
    assert_eq!(
        Store::new(&catalog, retired, Projection::Direct).err(),
        Some(PolicyError::InvalidOperation)
    );
}

#[test]
fn credential_and_scoped_ceilings_narrow_permits_and_reject_broader_grants() {
    let mut actor = caller();
    actor.credential = Ceiling::Restricted(vec![]);
    let server = server_with(get_catalog(), viewer_policy(Name::root()));
    assert_eq!(
        server
            .authorize(&actor, &get_call(CHILD), "r1")
            .err()
            .unwrap()
            .code,
        Code::PermissionDenied
    );
    actor.credential = read_only_ceiling();
    assert!(server.authorize(&actor, &get_call(CHILD), "r1").is_ok());

    let mut policy = Policy::empty();
    policy.roles.push(role_viewer());
    policy.assign("alice", permit(Name::root(), vec![read_selector()]));
    policy.ceilings.push(authz::policy::ScopedCeiling {
        scope: nm(TEAM),
        ceiling: Ceiling::Restricted(vec![]),
    });
    assert_eq!(
        Server::new(get_catalog(), policy).err(),
        Some(PolicyError::BroaderThanCeiling)
    );

    for bad in [
        "Widget",
        "widgets.example/",
        "widgets.example/widget",
        "Widgets.example/Widget",
    ] {
        let failed = Caller {
            credential: Ceiling::Restricted(vec![Limit {
                resource: ResourceType::Exact(text(bad)),
                class: AccessClass::Read,
            }]),
            ..caller()
        };
        assert_eq!(
            server
                .authorize(&failed, &get_call(CHILD), "r1")
                .err()
                .unwrap()
                .code,
            Code::ServerFault,
            "{bad}"
        );
    }
}

#[test]
fn direct_mode_rejects_non_additive_grants_while_indexed_mode_decides_them() {
    let mut policy = viewer_policy(Name::root());
    policy.assign("alice", forbid(nm(TEAM), vec![operation_selector("get")]));
    assert_eq!(
        Server::new(get_catalog(), policy).err(),
        Some(PolicyError::NotAdditive)
    );

    let mut conditional = Policy::empty();
    conditional.roles.push(role_viewer());
    conditional.assign("alice", permit(Name::root(), vec![read_selector()]));
    let mut deny = forbid(Name::root(), vec![operation_selector("get")]);
    deny.may_error = true;
    conditional.assign("alice", deny);
    let strict = indexed_server_with(
        get_catalog(),
        clone_policy(&conditional),
        ErrorPolicy::FailClosed,
    );
    assert_eq!(
        strict
            .authorize(&caller(), &get_call(CHILD), "r1")
            .err()
            .unwrap()
            .code,
        Code::PermissionDenied
    );
    let skip = indexed_server_with(
        get_catalog(),
        clone_policy(&conditional),
        ErrorPolicy::SkipErrors,
    );
    let gate = skip.authorize(&caller(), &get_call(CHILD), "r1");
    assert!(gate.is_ok());
}

fn clone_policy(_policy: &Policy) -> Policy {
    let mut out = Policy::empty();
    out.roles.push(Role::new("viewer", vec![read_selector()]));
    out.assign("alice", permit(Name::root(), vec![read_selector()]));
    let mut deny = forbid(Name::root(), vec![operation_selector("get")]);
    deny.may_error = true;
    out.assign("alice", deny);
    out
}

#[test]
fn store_transactions_are_atomic_and_keep_monotonic_revisions() {
    let catalog = widgets_catalog();
    let mut store = Store::new(&catalog, viewer_policy(nm(TEAM)), Projection::Direct).unwrap();
    assert_eq!(store.revision(), 0);
    assert_eq!(store.policy().roles.len(), 1);

    let mut invalid = viewer_policy(nm(TEAM));
    invalid.bindings.clear();
    invalid.bindings.push(Assignment {
        recipient: Recipient::Subject(text("alice")),
        grant: permit(nm("not/a/resource"), vec![read_selector()]),
    });
    assert_eq!(
        store.replace(&catalog, invalid),
        Err(PolicyError::InvalidScope)
    );
    assert_eq!(store.revision(), 0);
    assert_eq!(store.policy().bindings.len(), 1);

    let role = Role::new("reader", vec![operation_selector("get")]);
    assert_eq!(store.upsert_role(&catalog, role).unwrap(), 1);
    assert_eq!(
        store
            .add_assignment(
                &catalog,
                Assignment {
                    recipient: Recipient::Group(text("team")),
                    grant: Grant::permit(nm(TEAM), Selection::Roles(vec![text("reader")])),
                }
            )
            .unwrap(),
        2
    );
    assert_eq!(store.revision(), 2);

    let before = store.revision();
    let membership = Membership {
        group: text("team"),
        subject: text("bob"),
    };
    assert_eq!(
        store
            .add_membership(&catalog, membership.clone())
            .unwrap_err(),
        PolicyError::InvalidPrivacy
    );
    assert_eq!(store.revision(), before);
    assert_eq!(store.policy().memberships.len(), 0);

    assert_eq!(
        store.remove_role(&catalog, &text("viewer")).unwrap_err(),
        PolicyError::InvalidRole
    );
    assert_eq!(store.revision(), before);

    assert_eq!(
        store
            .add_ceiling(
                &catalog,
                authz::policy::ScopedCeiling {
                    scope: Name::root(),
                    ceiling: Ceiling::Unrestricted,
                }
            )
            .unwrap(),
        before + 1
    );
    assert_eq!(
        store
            .add_boundary(
                &catalog,
                Boundary {
                    key: text("widgets.get"),
                    level: pattern(&[
                        "companies",
                        "{company}",
                        "teams",
                        "{team}",
                        "widgets",
                        "{widget}"
                    ]),
                }
            )
            .unwrap(),
        before + 2
    );
}

#[test]
fn store_validates_privacy_boundaries_and_visible_parents() {
    let catalog = widgets_catalog();
    let mut policy = Policy::empty();
    let mut grant = Grant::permit(
        nm(TEAM),
        Selection::Selectors(vec![operation_selector("get")]),
    );
    grant.private = true;
    policy.assign("alice", grant);
    assert_eq!(
        Store::new(&catalog, policy, Projection::Direct).err(),
        Some(PolicyError::InvalidPrivacy)
    );

    let mut indexed = Policy::empty();
    indexed.boundaries.push(Boundary {
        key: text("widgets.get"),
        level: pattern(&[
            "companies",
            "{company}",
            "teams",
            "{team}",
            "widgets",
            "{widget}",
        ]),
    });
    indexed.assign("alice", permit(nm(CHILD), vec![operation_selector("get")]));
    let ok = Store::new(
        &catalog,
        indexed,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    );
    assert!(ok.is_ok());

    let mut visible = Policy::empty();
    visible.visible_parents.push(VisibleParent {
        subject: text("alice"),
        scope: nm(TEAM),
    });
    assert!(Store::new(&catalog, visible, Projection::Direct).is_ok());
}

#[test]
fn capability_diff_reports_gains_losses_issues_and_effect_changes() {
    let first = get_catalog();
    let next = widgets_catalog();
    let roles = vec![
        Role::new("viewer", vec![read_selector()]),
        Role::new("getter", vec![operation_selector("get")]),
        Role::new("broken", vec![operation_selector("retired")]),
        Role::new("empty", vec![]),
    ];
    let forward = next.capability_diff(&first, &roles);
    assert!(forward.effects.is_empty());
    assert_eq!(forward.roles.len(), 4);
    assert_eq!(forward.roles[0].role.as_bytes(), b"viewer");
    assert_eq!(
        forward.roles[0]
            .gained
            .iter()
            .map(|k| k.as_bytes())
            .collect::<Vec<_>>(),
        vec![b"widgets.list".as_slice()]
    );
    assert!(forward.roles[0].lost.is_empty());
    assert!(forward.roles[1].gained.is_empty());
    assert_eq!(forward.roles[1].lost.len(), 0);
    assert!(forward.roles[2].gained.is_empty());
    assert_eq!(forward.roles[2].issues.len(), 1);
    assert_eq!(forward.roles[3].issues.len(), 1);

    let back = first.capability_diff(&next, &roles);
    assert_eq!(
        back.roles[0]
            .lost
            .iter()
            .map(|k| k.as_bytes())
            .collect::<Vec<_>>(),
        vec![b"widgets.list".as_slice()]
    );
    assert!(back.roles[0].gained.is_empty());
}

#[test]
fn policy_registration_errors_fail_closed() {
    for (label, policy, expected) in [
        (
            "duplicate role",
            {
                let mut p = Policy::empty();
                p.roles.push(Role::new("viewer", vec![read_selector()]));
                p.roles.push(Role::new("viewer", vec![read_selector()]));
                p
            },
            PolicyError::InvalidRole,
        ),
        (
            "empty role name",
            {
                let mut p = Policy::empty();
                p.roles.push(Role::new("", vec![read_selector()]));
                p
            },
            PolicyError::InvalidRole,
        ),
        (
            "empty predicate",
            {
                let mut p = Policy::empty();
                p.roles.push(Role::new("viewer", vec![read_selector()]));
                let mut grant = permit(Name::root(), vec![read_selector()]);
                grant.predicate = Some(Text::from(""));
                p.assign("alice", grant);
                p
            },
            PolicyError::NotAdditive,
        ),
        (
            "empty recipient",
            {
                let mut p = Policy::empty();
                p.roles.push(Role::new("viewer", vec![read_selector()]));
                p.assign("", permit(Name::root(), vec![read_selector()]));
                p
            },
            PolicyError::InvalidSubject,
        ),
    ] {
        assert_eq!(
            Server::register(
                widgets_catalog(),
                policy,
                Projection::Direct,
                Handlers::none(),
                ErrorPolicy::FailClosed
            )
            .err(),
            Some(expected),
            "{label}"
        );
    }
}

#[test]
fn an_empty_policy_denies_a_declared_method() {
    let server = Server::new(get_catalog(), Policy::empty()).unwrap();
    let status = server
        .authorize(&caller(), &get_call(CHILD), "r1")
        .err()
        .unwrap();
    assert_eq!(status.code, Code::PermissionDenied);
}

/// Alice belongs to a group that is forbidden to update one widget. The rule
/// is nameable, and so needs no boundary, only if she can see that widget.
fn group_forbid_accepted(configure: impl Fn(&mut Policy)) -> bool {
    use authz::store::{Assignment, Membership, Recipient};
    let mut policy = Policy::empty();
    policy.memberships.push(Membership {
        group: text("ops"),
        subject: text("alice"),
    });
    policy.bindings.push(Assignment {
        recipient: Recipient::Group(text("ops")),
        grant: forbid(nm(CHILD), vec![operation_selector("update")]),
    });
    configure(&mut policy);
    Store::new(
        &suite_catalog(),
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .is_ok()
}

#[test]
fn a_read_stripped_by_a_ceiling_makes_nothing_nameable() {
    use authz::policy::{Limit, ScopedCeiling};
    let update_only = || {
        Ceiling::Restricted(vec![Limit {
            resource: ResourceType::Exact(text(TYPE)),
            class: AccessClass::Update,
        }])
    };
    let reader = || permit(nm("companies/A"), vec![read_selector()]);
    assert!(!group_forbid_accepted(|_| {}));
    assert!(group_forbid_accepted(
        |policy| policy.assign("alice", reader())
    ));
    assert!(!group_forbid_accepted(|policy| {
        let mut grant = reader();
        grant.ceiling = update_only();
        policy.assign("alice", grant);
    }));
    assert!(!group_forbid_accepted(|policy| {
        policy.assign("alice", reader());
        policy.ceilings.push(ScopedCeiling {
            scope: nm("companies/A"),
            ceiling: update_only(),
        });
    }));
}

#[test]
fn a_directly_held_permit_names_its_own_scope() {
    assert!(group_forbid_accepted(|policy| policy.assign(
        "alice",
        permit(nm(CHILD), vec![operation_selector("update")])
    )));
}
