use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{AlertKind, Assignment, Boundary, Membership, Policy, Recipient, Role};
use authz::policy::{
    Ceiling, ErrorPolicy, Grant, Limit, PolicyError, ResourceType, ScopedCeiling, Selection,
    Selector, VisibleParent,
};
use authz::server::{Caller, Code, Handlers, ResolvedGrants, Server, Step};
use authz::store::Store;

use crate::support::desc::*;
use crate::support::*;

#[test]
fn roles_and_scoped_grants_cover_only_their_declared_scope() {
    let server = server_with(get_catalog(), viewer_policy(nm(TEAM)));
    let allowed = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
        .unwrap();
    assert!(matches!(allowed, Step::Pending(read) if row_demand(&read).target() == &nm(CHILD)));
    for target in [OTHER, TEAM, "companies/A/teams/B/widgets/-", ""] {
        let status = server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(get_call(target).as_call()))
            .err()
            .unwrap();
        assert_eq!(status.code(), Code::PermissionDenied, "{target}");
    }
    let root = server_with(get_catalog(), viewer_policy(Name::root()));
    assert!(
        root.pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(get_call(OTHER).as_call()))
            .is_ok()
    );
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

    let mut role = Policy::new();
    role.roles
        .push(Role::new("getter", vec![operation_selector("get")]));
    role.assign_subject(
        "alice",
        Grant::permit(nm(TEAM), Selection::Roles(vec![text("getter")])),
    );
    let server = server_with(widgets_catalog(), role);
    assert!(
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
            .is_ok()
    );
    let list_status = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(LIST, bytes_field(1, TEAM.as_bytes())).as_call()))
        .err()
        .unwrap();
    assert_eq!(list_status.code(), Code::PermissionDenied);

    let mut retired = Policy::new();
    retired.roles.push(Role::new(
        "retired",
        vec![Selector::operation(TYPE, "futureMethod")],
    ));
    assert_eq!(
        Store::new(catalog, retired, Projection::Direct).err(),
        Some(PolicyError::InvalidOperation)
    );
}

#[test]
fn credential_and_scoped_ceilings_narrow_permits_and_reject_broader_grants() {
    let mut actor = caller();
    actor = actor.with_ceiling(Ceiling::Restricted(vec![]));
    let server = server_with(get_catalog(), viewer_policy(Name::root()));
    assert_eq!(
        server
            .pin(&actor, "r1")
            .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
            .err()
            .unwrap()
            .code(),
        Code::PermissionDenied
    );
    actor = actor.with_ceiling(read_only_ceiling());
    assert!(
        server
            .pin(&actor, "r1")
            .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
            .is_ok()
    );

    let mut policy = Policy::new();
    policy.roles.push(role_viewer());
    policy.assign_subject("alice", permit(Name::root(), vec![read_selector()]));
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
        let failed = caller().with_ceiling(Ceiling::Restricted(vec![Limit {
            resource: ResourceType::Exact(text(bad)),
            class: AccessClass::Read,
        }]));
        assert_eq!(
            server
                .pin(&failed, "r1")
                .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
                .err()
                .unwrap()
                .code(),
            Code::ServerFault,
            "{bad}"
        );
    }
}

fn at(scope: &str) -> Name {
    if scope.is_empty() {
        Name::root()
    } else {
        nm(scope)
    }
}

fn only(scope: &str, classes: &[AccessClass]) -> ScopedCeiling {
    let limit = |class: &AccessClass| Limit {
        resource: ResourceType::Any,
        class: *class,
    };
    ScopedCeiling {
        scope: at(scope),
        ceiling: Ceiling::Restricted(classes.iter().map(limit).collect()),
    }
}

/// A limit has the same effect whether the policy stores it or the session
/// brings it, also when both do.
#[test]
fn a_session_ceiling_limits_like_a_stored_one() {
    use AccessClass::{Read, Update};
    let sites = [
        vec![only("companies/A", &[Read])],
        vec![only("companies/A", &[Update])],
        vec![only("companies/A/teams/B", &[Read, Update])],
        vec![only("companies/A/teams/B2", &[])],
        vec![only("companies/A", &[Read, Update]), only(TEAM, &[Update])],
        vec![only(CHILD, &[Read]), only("companies/A", &[Read])],
        vec![only("companies/B", &[])],
        vec![only("", &[Read]), only(TEAM, &[])],
    ];
    let (mut crossed, mut narrowed) = (0, 0);
    for scope in ["", "companies/A", TEAM, CHILD] {
        let policy = |stored: &[ScopedCeiling]| {
            let mut policy = Policy::new();
            let selectors = vec![read_selector(), class_selector(Update)];
            policy.assign_subject("alice", permit(at(scope), selectors));
            policy.ceilings = stored.to_vec();
            policy
        };
        let make = |stored: &[ScopedCeiling]| {
            let mode = Projection::Indexed {
                maximum: Profile::ScopedClaims,
                descendant_budget: None,
            };
            let store = Store::new(suite_catalog(), policy(stored), mode)?;
            Server::register(store, suite_handlers(), ErrorPolicy::FailClosed)
        };
        let answers = |server: &Server, caller: &Caller| {
            let pin = server.pin(caller, "r1").unwrap();
            let query = query_for(&["companies/A"], Profile::ScopedClaims);
            let reply = pin
                .query_permission_contexts(&query, &snapshot_current("t", 9))
                .unwrap();
            let mut allowed = Vec::new();
            for target in [CHILD, OTHER, "companies/B/teams/B/widgets/w1"] {
                let update = suite_update_binary(target, false, &[]);
                for call in [suite_get_call(target), call(SUITE_UPDATE, update)] {
                    allowed.push(pin.authorize(call.as_call()).is_ok());
                }
            }
            (reply.response().encode_protobuf(), allowed)
        };
        let open = make(&[]).unwrap();
        for sites in &sites {
            let session = caller().with_scoped_ceilings(sites.clone());
            match make(sites) {
                Ok(stored) => {
                    let expected = answers(&stored, &caller());
                    assert_eq!(answers(&open, &session), expected);
                    assert_eq!(answers(&stored, &session), expected);
                    narrowed += usize::from(expected != answers(&open, &caller()));
                    let [first, rest @ ..] = &sites[..] else {
                        unreachable!("no set is empty")
                    };
                    let Ok(half) = make(std::slice::from_ref(first)) else {
                        continue;
                    };
                    let session = caller().with_scoped_ceilings(rest.to_vec());
                    assert_eq!(answers(&half, &session), expected);
                }
                Err(error) => {
                    assert_eq!(error, PolicyError::BroaderThanCeiling);
                    let status = open.pin(&session, "r1").err().unwrap();
                    assert_eq!(status.code(), Code::ServerFault);
                    assert!(!status.alerts().is_empty());
                    for alert in status.alerts() {
                        assert_eq!(alert.kind(), AlertKind::BroaderThanCeiling);
                        assert_eq!(alert.scope().as_str(), scope);
                    }
                    crossed += 1;
                }
            }
        }
    }
    assert!(crossed > 5 && narrowed > 5, "{crossed} {narrowed}");
}

#[test]
fn an_invalid_session_ceiling_fails_every_call() {
    let server = server_with(get_catalog(), viewer_policy(Name::root()));
    let unknown = ScopedCeiling {
        scope: nm("companies/A"),
        ceiling: Ceiling::Restricted(vec![Limit {
            resource: ResourceType::Exact(text("Widget")),
            class: AccessClass::Read,
        }]),
    };
    // No resource of this API can be at or below the second scope.
    for bad in [unknown, only("planets/A", &[AccessClass::Read])] {
        let session = caller().with_scoped_ceilings(vec![bad]);
        let status = server.pin(&session, "r1").err().unwrap();
        assert_eq!(status.code(), Code::ServerFault);
        assert!(status.alerts().is_empty());
    }
}

/// §3.6 asks what the stored policy lets a caller see. So a narrow session
/// reports nothing that its holder could not otherwise learn, and nothing new
/// to the operator.
#[test]
fn a_session_ceiling_does_not_change_what_its_holder_may_be_told() {
    let policy = viewer_policy(nm("companies/A"));
    let server = indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed);
    let suspended = forbid(nm(CHILD), vec![operation_selector("update")]);
    let suspended = suspended.when("suspended").unwrap();
    let caller = || caller().with_grants(ResolvedGrants::Supplement(vec![suspended.clone()]));
    let site = only("companies/A", &[AccessClass::Update]);
    for caller in [
        caller(),
        caller().with_ceiling(site.ceiling.clone()),
        caller().with_scoped_ceilings(vec![site]),
    ] {
        assert!(server.pin(&caller, "r1").unwrap().alerts().is_empty());
    }
}

#[test]
fn direct_mode_rejects_non_additive_grants_while_indexed_mode_decides_them() {
    let mut policy = viewer_policy(Name::root());
    policy.assign_subject("alice", forbid(nm(TEAM), vec![operation_selector("get")]));
    assert_eq!(
        Server::new(get_catalog(), policy).err(),
        Some(PolicyError::NotAdditive)
    );

    let mut conditional = Policy::new();
    conditional.roles.push(role_viewer());
    conditional.assign_subject("alice", permit(Name::root(), vec![read_selector()]));
    let mut deny = forbid(Name::root(), vec![operation_selector("get")]);
    deny = deny.fallible();
    conditional.assign_subject("alice", deny);
    let strict = indexed_server_with(get_catalog(), conditional.clone(), ErrorPolicy::FailClosed);
    assert_eq!(
        strict
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
            .err()
            .unwrap()
            .code(),
        Code::PermissionDenied
    );
    let skip = indexed_server_with(get_catalog(), conditional, ErrorPolicy::SkipErrors);
    let gate = skip
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(get_call(CHILD).as_call()));
    assert!(gate.is_ok());
}

#[test]
fn store_transactions_are_atomic_and_keep_monotonic_revisions() {
    let catalog = widgets_catalog();
    let mut store = Store::new(catalog, viewer_policy(nm(TEAM)), Projection::Direct).unwrap();
    assert_eq!(store.revision(), 0);
    assert_eq!(store.policy().roles.len(), 1);

    let mut invalid = viewer_policy(nm(TEAM));
    invalid.bindings.clear();
    invalid.bindings.push(Assignment {
        recipient: Recipient::Subject(text("alice")),
        grant: permit(nm("not/a/resource"), vec![read_selector()]),
    });
    assert_eq!(store.replace(invalid), Err(PolicyError::InvalidScope));
    assert_eq!(store.revision(), 0);
    assert_eq!(store.policy().bindings.len(), 1);

    let role = Role::new("reader", vec![operation_selector("get")]);
    let mut draft = store.policy().clone();
    draft.roles.push(role);
    assert_eq!(store.replace(draft.clone()).unwrap(), 1);
    draft.bindings.push(Assignment {
        recipient: Recipient::Group(text("team")),
        grant: Grant::permit(nm(TEAM), Selection::Roles(vec![text("reader")])),
    });
    assert_eq!(store.replace(draft.clone()).unwrap(), 2);
    assert_eq!(store.revision(), 2);

    let before = store.revision();
    let membership = Membership {
        group: text("team"),
        subject: text("bob"),
    };
    let mut bad = draft.clone();
    bad.memberships.push(membership);
    assert_eq!(store.replace(bad).unwrap_err(), PolicyError::InvalidPrivacy);
    assert_eq!(store.revision(), before);
    assert_eq!(store.policy().memberships.len(), 0);

    let mut bad = draft.clone();
    bad.roles.remove(0);
    assert_eq!(store.replace(bad).unwrap_err(), PolicyError::InvalidRole);
    assert_eq!(store.revision(), before);

    draft.ceilings.push(authz::policy::ScopedCeiling {
        scope: Name::root(),
        ceiling: Ceiling::Unrestricted,
    });
    assert_eq!(store.replace(draft.clone()).unwrap(), before + 1);
}

fn indexed(catalog: Catalog, policy: Policy) -> Result<Store, PolicyError> {
    let projection = Projection::Indexed {
        maximum: Profile::ScopedClaims,
        descendant_budget: None,
    };
    Store::new(catalog, policy, projection)
}

fn boundary(key: &str, level: &[&str]) -> Boundary {
    Boundary {
        key: text(key),
        level: pattern(level),
    }
}

/// §3.5: a boundary withholds claims from anchors above it, which a direct
/// projection cannot do.
#[test]
fn a_direct_projection_takes_no_boundary() {
    let mut store = Store::new(
        widgets_catalog(),
        viewer_policy(nm(TEAM)),
        Projection::Direct,
    )
    .unwrap();
    let mut bounded = store.policy().clone();
    bounded.boundaries.push(boundary(
        "widgets.get",
        &["companies", "{company}", "teams", "{team}"],
    ));
    assert_eq!(
        store.replace(bounded.clone()),
        Err(PolicyError::NotAdditive)
    );
    assert_eq!(store.revision(), 0);
    assert!(store.policy().boundaries.is_empty());
    assert!(indexed(widgets_catalog(), bounded).is_ok());
}

/// §3.6: a boundary limits where private rules may sit. A rule that its
/// subject can name may sit below it, whatever it says.
#[test]
fn a_rule_below_its_boundary_is_not_private_for_that_reason() {
    let level = ["companies", "{company}", "teams", "{team}"];
    let mut policy = Policy::new();
    policy.boundaries.push(boundary("widgets.get", &level));
    policy.assign_subject("alice", permit(nm(CHILD), vec![operation_selector("get")]));
    // Her get proves that she can name the widget, so she may learn of a rule
    // there that has a condition.
    let conditional = |scope: &str| {
        permit(nm(scope), vec![operation_selector("get")])
            .when("owner")
            .unwrap()
    };
    let group = |scope| Assignment {
        recipient: Recipient::Group(text("staff")),
        grant: conditional(scope),
    };
    policy.memberships.push(Membership {
        group: text("staff"),
        subject: text("alice"),
    });
    policy.bindings.push(group(CHILD));
    let store = indexed(widgets_catalog(), policy.clone()).unwrap();
    let server = Server::register(store, suite_handlers(), ErrorPolicy::FailClosed).unwrap();
    let replied = server
        .query_permission_contexts(
            &caller(),
            &query_for(&[CHILD], Profile::ScopedClaims),
            &snapshot_current("v1:auth:1:1", 2_000),
        )
        .unwrap();
    assert!(replied.alerts().is_empty());
    assert_eq!(replied.response().contexts[0].claims.len(), 1);
    // A widget she cannot name is another matter.
    policy.bindings.push(group(OTHER));
    assert_eq!(
        indexed(widgets_catalog(), policy).err(),
        Some(PolicyError::InvalidPrivacy)
    );
}

/// §3.6: a permit held directly names its scope because it says what its holder
/// may do there. One that grants nothing there says nothing.
#[test]
fn a_direct_permit_that_grants_nothing_does_not_name_its_scope() {
    // Alice reads the whole team except one widget. If she can name that
    // widget, the forbid is an open one and may sit anywhere.
    let forbidden = |granted: &str| {
        let mut policy = Policy::new();
        policy.assign_subject("alice", permit(nm(TEAM), vec![operation_selector("get")]));
        policy.assign_subject("alice", forbid(nm(CHILD), vec![operation_selector("get")]));
        policy.assign_subject(
            "alice",
            permit(nm(CHILD), vec![operation_selector(granted)]),
        );
        policy
    };
    assert!(indexed(suite_catalog(), forbidden("update")).is_ok());
    // `list` is checked on the widget's parent, never at or below the widget.
    assert_eq!(
        indexed(suite_catalog(), forbidden("list")).err(),
        Some(PolicyError::InvalidPrivacy)
    );
    // A stored ceiling above the widget removes the only key of the permit.
    let mut limited = forbidden("update");
    limited.ceilings.push(authz::policy::ScopedCeiling {
        scope: nm("companies/A"),
        ceiling: read_only_ceiling(),
    });
    assert_eq!(
        indexed(suite_catalog(), limited).err(),
        Some(PolicyError::InvalidPrivacy)
    );
}

/// §3.6: whoever can invoke Get or List decides who can name the resource,
/// except where the service has neither.
#[test]
fn only_a_resource_without_a_get_or_list_has_declared_visibility() {
    let declaring = |catalog: Catalog, scope: &str| {
        let mut policy = Policy::new();
        policy.visible_parents.push(VisibleParent {
            subject: text("alice"),
            scope: nm(scope),
        });
        Store::new(catalog, policy, Projection::Direct).err()
    };
    let listed = || {
        catalog(
            &build_service(
                "ListWidgets",
                standard(&[]),
                &[parent_request_field()],
                "ListWidgetsResponse",
                &[message_def(
                    "ListWidgetsResponse",
                    &[repeated_field_def(
                        "widgets",
                        1,
                        11,
                        &[str_field(6, ".etag.v1.Widget")],
                    )],
                    &[],
                )],
                &[],
                vec![],
                &[],
            ),
            "etag.v1.WidgetService",
        )
    };
    for catalog in [get_catalog, listed] {
        assert_eq!(declaring(catalog(), TEAM), None);
        assert_eq!(declaring(catalog(), CHILD), Some(PolicyError::InvalidScope));
    }
}

#[test]
fn store_validates_privacy_boundaries_and_visible_parents() {
    let catalog = widgets_catalog();
    let mut policy = Policy::new();
    let mut grant = Grant::permit(
        nm(TEAM),
        Selection::Selectors(vec![operation_selector("get")]),
    );
    grant = grant.private();
    policy.assign_subject("alice", grant);
    assert_eq!(
        Store::new(widgets_catalog(), policy, Projection::Direct).err(),
        Some(PolicyError::InvalidPrivacy)
    );

    let mut indexed = Policy::new();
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
    indexed.assign_subject("alice", permit(nm(CHILD), vec![operation_selector("get")]));
    let ok = Store::new(
        widgets_catalog(),
        indexed,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    );
    assert!(ok.is_ok());

    let mut visible = Policy::new();
    visible.visible_parents.push(VisibleParent {
        subject: text("alice"),
        scope: nm(TEAM),
    });
    assert!(Store::new(catalog, visible, Projection::Direct).is_ok());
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
    let forward = next.capability_diff(Some(&first), &roles);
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

    let back = first.capability_diff(Some(&next), &roles);
    assert_eq!(
        back.roles[0]
            .lost
            .iter()
            .map(|k| k.as_bytes())
            .collect::<Vec<_>>(),
        vec![b"widgets.list".as_slice()]
    );
    assert!(back.roles[0].gained.is_empty());

    assert_eq!(
        next.expand_role(&roles[0]).unwrap(),
        ["widgets.get", "widgets.list"].map(text)
    );
    let nameless = Role::new("", vec![read_selector()]);
    let refused = next.expand_role(&nameless).err();
    assert_eq!(refused, Some(PolicyError::InvalidRole));
}

#[test]
fn policy_registration_errors_fail_closed() {
    assert_eq!(
        permit(Name::root(), vec![read_selector()]).when("").err(),
        Some(PolicyError::InvalidPredicate)
    );
    for (label, policy, expected) in [
        (
            "duplicate role",
            {
                let mut p = Policy::new();
                p.roles.push(Role::new("viewer", vec![read_selector()]));
                p.roles.push(Role::new("viewer", vec![read_selector()]));
                p
            },
            PolicyError::InvalidRole,
        ),
        (
            "empty role name",
            {
                let mut p = Policy::new();
                p.roles.push(Role::new("", vec![read_selector()]));
                p
            },
            PolicyError::InvalidRole,
        ),
        (
            "empty recipient",
            {
                let mut p = Policy::new();
                p.roles.push(Role::new("viewer", vec![read_selector()]));
                p.assign_subject("", permit(Name::root(), vec![read_selector()]));
                p
            },
            PolicyError::InvalidSubject,
        ),
        (
            "membership of no group",
            drafted(|p| {
                p.memberships.push(Membership {
                    group: text(""),
                    subject: text("alice"),
                })
            }),
            PolicyError::InvalidSubject,
        ),
        (
            "membership of no subject",
            drafted(|p| {
                p.memberships.push(Membership {
                    group: text("staff"),
                    subject: text(""),
                })
            }),
            PolicyError::InvalidSubject,
        ),
        (
            "a scope visible to nobody",
            drafted(|p| {
                p.visible_parents.push(VisibleParent {
                    subject: text(""),
                    scope: nm(TEAM),
                })
            }),
            PolicyError::InvalidSubject,
        ),
        (
            "a grant of no roles",
            drafted(|p| {
                let grant = Grant::permit(Name::root(), Selection::Roles(vec![]));
                p.assign_subject("alice", grant)
            }),
            PolicyError::EmptySelection,
        ),
        (
            "a type evaluated as written that the service does not have",
            drafted(|p| p.as_written_types.push(text("widgets.example/Gadget"))),
            PolicyError::InvalidResourceType,
        ),
    ] {
        assert_eq!(
            authz::store::Store::new(widgets_catalog(), policy, Projection::Direct)
                .and_then(|store| Server::register(
                    store,
                    Handlers::none(),
                    ErrorPolicy::FailClosed
                ))
                .err(),
            Some(expected),
            "{label}"
        );
    }
}

fn drafted(edit: impl Fn(&mut Policy)) -> Policy {
    let mut policy = Policy::new();
    edit(&mut policy);
    policy
}

/// §3.4: a second spelling of a widget needs no lookup before the policy only
/// while no rule sits at or below the widget.
#[test]
fn a_type_evaluated_as_written_takes_rules_only_above_it() {
    let rule = |scope: Name, forbids: bool| {
        let policy = drafted(|p| {
            p.as_written_types.push(text(TYPE));
            let get = || vec![operation_selector("get")];
            // Her own permit names its scope, so she may learn of a forbid.
            p.assign_subject("alice", permit(scope.clone(), get()));
            if forbids {
                p.assign_subject("alice", forbid(scope.clone(), get()));
            }
        });
        indexed(widgets_catalog(), policy).err()
    };
    for forbids in [false, true] {
        for above in ["companies/A", TEAM] {
            assert_eq!(rule(nm(above), forbids), None, "{above}");
        }
        assert_eq!(rule(Name::root(), forbids), None);
        assert_eq!(rule(nm(CHILD), forbids), Some(PolicyError::InvalidScope));
    }
}

/// §3.6: a boundary is at a level of the hierarchy, not at one resource.
#[test]
fn a_boundary_is_declared_for_a_level_that_its_key_has() {
    let bounded = |key: &str, level: authz::Pattern| {
        let policy = drafted(|p| {
            p.boundaries.push(Boundary {
                key: text(key),
                level: level.clone(),
            })
        });
        indexed(widgets_catalog(), policy).err()
    };
    let team = || pattern(&["companies", "{company}", "teams", "{team}"]);
    let widget = || pattern(&[&team_text(), "widgets", "{widget}"]);
    let deeper = pattern(&[&team_text(), "widgets", "{widget}", "parts", "{part}"]);
    let elsewhere = pattern(&["folders", "{folder}"]);
    let invalid = Some(PolicyError::InvalidPrivacy);
    assert_eq!(bounded("widgets.get", team()), None);
    assert_eq!(bounded("widgets.get", widget()), None);
    assert_eq!(bounded("widgets.list", team()), None);
    assert_eq!(bounded("widgets.list", widget()), invalid);
    assert_eq!(bounded("widgets.get", deeper), invalid);
    assert_eq!(bounded("widgets.get", elsewhere), invalid);
    assert_eq!(bounded("widgets.retired", team()), invalid);

    // What a wildcard Get may return is a range in which some IDs are fixed.
    let wildcard = standard(&["team"]);
    let descriptors = build_service(
        "GetWidget",
        wildcard,
        &[name_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
    );
    let rpc = "etag.v1.WidgetService/GetWidget";
    let mut handlers = suite_handlers();
    handlers.wildcard_gets.push(text(rpc));
    let reader =
        drafted(|p| p.assign_subject("alice", permit(nm(TEAM), vec![operation_selector("get")])));
    let store = indexed(catalog(&descriptors, "etag.v1.WidgetService"), reader).unwrap();
    let server = Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap();
    let get = call(rpc, bytes_field(1, b"companies/A/teams/-/widgets/w1"));
    let pin = server.pin(&caller(), "r1").unwrap();
    let Ok(Step::Pending(pending)) = pin.authorize(get.as_call()) else {
        panic!("a wildcard Get must be resolved")
    };
    let authz::server::Obligation::Resolve { candidates, .. } = pending.obligation() else {
        panic!("expected the candidates of the Get")
    };
    assert_eq!(bounded("widgets.get", candidates.clone()), invalid);
}

fn team_text() -> String {
    text("companies/{company}/teams/{team}")
}

#[test]
fn an_empty_policy_denies_a_declared_method() {
    let server = Server::new(get_catalog(), Policy::new()).unwrap();
    let status = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(get_call(CHILD).as_call()))
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
}

/// Alice belongs to a group that is forbidden to update one widget. The rule
/// is nameable, and so needs no boundary, only if she can see that widget.
fn group_forbid_accepted(configure: impl Fn(&mut Policy)) -> bool {
    use authz::policy::{Assignment, Membership, Recipient};
    let mut policy = Policy::new();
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
        suite_catalog(),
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
        |policy| policy.assign_subject("alice", reader())
    ));
    assert!(!group_forbid_accepted(|policy| {
        let mut grant = reader();
        grant = grant.with_ceiling(update_only());
        policy.assign_subject("alice", grant);
    }));
    assert!(!group_forbid_accepted(|policy| {
        policy.assign_subject("alice", reader());
        policy.ceilings.push(ScopedCeiling {
            scope: nm("companies/A"),
            ceiling: update_only(),
        });
    }));
}

#[test]
fn a_directly_held_permit_names_its_own_scope() {
    assert!(group_forbid_accepted(|policy| policy.assign_subject(
        "alice",
        permit(nm(CHILD), vec![operation_selector("update")])
    )));
}
