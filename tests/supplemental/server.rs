use authz::Name;
use authz::descriptor::Catalog;
use authz::policy::{ErrorPolicy, Facts, Grant, Selection, Selector};
use authz::request::Gateway;
use authz::server::{Code, Effect, Handlers, Obligation, Presence, Server, Status, Step};
use authz::store::{Policy, Role};

use crate::support::desc::*;
use crate::support::*;

fn handful(grant: Grant) -> Policy {
    let mut policy = Policy::empty();
    policy.assign("alice", grant);
    policy
}

#[test]
fn standard_get_enforces_scope_and_read_lifecycle() {
    let widgets = widgets_catalog();
    let server = server_with(widgets, viewer_policy(nm(TEAM)));
    let gate = server.authorize(&caller(), &get_call(CHILD), "r7").unwrap();
    let Step::Read(read) = gate.begin() else {
        panic!("Get requires an observation");
    };
    assert_eq!(read.target().to_bytes(), CHILD.as_bytes());
    assert_eq!(read.revision().as_bytes(), b"r7");
    assert_eq!(read.subject_context().as_bytes(), b"alice/session-1");
    assert!(read.predicates().is_empty());
    assert!(read.evaluations().is_empty());
    let done = read
        .finish(observation(
            &nm(CHILD),
            "r7",
            Presence::Member(Facts::unknown()),
        ))
        .unwrap();
    assert!(matches!(done.effects(), [Effect::Read(name)] if *name == nm(CHILD)));
    assert!(done.failed_requests().is_empty());

    for row in [Presence::Absent, Presence::NonMember] {
        let gate = server.authorize(&caller(), &get_call(CHILD), "r7").unwrap();
        let Step::Read(read) = gate.begin() else {
            panic!()
        };
        let status = read
            .finish(observation(&nm(CHILD), "r7", row))
            .err()
            .unwrap();
        assert_eq!(status.code, Code::NotFound);
    }

    let gate = server.authorize(&caller(), &get_call(CHILD), "r7").unwrap();
    let Step::Read(read) = gate.begin() else {
        panic!()
    };
    assert_eq!(
        read.finish(observation(&nm(CHILD), "r8", member()))
            .err()
            .unwrap()
            .code,
        Code::ServerFault
    );

    let status = server
        .authorize(&caller(), &get_call(OTHER), "r7")
        .err()
        .unwrap();
    assert_eq!(status.code, Code::PermissionDenied);
    assert_eq!(status.domain.as_bytes(), b"widgets.example");
    assert_eq!(status.reason.as_bytes(), b"PERMISSION_DENIED");
    assert_eq!(status.permission.as_bytes(), b"widgets.get");
    assert_eq!(status.resource.as_bytes(), OTHER.as_bytes());
    assert_eq!(
        status.message.as_bytes(),
        format!("Permission 'widgets.get' denied on resource '{OTHER}' (or it might not exist).")
            .as_bytes()
    );

    let list = server
        .authorize(
            &caller(),
            &call(LIST, bytes_field(1, TEAM.as_bytes())),
            "r7",
        )
        .unwrap();
    match list.begin() {
        Step::Complete(outcome) => {
            assert!(matches!(outcome.effects(), [Effect::List(name)] if *name == nm(TEAM)));
        }
        Step::Read(_) => panic!("uniform List completes without a row read"),
    }
}

#[test]
fn wildcard_list_uses_universal_coverage_and_restricted_credentials() {
    let widgets = widgets_catalog();
    let wildcard = "companies/A/teams/-";
    let list = bytes_field(1, wildcard.as_bytes());
    let call = call(LIST, list);
    let root = server_with(widgets, viewer_policy(Name::root()));
    assert!(root.authorize(&caller(), &call, "r1").is_ok());
    let team = server_with(widgets_catalog(), viewer_policy(nm(TEAM)));
    assert_eq!(
        team.authorize(&caller(), &call, "r1").err().unwrap().code,
        Code::PermissionDenied
    );
    let mut read_only = caller();
    read_only.credential = read_only_ceiling();
    assert!(root.authorize(&read_only, &call, "r1").is_ok());
}

#[test]
fn custom_methods_are_authorized_by_their_declared_requirements() {
    let catalog = suite_catalog();
    let mut policy = Policy::empty();
    policy.roles.push(Role::new(
        "inspector",
        vec![
            Selector::operation(TYPE, "inspect"),
            Selector::operation(TYPE, "compare"),
        ],
    ));
    policy.assign(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("inspector")])),
    );
    let server = server_with(catalog, policy);
    let request = call(
        SUITE_INSPECT,
        concat(&[
            message_field(2, &bytes_field(1, CHILD.as_bytes())),
            bytes_field(3, OTHER.as_bytes()),
        ]),
    );
    let gate = server
        .authorize(&caller(), &request, "r1")
        .expect("a custom method with both requirements granted must proceed");
    assert!(matches!(gate.begin(), Step::Read(_) | Step::Complete(_)));

    // Removing one requirement's grant must deny without a row read.
    let mut partial = Policy::empty();
    partial.roles.push(Role::new(
        "inspector",
        vec![Selector::operation(TYPE, "inspect")],
    ));
    partial.assign(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("inspector")])),
    );
    let server = server_with(suite_catalog(), partial);
    assert_eq!(
        server
            .authorize(&caller(), &request, "r1")
            .err()
            .unwrap()
            .code,
        Code::PermissionDenied
    );
}

#[test]
fn field_guards_are_enforced_on_standard_writes() {
    // Omitted update mask writes the populated guarded display_name field.
    let update = concat(&[message_field(
        1,
        &concat(&[
            bytes_field(1, CHILD.as_bytes()),
            bytes_field(2, b"new display name"),
        ]),
    )]);
    let mut unguarded = Policy::empty();
    unguarded.roles.push(Role::new(
        "writer",
        vec![Selector::operation(TYPE, "update")],
    ));
    unguarded.assign(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("writer")])),
    );
    let server = server_with(suite_catalog(), unguarded);
    let result = server.authorize(&caller(), &call(SUITE_UPDATE, update.clone()), "r1");
    assert_eq!(
        result.err().map(|status| status.code),
        Some(Code::PermissionDenied),
        "guarded field was written without setDisplayName"
    );

    // Granting the guard operation must make the same write proceed.
    let mut guarded = Policy::empty();
    guarded.roles.push(Role::new(
        "writer",
        vec![
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "setDisplayName"),
        ],
    ));
    guarded.assign(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("writer")])),
    );
    let server = server_with(suite_catalog(), guarded);
    assert!(
        server
            .authorize(&caller(), &call(SUITE_UPDATE, update), "r1")
            .is_ok()
    );
}

#[test]
fn create_with_a_guarded_field_requires_the_guard() {
    let request = concat(&[
        bytes_field(1, TEAM.as_bytes()),
        message_field(
            2,
            &concat(&[bytes_field(1, CHILD.as_bytes()), bytes_field(5, b"owner")]),
        ),
    ]);
    let policy = handful(permit(
        Name::root(),
        vec![Selector::operation(TYPE, "create")],
    ));
    let server = server_with(suite_catalog(), policy);
    assert_eq!(
        server
            .authorize(&caller(), &call(SUITE_CREATE, request), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied)
    );
}

#[test]
fn batch_get_checks_every_item_atomically() {
    let requests = batch_get_body(&[CHILD, OTHER]);
    let deny_other = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    assert_eq!(
        deny_other
            .authorize(&caller(), &call(SUITE_BATCH_GET, requests.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied)
    );
    let allow_all = server_with(suite_catalog(), viewer_policy(Name::root()));
    assert!(
        allow_all
            .authorize(&caller(), &call(SUITE_BATCH_GET, requests), "r1")
            .is_ok()
    );
}

#[test]
fn upsert_requires_create_on_the_parent_only_when_allow_missing() {
    let body = suite_update_binary(CHILD, true, &[]);
    let update_only = handful(permit(
        Name::root(),
        vec![Selector::operation(TYPE, "update")],
    ));
    let server = server_with(suite_catalog(), update_only);
    assert_eq!(
        server
            .authorize(&caller(), &call(SUITE_UPDATE, body.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied)
    );
    let both = handful(permit(
        Name::root(),
        vec![
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "create"),
        ],
    ));
    let server = server_with(suite_catalog(), both);
    assert!(
        server
            .authorize(&caller(), &call(SUITE_UPDATE, body), "r1")
            .is_ok()
    );
    let no_upsert = suite_update_binary(CHILD, false, &[]);
    let server = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![Selector::operation(TYPE, "update")],
        )),
    );
    assert!(
        server
            .authorize(&caller(), &call(SUITE_UPDATE, no_upsert), "r1")
            .is_ok()
    );
}

#[test]
fn read_only_credentials_exclude_mutating_methods() {
    let catalog = suite_catalog();
    let role = Role::new(
        "all",
        vec![
            Selector::class(TYPE, authz::descriptor::AccessClass::Read),
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "create"),
        ],
    );
    let mut policy = Policy::empty();
    policy.roles.push(role);
    policy.assign(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("all")])),
    );
    let server = server_with(catalog, policy);
    let mut read_only = caller();
    read_only.credential = read_only_ceiling();
    assert!(
        server
            .authorize(&read_only, &suite_get_call(CHILD), "r1")
            .is_ok()
    );
    let body = suite_update_binary(CHILD, false, &[]);
    assert_eq!(
        server
            .authorize(&read_only, &call(SUITE_UPDATE, body), "r1")
            .err()
            .unwrap()
            .code,
        Code::PermissionDenied
    );
    assert_eq!(
        server
            .authorize(&caller(), &get_call(CHILD), "r1")
            .err()
            .unwrap()
            .code,
        Code::PermissionDenied
    );
}

#[test]
fn handler_policy_methods_require_registration_and_expose_an_obligation() {
    let catalog = Catalog::interpret(
        &desc::build_service(
            "GetWidget",
            desc::handler_policy("inspect_policy"),
            &[desc::name_request_field()],
            "Widget",
            &[],
            &[],
            vec![],
            &[],
        ),
        "etag.v1.WidgetService",
    )
    .unwrap();
    let policy = Policy::empty();
    assert_eq!(
        Server::register(
            Catalog::interpret(
                &desc::build_service(
                    "GetWidget",
                    desc::handler_policy("inspect_policy"),
                    &[desc::name_request_field()],
                    "Widget",
                    &[],
                    &[],
                    vec![],
                    &[],
                ),
                "etag.v1.WidgetService",
            )
            .unwrap(),
            Policy::empty(),
            authz::context::Projection::Direct,
            Handlers::none(),
            ErrorPolicy::FailClosed,
        )
        .err(),
        Some(authz::policy::PolicyError::MissingHandler)
    );
    let mut handlers = Handlers::none();
    handlers.policies.push(text("inspect_policy"));
    let server = Server::register(
        catalog,
        policy,
        authz::context::Projection::Direct,
        handlers,
        ErrorPolicy::FailClosed,
    )
    .unwrap();
    let gate = server
        .authorize(
            &caller(),
            &call(
                "etag.v1.WidgetService/GetWidget",
                suite_get_call_bytes(CHILD),
            ),
            "r1",
        )
        .unwrap();
    assert!(matches!(
        gate.obligations(),
        [Obligation::HandlerPolicy(name)] if name.as_bytes() == b"inspect_policy"
    ));
    match gate.begin() {
        Step::Complete(outcome) => {
            assert!(matches!(outcome.effects(), [Effect::NoChange]));
        }
        Step::Read(_) => panic!("handler policy completes immediately"),
    }
}

#[test]
fn status_constructors_have_stable_reason_and_empty_resource() {
    let domain = text(DOMAIN);
    for (code, reason, status) in [
        (
            Code::InvalidArgument,
            "INVALID_ARGUMENT",
            Status::invalid_argument(&domain),
        ),
        (Code::NotFound, "NOT_FOUND", Status::not_found(&domain)),
        (
            Code::AlreadyExists,
            "ALREADY_EXISTS",
            Status::already_exists(&domain),
        ),
        (
            Code::FailedPrecondition,
            "FAILED_PRECONDITION",
            Status::failed_precondition(&domain),
        ),
        (Code::Aborted, "ABORTED", Status::aborted(&domain)),
        (
            Code::Unimplemented,
            "UNIMPLEMENTED",
            Status::unimplemented(&domain),
        ),
        (
            Code::Unavailable,
            "UNAVAILABLE",
            Status::unavailable(&domain),
        ),
    ] {
        assert_eq!(status.code, code);
        assert_eq!(status.reason.as_bytes(), reason.as_bytes());
        assert_eq!(status.domain.as_bytes(), DOMAIN.as_bytes());
        assert!(status.permission.is_empty());
        assert!(status.resource.is_empty());
        assert!(!status.message.is_empty());
    }
}

#[test]
fn gateway_normalization_is_usable_without_a_server() {
    let gateway = Gateway::parse(&text("GET"), &text("rpc"), &text("/v1/{name}")).unwrap();
    let result = gateway.normalize(&text("GET"), &text("/v1/widgets"), &[], &[]);
    assert!(result.ok);
    assert_eq!(result.request[0].1.as_bytes(), b"widgets");
}

fn writer_policy(operations: &[&str]) -> Policy {
    let role = Role::new(
        "writer",
        operations.iter().map(|op| operation_selector(op)).collect(),
    );
    let mut policy = Policy::empty();
    policy.roles.push(role);
    policy.assign(
        "alice",
        Grant::permit(Name::root(), Selection::Roles(vec![text("writer")])),
    );
    policy
}

#[test]
fn batch_update_authorizes_each_item_atomically() {
    let second = "companies/A/teams/B/widgets/w2";
    let body = batch_update_body(
        &[
            update_body(CHILD, &[], None, false),
            update_body(second, &[], None, false),
        ],
        None,
        false,
    );
    let allow = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![Selector::operation(TYPE, "update")],
        )),
    );
    let gate = allow
        .authorize(&caller(), &call(SUITE_BATCH_UPDATE, body.clone()), "r1")
        .expect("batch update with covering grant must proceed");
    match gate.begin() {
        Step::Complete(outcome) => {
            assert!(matches!(
                outcome.effects(),
                [Effect::Write(a), Effect::Write(b)]
                    if a == &nm(CHILD) && b == &nm(second)
            ));
        }
        Step::Read(_) => panic!("batch update completes without row reads"),
    }

    let scoped = server_with(
        suite_catalog(),
        handful(permit(nm(TEAM), vec![Selector::operation(TYPE, "update")])),
    );
    let denied = batch_update_body(
        &[
            update_body(CHILD, &[], None, false),
            update_body(OTHER, &[], None, false),
        ],
        None,
        false,
    );
    assert_eq!(
        scoped
            .authorize(&caller(), &call(SUITE_BATCH_UPDATE, denied), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied)
    );
}

#[test]
fn batch_update_upsert_requires_create_on_each_parent() {
    // Per-item and hoisted allow_missing both trigger widgets.create on the
    // parent only when the caller sets allow_missing.
    let per_item_upsert = batch_update_body(&[update_body(CHILD, &[], None, true)], None, false);
    let hoisted_upsert = batch_update_body(&[update_body(CHILD, &[], None, false)], None, true);
    let update_only = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![Selector::operation(TYPE, "update")],
        )),
    );
    for body in [per_item_upsert.clone(), hoisted_upsert.clone()] {
        assert_eq!(
            update_only
                .authorize(&caller(), &call(SUITE_BATCH_UPDATE, body), "r1")
                .err()
                .map(|status| status.code),
            Some(Code::PermissionDenied)
        );
    }
    let both = server_with(
        suite_catalog(),
        handful(permit(
            Name::root(),
            vec![
                Selector::operation(TYPE, "update"),
                Selector::operation(TYPE, "create"),
            ],
        )),
    );
    for body in [per_item_upsert, hoisted_upsert] {
        assert!(
            both.authorize(&caller(), &call(SUITE_BATCH_UPDATE, body), "r1")
                .is_ok()
        );
    }
}

#[test]
fn field_guards_respect_update_masks_and_ones_of() {
    let populated = vec![
        bytes_field(2, b"new display name"),
        bytes_field(3, b"new summary"),
    ];
    let update_only = server_with(suite_catalog(), writer_policy(&["update"]));

    let summary_mask = update_body(CHILD, &populated, Some(&["summary"]), false);
    assert_eq!(
        update_only
            .authorize(&caller(), &call(SUITE_UPDATE, summary_mask.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "mask writing summary requires setSummary"
    );
    let summary_guard = server_with(suite_catalog(), writer_policy(&["update", "setSummary"]));
    assert!(
        summary_guard
            .authorize(&caller(), &call(SUITE_UPDATE, summary_mask), "r1")
            .is_ok()
    );

    let display_mask = update_body(CHILD, &populated, Some(&["display_name"]), false);
    assert_eq!(
        summary_guard
            .authorize(&caller(), &call(SUITE_UPDATE, display_mask.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "mask writing display_name requires setDisplayName"
    );
    let display_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "setDisplayName"]),
    );
    assert!(
        display_guard
            .authorize(&caller(), &call(SUITE_UPDATE, display_mask), "r1")
            .is_ok()
    );

    // A present empty mask writes nothing, so no guard is needed.
    let empty_mask = update_body(CHILD, &populated, Some(&[]), false);
    assert!(
        update_only
            .authorize(&caller(), &call(SUITE_UPDATE, empty_mask), "r1")
            .is_ok()
    );

    // A wildcard mask rewrites every writable field, including guards.
    let wildcard_mask = update_body(CHILD, &[], Some(&["*"]), false);
    assert_eq!(
        update_only
            .authorize(&caller(), &call(SUITE_UPDATE, wildcard_mask), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "a wildcard mask requires every triggered guard"
    );

    // Selecting a oneof arm on Update may clear its guarded sibling.
    let clear_sibling = update_body(CHILD, &[], Some(&["slot"]), false);
    assert_eq!(
        update_only
            .authorize(&caller(), &call(SUITE_UPDATE, clear_sibling.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "selecting slot may clear the guarded owner arm"
    );
    let owner_guard = server_with(suite_catalog(), writer_policy(&["update", "setOwner"]));
    assert!(
        owner_guard
            .authorize(&caller(), &call(SUITE_UPDATE, clear_sibling), "r1")
            .is_ok()
    );
}

#[test]
fn field_guards_cover_nested_messages_maps_and_upserts() {
    let update_only = server_with(suite_catalog(), writer_policy(&["update"]));

    let metadata = bytes_field(1, b"reviewer");
    let nested = update_body(CHILD, &[message_field(8, &metadata)], None, false);
    assert_eq!(
        update_only
            .authorize(&caller(), &call(SUITE_UPDATE, nested.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "nested metadata.review_owner requires setReviewer"
    );
    let reviewer_guard = server_with(suite_catalog(), writer_policy(&["update", "setReviewer"]));
    assert!(
        reviewer_guard
            .authorize(&caller(), &call(SUITE_UPDATE, nested), "r1")
            .is_ok()
    );

    let item = bytes_field(1, b"item owner");
    let entry = map_entry("k", &item);
    for mask in [None, Some(&["items"][..])] {
        let body = update_body(CHILD, &[message_field(6, &entry)], mask, false);
        assert_eq!(
            update_only
                .authorize(&caller(), &call(SUITE_UPDATE, body.clone()), "r1")
                .err()
                .map(|status| status.code),
            Some(Code::PermissionDenied),
            "map item owner requires setItemOwner"
        );
        let owner_guard = server_with(
            suite_catalog(),
            writer_policy(&["update", "setItemOwner", "setItemLabel"]),
        );
        assert!(
            owner_guard
                .authorize(&caller(), &call(SUITE_UPDATE, body), "r1")
                .is_ok()
        );
    }

    let labeled_item = bytes_field(2, b"item label");
    let labeled_entry = map_entry("k", &labeled_item);
    let labeled = update_body(CHILD, &[message_field(6, &labeled_entry)], None, false);
    let owner_only = server_with(suite_catalog(), writer_policy(&["update", "setItemOwner"]));
    assert_eq!(
        owner_only
            .authorize(&caller(), &call(SUITE_UPDATE, labeled.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "map item label requires setItemLabel"
    );
    let label_guard = server_with(suite_catalog(), writer_policy(&["update", "setItemLabel"]));
    assert_eq!(
        label_guard
            .authorize(&caller(), &call(SUITE_UPDATE, labeled.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "replacing the map also requires setItemOwner"
    );
    let both_item_guards = server_with(
        suite_catalog(),
        writer_policy(&["update", "setItemLabel", "setItemOwner"]),
    );
    assert!(
        both_item_guards
            .authorize(&caller(), &call(SUITE_UPDATE, labeled), "r1")
            .is_ok()
    );

    let masked_item = update_body(
        CHILD,
        &[message_field(6, &labeled_entry)],
        Some(&["items"]),
        false,
    );
    assert_eq!(
        label_guard
            .authorize(&caller(), &call(SUITE_UPDATE, masked_item), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "masked populated collection replacement still triggers element guards"
    );

    let access_policy = message_field(1, &bytes_field(1, b"reader owner"));
    let reader_owner = update_body(CHILD, &[message_field(9, &access_policy)], None, false);
    assert_eq!(
        update_only
            .authorize(&caller(), &call(SUITE_UPDATE, reader_owner.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "oneof reader.owner requires setReaderOwner"
    );
    let reader_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "setReaderOwner"]),
    );
    assert!(
        reader_guard
            .authorize(&caller(), &call(SUITE_UPDATE, reader_owner), "r1")
            .is_ok()
    );

    // An upsert writes populated fields even under an explicit mask.
    let upsert = update_body(
        CHILD,
        &[bytes_field(2, b"display")],
        Some(&["summary"]),
        true,
    );
    let no_display_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "create", "setSummary"]),
    );
    assert_eq!(
        no_display_guard
            .authorize(&caller(), &call(SUITE_UPDATE, upsert.clone()), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "upsert union writes display_name and requires setDisplayName"
    );
    let full_guard = server_with(
        suite_catalog(),
        writer_policy(&["update", "create", "setSummary", "setDisplayName"]),
    );
    assert!(
        full_guard
            .authorize(&caller(), &call(SUITE_UPDATE, upsert), "r1")
            .is_ok()
    );
}

#[test]
fn create_with_a_guarded_field_allows_when_the_guard_is_granted() {
    let request = concat(&[
        bytes_field(1, TEAM.as_bytes()),
        message_field(
            2,
            &concat(&[bytes_field(1, CHILD.as_bytes()), bytes_field(5, b"owner")]),
        ),
    ]);
    let policy = handful(permit(
        Name::root(),
        vec![
            Selector::operation(TYPE, "create"),
            Selector::operation(TYPE, "setOwner"),
        ],
    ));
    let server = server_with(suite_catalog(), policy);
    assert!(
        server
            .authorize(&caller(), &call(SUITE_CREATE, request), "r1")
            .is_ok()
    );
}

#[test]
fn aliases_resolve_before_enforcement_and_echo_the_supplied_spelling() {
    let alias = "aliases/w1";
    let alias_resolution = authz::server::Alias {
        supplied: nm(alias),
        resolved: Some(nm(CHILD)),
        own_resource: false,
        readable_now: true,
    };
    let allowed = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    let gate = allowed
        .authorize_with_aliases(
            &caller(),
            &call(SUITE_GET, bytes_field(1, alias.as_bytes())),
            "r1",
            std::slice::from_ref(&alias_resolution),
        )
        .expect("resolved alias should authorize at its canonical target");
    match gate.begin() {
        Step::Read(read) => assert_eq!(read.target().to_bytes(), CHILD.as_bytes()),
        Step::Complete(_) => panic!("Get requires a read demand"),
    }
    assert!(
        allowed
            .authorize(
                &caller(),
                &call(SUITE_GET, bytes_field(1, alias.as_bytes())),
                "r1"
            )
            .is_err()
    );

    let denied = server_with(suite_catalog(), viewer_policy(nm("companies/Z")));
    let status = denied
        .authorize_with_aliases(
            &caller(),
            &call(SUITE_GET, bytes_field(1, alias.as_bytes())),
            "r1",
            std::slice::from_ref(&alias_resolution),
        )
        .err()
        .unwrap();
    assert_eq!(status.code, Code::PermissionDenied);
    assert_eq!(status.resource.as_bytes(), alias.as_bytes());

    // Upsert parent derivation and field-guard parent checks use the resolved
    // canonical name, while a malformed canonical alias fails closed.
    let both = handful(permit(
        Name::root(),
        vec![
            Selector::operation(TYPE, "update"),
            Selector::operation(TYPE, "create"),
            Selector::operation(TYPE, "setDisplayName"),
        ],
    ));
    let upsert_server = server_with(suite_catalog(), both);
    let body = update_body(alias, &[bytes_field(2, b"display")], None, true);
    assert!(
        upsert_server
            .authorize_with_aliases(
                &caller(),
                &call(SUITE_UPDATE, body),
                "r1",
                std::slice::from_ref(&alias_resolution)
            )
            .is_ok()
    );
    let malformed = authz::server::Alias {
        supplied: nm("aliases/bad"),
        resolved: Some(nm("companies/A/teams")),
        own_resource: true,
        readable_now: true,
    };
    assert_eq!(
        upsert_server
            .authorize_with_aliases(
                &caller(),
                &call(SUITE_GET, bytes_field(1, b"aliases/bad")),
                "r1",
                &[malformed]
            )
            .err()
            .map(|status| status.code),
        Some(Code::ServerFault)
    );
}

/// A parent requirement drops a pattern's trailing collection and ID, or only
/// the trailing literal of an AIP-156 singleton (§4.2).
#[test]
fn the_parent_of_a_singleton_is_the_resource_above_its_literal() {
    let widget = message_def(
        "Widget",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options(TYPE, "companies/{company}/teams/{team}/settings", "widgets"),
        )],
    );
    let descriptor = build_service_with_widget(
        widget,
        "InspectWidget",
        requirements(&[requirement(1, "inspect", Some("parent"), Some(TYPE), &[])]),
        &[parent_request_field()],
        "Widget",
        &[],
        &[],
        vec![],
        &[],
        rec(3, &service_options(DOMAIN, true)),
    );
    let catalog =
        Catalog::interpret(&descriptor, "etag.v1.WidgetService").expect("singleton descriptor");
    let patterns = &catalog
        .key("widgets.inspect")
        .expect("declared key")
        .patterns;
    assert_eq!(patterns.len(), 1);
    assert!(patterns[0].matches(&nm(TEAM)));
    assert!(!patterns[0].matches(&nm("companies/A/teams/B/settings")));

    let mut policy = Policy::empty();
    policy.assign(
        "alice",
        Grant::permit(
            nm(TEAM),
            Selection::Selectors(vec![Selector::operation(TYPE, "inspect")]),
        ),
    );
    let server = server_with(catalog, policy);
    let inspect = |parent: &str| {
        server.authorize(
            &caller(),
            &call(
                "etag.v1.WidgetService/InspectWidget",
                bytes_field(1, parent.as_bytes()),
            ),
            "r1",
        )
    };
    assert!(inspect(TEAM).is_ok(), "the granted team");
    assert!(inspect("companies/A/teams/C").is_err(), "another team");
}

#[test]
fn custom_per_item_requirements_bind_and_condition_each_item() {
    let item = message_def(
        "Item",
        &[
            field_def("name", 1, 9, &[rec(8, &resource_reference(TYPE))]),
            field_def("flag", 2, 8, &[]),
        ],
        &[],
    );
    let input_fields = vec![
        parent_request_field(),
        repeated_field_def("requests", 2, 11, &[str_field(6, ".etag.v1.Item")]),
    ];
    let authz = requirements(&[
        requirement(1, "inspect", Some("parent"), Some(TYPE), &[]),
        requirement(
            1,
            "get",
            Some("requests[].name"),
            Some(TYPE),
            &[str_field(6, "requests[].flag")],
        ),
    ]);
    let descriptor = build_service(
        "GetWidget",
        authz,
        &input_fields,
        "Widget",
        std::slice::from_ref(&item),
        &[],
        vec![],
        &[],
    );
    {
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService")
            .expect("custom per-item descriptor");
        let method = catalog
            .method("etag.v1.WidgetService/GetWidget")
            .expect("custom method");
        assert!(method.requirements[1].binding.per_item);
    }

    let item_bytes = |name: &str, flag: bool| {
        let mut parts = vec![bytes_field(1, name.as_bytes())];
        if flag {
            parts.push(int_field(2, 1));
        }
        concat(&parts)
    };
    let body = |first_flag: bool, second_flag: bool| {
        concat(&[
            bytes_field(1, TEAM.as_bytes()),
            message_field(2, &item_bytes(CHILD, first_flag)),
            message_field(2, &item_bytes(OTHER, second_flag)),
        ])
    };
    let inspect_only = {
        let mut policy = Policy::empty();
        policy.assign(
            "alice",
            Grant::permit(
                Name::root(),
                Selection::Selectors(vec![Selector::operation(TYPE, "inspect")]),
            ),
        );
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService")
            .expect("custom per-item descriptor");
        server_with(catalog, policy)
    };
    let with_child_get = {
        let mut policy = Policy::empty();
        policy.assign(
            "alice",
            Grant::permit(
                Name::root(),
                Selection::Selectors(vec![Selector::operation(TYPE, "inspect")]),
            ),
        );
        policy.assign(
            "alice",
            Grant::permit(
                nm(CHILD),
                Selection::Selectors(vec![Selector::operation(TYPE, "get")]),
            ),
        );
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService")
            .expect("custom per-item descriptor");
        server_with(catalog, policy)
    };
    let rpc = "etag.v1.WidgetService/GetWidget";

    assert_eq!(
        inspect_only
            .authorize(&caller(), &call(rpc, body(true, false)), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied)
    );
    assert!(
        inspect_only
            .authorize(&caller(), &call(rpc, body(false, false)), "r1")
            .is_ok(),
        "inactive per-item condition suppresses the conditional target"
    );
    assert_eq!(
        with_child_get
            .authorize(&caller(), &call(rpc, body(true, true)), "r1")
            .err()
            .map(|status| status.code),
        Some(Code::PermissionDenied),
        "each active item binds its own target"
    );
    assert!(
        with_child_get
            .authorize(&caller(), &call(rpc, body(true, false)), "r1")
            .is_ok(),
        "active CHILD item is covered while OTHER remains inactive"
    );
}

#[test]
fn a_wildcard_search_does_not_drop_another_unresolved_requirement() {
    // §4.3: a residual no handler resolves MUST be denied. Row facts cannot
    // be read for a search over many parents, so the owner rule stays open.
    let rpc = "etag.v1.WidgetService/SearchWidgets";
    let wildcard = str_field(8, "team");
    let response = message_def(
        "SearchWidgetsResponse",
        &[repeated_field_def(
            "widgets",
            1,
            11,
            &[str_field(6, ".etag.v1.Widget")],
        )],
        &[],
    );
    let descriptor = build_service(
        "SearchWidgets",
        concat(&[
            requirements(&[
                requirement(1, "search", Some("parent"), None, &[wildcard]),
                requirement(1, "inspect", Some("other"), None, &[]),
            ]),
            item_filter("search"),
        ]),
        &[
            field_def("parent", 1, 9, &[rec(8, &child_reference(TYPE))]),
            field_def("other", 2, 9, &[rec(8, &resource_reference(TYPE))]),
        ],
        "SearchWidgetsResponse",
        &[response],
        &[],
        vec![],
        &[],
    );
    let refusal = |owner_only: bool, parent: &str| {
        let mut policy = Policy::empty();
        policy.assign(
            "alice",
            permit(nm("companies/A"), vec![operation_selector("search")]),
        );
        let mut inspect = permit(nm(TEAM), vec![operation_selector("inspect")]);
        if owner_only {
            inspect.predicate = Some(text("owner"));
        }
        policy.assign("alice", inspect);
        let mut handlers = Handlers::none();
        handlers.item_filters.push(text(rpc));
        handlers.predicates.push(text("owner"));
        let projection = authz::context::Projection::Indexed {
            maximum: authz::context::Profile::ScopedClaims,
            descendant_budget: None,
        };
        let catalog = Catalog::interpret(&descriptor, "etag.v1.WidgetService").unwrap();
        let server = Server::register(
            catalog,
            policy,
            projection,
            handlers,
            ErrorPolicy::FailClosed,
        )
        .unwrap();
        let body = concat(&[
            bytes_field(1, parent.as_bytes()),
            bytes_field(2, CHILD.as_bytes()),
        ]);
        let status = server.authorize(&caller(), &call(rpc, body), "r1").err()?;
        Some((status.code, status.permission))
    };
    assert!(
        refusal(true, "companies/A/teams/-")
            == Some((Code::PermissionDenied, text("widgets.inspect")))
    );
    // Neither a settled requirement nor one concrete parent is affected.
    assert!(refusal(false, "companies/A/teams/-").is_none());
    assert!(refusal(true, TEAM).is_none());
}

#[test]
fn an_allowed_custom_method_reports_an_absent_row_as_not_found() {
    // §4.3: when the grants already allow the name, its absence is NOT_FOUND.
    let body = concat(&[
        message_field(2, &bytes_field(1, CHILD.as_bytes())),
        bytes_field(3, CHILD.as_bytes()),
    ]);
    let server = server_with(suite_catalog(), viewer_policy(Name::root()));
    let gate = server
        .authorize(&caller(), &call(SUITE_INSPECT, body), "r1")
        .unwrap();
    let Step::Read(read) = gate.begin() else {
        panic!("the row decides existence");
    };
    let absent = observation(&nm(CHILD), "r1", Presence::Absent);
    assert_eq!(read.finish(absent).err().unwrap().code, Code::NotFound);
}
