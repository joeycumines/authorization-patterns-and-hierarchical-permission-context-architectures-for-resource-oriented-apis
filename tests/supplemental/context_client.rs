use authz::client::{Client, ClientError, Offer, RefreshAction, Retention, Unavailable, Verdict};
use authz::context::{
    Context, ContextError, Group, KeySet, Kind, Profile, Projection, Query, Response, Scope,
    Snapshot,
};
use authz::descriptor::{AccessClass, Catalog};

use authz::Name;
use authz::freshness::{ReplicaState, Revision, Source};
use authz::policy::{Boundary, Policy, Role, VisibleParent};
use authz::policy::{Ceiling, ErrorPolicy, Grant, Selection, Selector};
use authz::server::{Alias, Server};

use crate::support::*;

fn indexed_server(policy: Policy) -> Server {
    authz::store::Store::new(
        widgets_catalog(),
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, suite_handlers(), ErrorPolicy::FailClosed))
    .expect("indexed server")
}

fn grant_policy(grant: Grant) -> Policy {
    let mut policy = Policy::new();
    policy.assign_subject("alice", grant);
    policy
}

fn direct_query_server() -> Server {
    server_with(widgets_catalog(), viewer_policy(nm(TEAM)))
}

fn near_limit_catalog() -> Catalog {
    use crate::support::desc::*;
    let widget = message_def(
        "Widget",
        &[field_def("name", 1, 9, &[])],
        &[rec(7, &resource_options(TYPE, "a/{widget}/b", "widgets"))],
    );
    let box_resource = message_def(
        "Box",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options("widgets.example/Box", "a/{box}", "boxes"),
        )],
    );
    let request = message_def(
        "InspectWidgetRequest",
        &[field_def(
            "name",
            1,
            9,
            &[rec(8, &resource_reference(TYPE))],
        )],
        &[],
    );
    let authz = requirements(&[requirement(1, "get", Some("name"), Some(TYPE), &[])]);
    let rpc = rpc_def(
        "InspectWidget",
        ".etag.v1.InspectWidgetRequest",
        ".etag.v1.Widget",
        &[rec(4, &method_options(authz))],
        &[],
    );
    let service = service_def(
        "WidgetService",
        &[rec(3, &service_options(DOMAIN, true))],
        &[rpc],
    );
    let mut files = base_files();
    files.push(proto3_file(
        "api.proto",
        "etag.v1",
        &["authz/v1/annotations.proto", "google/api/resource.proto"],
        &[
            rec(4, &widget),
            rec(4, &box_resource),
            rec(4, &request),
            rec(6, &service),
        ],
    ));
    catalog(&file_set(&files), "etag.v1.WidgetService")
}

fn near_limit_server(anchor: &str) -> Server {
    let scope = Name::parse(anchor).expect("near-limit anchor");
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(scope, vec![Selector::class(TYPE, AccessClass::Read)]),
    );
    authz::store::Store::new(
        near_limit_catalog(),
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, suite_handlers(), ErrorPolicy::FailClosed))
    .expect("near-limit server")
}

#[test]
fn impossible_regions_emit_no_claim_and_no_discovery_witness() {
    let impossible = format!("a/{}", "x".repeat(65_533));
    assert_eq!(impossible.len(), 65_535);
    let server = near_limit_server(&impossible);
    let snap = snapshot_current("v1:auth:1:1", 2_000);
    let at_anchor = Query {
        service: text(DOMAIN),
        anchors: vec![nb(&impossible)],
        maximum: Profile::ScopedClaims,
        floor: None,
    };
    let response = server
        .query_permission_contexts(&caller(), &at_anchor, &snap)
        .expect("Box makes the anchor a resource")
        .into_parts()
        .0;
    assert!(response.key_sets.is_empty());
    assert!(
        response
            .contexts
            .iter()
            .all(|context| context.claims.is_empty())
    );

    let mut client = client_for(near_limit_catalog(), Retention::Single);
    let (query, ticket) = client.dispatch_root().expect("root dispatch");
    let root_response = server
        .query_permission_contexts(&caller(), &query, &snap)
        .expect("root projection")
        .into_parts()
        .0;
    assert!(root_response.key_sets.is_empty());
    assert!(
        client
            .receive(ticket, &root_response, ts(1_000, 0))
            .accepted()
    );
    assert!(
        client
            .at(ts(1_000, 0))
            .discover(&Ceiling::Unrestricted)
            .is_empty()
    );

    let mut ceiling_policy = Policy::new();
    ceiling_policy.assign_subject(
        "alice",
        permit(Name::root(), vec![Selector::class(TYPE, AccessClass::Read)]),
    );
    ceiling_policy.ceilings.push(authz::policy::ScopedCeiling {
        scope: nb(&impossible),
        ceiling: Ceiling::Restricted(vec![]),
    });
    assert!(
        authz::store::Store::new(
            near_limit_catalog(),
            ceiling_policy,
            Projection::Indexed {
                maximum: Profile::ScopedClaims,
                descendant_budget: None,
            },
        )
        .is_ok(),
        "a ceiling that cannot bind the key does not conflict with a broader permit"
    );

    let fitting = format!("a/{}", "x".repeat(65_532));
    assert_eq!(fitting.len(), 65_534);
    let mut fitting_ceiling = Policy::new();
    fitting_ceiling.assign_subject(
        "alice",
        permit(Name::root(), vec![Selector::class(TYPE, AccessClass::Read)]),
    );
    fitting_ceiling.ceilings.push(authz::policy::ScopedCeiling {
        scope: nb(&fitting),
        ceiling: Ceiling::Restricted(vec![]),
    });
    assert!(
        authz::store::Store::new(
            near_limit_catalog(),
            fitting_ceiling,
            Projection::Indexed {
                maximum: Profile::ScopedClaims,
                descendant_budget: None,
            },
        )
        .is_err(),
        "a reachable narrower ceiling rejects a broader permit"
    );
    let fitting_server = near_limit_server(&fitting);
    let fitting_response = fitting_server
        .query_permission_contexts(
            &caller(),
            &Query {
                service: text(DOMAIN),
                anchors: vec![nb(&fitting)],
                maximum: Profile::ScopedClaims,
                floor: None,
            },
            &snap,
        )
        .expect("valid near-limit anchor")
        .into_parts()
        .0;
    assert!(
        fitting_response
            .contexts
            .iter()
            .flat_map(|context| context.claims.iter())
            .any(|claim| claim.kind == Kind::Allow)
    );
    assert!(
        fitting_response
            .key_sets
            .iter()
            .flat_map(|set| set.keys.iter())
            .any(|key| key.as_bytes() == b"widgets.get")
    );

    let mut fitting_client = client_for(near_limit_catalog(), Retention::Single);
    let (root, fitting_ticket) = fitting_client.dispatch_root().expect("root dispatch");
    let fitting_root = fitting_server
        .query_permission_contexts(&caller(), &root, &snap)
        .expect("root projection")
        .into_parts()
        .0;
    assert!(
        fitting_client
            .receive(fitting_ticket, &fitting_root, ts(1_000, 0))
            .accepted()
    );
    assert!(
        fitting_client
            .at(ts(1_000, 0))
            .discover(&Ceiling::Unrestricted)
            .iter()
            .any(|entry| entry.rpc() == "etag.v1.WidgetService/InspectWidget")
    );
}

fn nb(value: &str) -> Name {
    Name::parse(value).expect("valid test name")
}

#[test]
fn direct_projection_round_trips_stamps_and_profiles() {
    let server = direct_query_server();
    let etag = server.descriptor_etag();
    let q = query_for(&[TEAM], Profile::ScopedClaims);
    let snapshot = Snapshot {
        source: Source::current("v1:auth:1:1").unwrap(),
        proof_expiry: ts(500, 0),
        session_expiry: ts(300, 0),
    };
    let response = server
        .query_permission_contexts(&caller(), &q, &snapshot)
        .expect("context query")
        .into_parts()
        .0;
    assert_eq!(response.stamp.service.as_bytes(), b"widgets.example");
    assert_eq!(response.stamp.descriptor_etag.as_bytes(), etag.as_bytes());
    assert_eq!(response.stamp.subject.as_bytes(), b"alice/session-1");
    assert_eq!(response.stamp.token.as_bytes(), b"v1:auth:1:1");
    assert!(response.stamp.expires == ts(300, 0));
    assert!(response.profile == Profile::GrantShaped);
    assert_eq!(response.contexts.len(), 1);
    assert_eq!(
        response.contexts[0].anchor.as_str().as_bytes(),
        TEAM.as_bytes()
    );
    assert_eq!(response.contexts[0].requested_anchors.len(), 1);
    assert_eq!(
        response.contexts[0].requested_anchors[0]
            .as_str()
            .as_bytes(),
        TEAM.as_bytes()
    );
    assert!(
        response.contexts[0]
            .claims
            .iter()
            .all(|claim| claim.kind == Kind::Allow && claim.holes.is_empty())
    );
    assert!(
        response
            .key_sets
            .iter()
            .flat_map(|set| set.keys.iter())
            .any(|key| key.as_bytes() == b"widgets.get")
    );

    let pb = response.encode_protobuf();
    let decoded = Response::decode_protobuf(&pb).expect("protobuf round trip");
    assert_eq!(
        decoded.stamp.token.as_bytes(),
        response.stamp.token.as_bytes()
    );
    assert_eq!(decoded.contexts.len(), 1);
    let json = response.encode_protojson();
    let decoded = Response::decode_protojson(&json).expect("json round trip");
    assert_eq!(
        decoded.stamp.descriptor_etag.as_bytes(),
        response.stamp.descriptor_etag.as_bytes()
    );
    assert_eq!(
        decoded.contexts[0].anchor.as_str().as_bytes(),
        TEAM.as_bytes()
    );
}

/// A repeated string keeps its empty elements, so both encodings of a reply
/// carry the same key sets.
#[test]
fn an_empty_permission_key_survives_both_encodings() {
    let mut response = reply("alice/session-1", "v1:auth:1:1", TEAM, Kind::Allow);
    response.key_sets = vec![KeySet {
        id: 1,
        keys: vec![text(""), text("widgets.get")],
    }];
    for decoded in [
        Response::decode_protobuf(&response.encode_protobuf()).unwrap(),
        Response::decode_protojson(&response.encode_protojson()).unwrap(),
    ] {
        let keys = &decoded.key_sets[0].keys;
        assert_eq!(keys.len(), 2);
        assert!(keys[0].is_empty());
    }
}

#[test]
fn profile_negotiation_and_direct_additivity() {
    let direct = direct_query_server();
    let q = query_for(&[TEAM], Profile::ScopedClaims);
    let snap = snapshot_current("v1:auth:1:1", 100);
    let response = direct
        .query_permission_contexts(&caller(), &q, &snap)
        .unwrap()
        .into_parts()
        .0;
    assert!(response.profile == Profile::GrantShaped);

    // Direct mode refuses non-additive policies; indexed mode can answer in
    // either negotiated profile.
    let mut non_additive = viewer_policy(Name::root());
    non_additive.assign_subject("alice", forbid(nm(TEAM), vec![operation_selector("get")]));
    assert!(Server::new(widgets_catalog(), non_additive).is_err());
    let indexed = indexed_server(grant_policy(permit(
        Name::root(),
        vec![
            Selector::operation(TYPE, "get"),
            Selector::operation(TYPE, "list"),
        ],
    )));
    let scoped = indexed
        .query_permission_contexts(&caller(), &q, &snap)
        .unwrap()
        .into_parts()
        .0;
    assert!(scoped.profile == Profile::ScopedClaims);
    let mut grant_shaped_query = query_for(&[TEAM], Profile::GrantShaped);
    grant_shaped_query.service = text("widgets.example");
    let grant_shaped = indexed
        .query_permission_contexts(&caller(), &grant_shaped_query, &snap)
        .unwrap()
        .into_parts()
        .0;
    assert!(grant_shaped.profile == Profile::GrantShaped);
}

#[test]
fn context_query_validation_bounds_and_snapshot_fencing() {
    let server = direct_query_server();
    let snap = snapshot_current("v1:auth:1:1", 100);
    let mut wrong = query_for(&[TEAM], Profile::GrantShaped);
    wrong.service = text("elsewhere.example");
    assert!(matches!(
        server.query_permission_contexts(&caller(), &wrong, &snap),
        Err(authz::server::QueryError {
            kind: ContextError::InvalidQuery,
            ..
        })
    ));
    let empty = Query {
        service: text("widgets.example"),
        anchors: vec![],
        maximum: Profile::GrantShaped,
        floor: None,
    };
    assert!(matches!(
        server.query_permission_contexts(&caller(), &empty, &snap),
        Err(authz::server::QueryError {
            kind: ContextError::InvalidQuery,
            ..
        })
    ));
    let duplicate = query_for(&[TEAM, TEAM], Profile::GrantShaped);
    assert!(matches!(
        server.query_permission_contexts(&caller(), &duplicate, &snap),
        Err(authz::server::QueryError {
            kind: ContextError::InvalidQuery,
            ..
        })
    ));
    let collection = query_for(&["companies/A/teams"], Profile::GrantShaped);
    assert!(matches!(
        server.query_permission_contexts(&caller(), &collection, &snap),
        Err(authz::server::QueryError {
            kind: ContextError::InvalidQuery,
            ..
        })
    ));
    let many: Vec<Name> = (0..1025)
        .map(|i| nm(&format!("companies/A/teams/B/widgets/w{i}")))
        .collect();
    let too_many = Query {
        service: text("widgets.example"),
        anchors: many,
        maximum: Profile::GrantShaped,
        floor: None,
    };
    assert!(matches!(
        server.query_permission_contexts(&caller(), &too_many, &snap),
        Err(authz::server::QueryError {
            kind: ContextError::InvalidQuery,
            ..
        })
    ));

    let replica = Snapshot {
        source: Source::replica(
            Revision::new("auth", 1, 5).unwrap(),
            1,
            ReplicaState::Active,
        )
        .unwrap(),
        proof_expiry: ts(100, 0),
        session_expiry: ts(100, 0),
    };
    let mut bad_floor = query_for(&[TEAM], Profile::GrantShaped);
    bad_floor.floor = Some(text("not-a-token"));
    assert!(matches!(
        server.query_permission_contexts(&caller(), &bad_floor, &replica),
        Err(authz::server::QueryError {
            kind: ContextError::InvalidSnapshot,
            ..
        })
    ));
    let retired = Snapshot {
        source: Source::replica(
            Revision::new("auth", 1, 5).unwrap(),
            1,
            ReplicaState::Retired,
        )
        .unwrap(),
        proof_expiry: ts(100, 0),
        session_expiry: ts(100, 0),
    };
    assert!(matches!(
        server.query_permission_contexts(
            &caller(),
            &query_for(&[TEAM], Profile::GrantShaped),
            &retired
        ),
        Err(authz::server::QueryError {
            kind: ContextError::Unavailable,
            ..
        })
    ));
    // The request is checked first: no replica could place a malformed floor.
    assert!(matches!(
        server.query_permission_contexts(&caller(), &bad_floor, &retired),
        Err(authz::server::QueryError {
            kind: ContextError::InvalidSnapshot,
            ..
        })
    ));
    let mut ahead = query_for(&[TEAM], Profile::GrantShaped);
    ahead.floor = Some(text("v1:auth:1:6"));
    assert!(matches!(
        server.query_permission_contexts(&caller(), &ahead, &replica),
        Err(authz::server::QueryError {
            kind: ContextError::Unavailable,
            ..
        })
    ));
    // A current source still ignores a malformed floor.
    assert!(
        server
            .query_permission_contexts(&caller(), &bad_floor, &snap)
            .is_ok()
    );
}

#[test]
fn aliases_collapse_canonical_anchors_and_echo_requested_spellings() {
    let server = direct_query_server();
    let alias_one = nm("aliases/one");
    let alias_two = nm("aliases/two");
    let hidden = nm("aliases/hidden");
    let unreadable = nm("aliases/unreadable");
    let aliases = vec![
        Alias::Resolved {
            supplied: alias_one.clone(),
            target: nm(TEAM),
            visibility: authz::server::Visibility::Readable,
        },
        Alias::Resolved {
            supplied: alias_two.clone(),
            target: nm(TEAM),
            visibility: authz::server::Visibility::OwnResource,
        },
        Alias::Missing {
            supplied: hidden.clone(),
        },
        Alias::Resolved {
            supplied: unreadable.clone(),
            target: nm(TEAM),
            visibility: authz::server::Visibility::Hidden,
        },
    ];
    let mut q = query_for(
        &[
            "aliases/one",
            TEAM,
            "aliases/two",
            "aliases/hidden",
            "aliases/unreadable",
        ],
        Profile::GrantShaped,
    );
    q.service = text("widgets.example");
    let snap = snapshot_current("v1:auth:1:1", 100);
    let response = server
        .pin(&caller(), "r1")
        .unwrap()
        .query_with_aliases(&q, &snap, &aliases)
        .unwrap()
        .into_parts()
        .0;
    assert_eq!(response.contexts.len(), 1);
    assert_eq!(
        response.contexts[0].anchor.as_str().as_bytes(),
        TEAM.as_bytes()
    );
    let echo: Vec<&str> = response.contexts[0]
        .requested_anchors
        .iter()
        .map(Name::as_str)
        .collect();
    assert_eq!(echo, ["aliases/one", "aliases/two", "companies/A/teams/B"]);
    let only_hidden = query_for(&["aliases/hidden"], Profile::GrantShaped);
    let response = server
        .pin(&caller(), "r1")
        .unwrap()
        .query_with_aliases(&only_hidden, &snap, &aliases)
        .unwrap()
        .into_parts()
        .0;
    assert!(
        response.contexts.is_empty(),
        "an unresolved alias omits its anchor without an error"
    );
}

#[test]
fn malformed_alias_resolution_fails_closed_in_projection() {
    let server = direct_query_server();
    let aliases = [Alias::Resolved {
        supplied: nm("aliases/bad"),
        target: nm("companies/A/teams"),
        visibility: authz::server::Visibility::OwnResource,
    }];
    let q = query_for(&["aliases/bad"], Profile::GrantShaped);
    let snap = snapshot_current("v1:auth:1:1", 100);
    assert!(
        server
            .pin(&caller(), "r1")
            .unwrap()
            .query_with_aliases(&q, &snap, &aliases)
            .is_err(),
        "a malformed resolved canonical anchor must fail closed"
    );
}

#[test]
fn context_anchors_sort_by_utf16_code_units() {
    let server = direct_query_server();
    let high = "companies/A/teams/\u{10000}";
    let low = "companies/A/teams/\u{e000}";
    let mut q = query_for(&[low, high], Profile::GrantShaped);
    q.service = text("widgets.example");
    let snap = snapshot_current("v1:auth:1:1", 100);
    let response = server
        .query_permission_contexts(&caller(), &q, &snap)
        .unwrap()
        .into_parts()
        .0;
    assert_eq!(response.contexts.len(), 2);
    assert_eq!(
        response.contexts[0].anchor.as_str().as_bytes(),
        high.as_bytes()
    );
    assert_eq!(
        response.contexts[1].anchor.as_str().as_bytes(),
        low.as_bytes()
    );
}

#[test]
fn private_rules_do_not_leak_the_hidden_boundary_through_projection() {
    let boundary = Boundary {
        key: text("widgets.get"),
        level: pattern(&[
            "companies",
            "{company}",
            "teams",
            "{team}",
            "widgets",
            "{widget}",
        ]),
    };
    let mut first = Policy::new();
    first.boundaries.push(boundary.clone());
    first.assign_subject("alice", permit(nm(TEAM), vec![operation_selector("get")]));
    let mut hidden = Grant::forbid(
        nm(CHILD),
        Selection::Selectors(vec![operation_selector("get")]),
    );
    hidden = hidden.private();
    first.assign_subject("alice", hidden);

    let mut second = Policy::new();
    second.boundaries.push(boundary);
    second.assign_subject("alice", permit(nm(TEAM), vec![operation_selector("get")]));
    let sibling = nm("companies/A/teams/B/widgets/w2");
    let mut hidden_other = Grant::forbid(
        sibling,
        Selection::Selectors(vec![operation_selector("get")]),
    );
    hidden_other = hidden_other.private();
    second.assign_subject("alice", hidden_other);

    let q = query_for(&[TEAM], Profile::ScopedClaims);
    let snap = snapshot_current("v1:auth:1:1", 100);
    let left = indexed_server(first)
        .query_permission_contexts(&caller(), &q, &snap)
        .unwrap()
        .into_parts()
        .0;
    let right = indexed_server(second)
        .query_permission_contexts(&caller(), &q, &snap)
        .unwrap()
        .into_parts()
        .0;
    assert_eq!(left.encode_protobuf(), right.encode_protobuf());
    assert!(
        left.key_sets
            .iter()
            .flat_map(|set| set.keys.iter())
            .all(|key| key.as_bytes() != b"widgets.get")
    );
}

/// §3.6: at or below its privacy boundary a key projects normally, so §4.3's
/// wildcard List passes there on the same claim a client reads.
#[test]
fn a_private_permit_at_its_boundary_proves_a_wildcard_list_for_server_and_client() {
    let company = "companies/A";
    let list = vec![operation_selector("list")];
    let mut policy = Policy::new();
    policy.boundaries.push(Boundary {
        key: text("widgets.list"),
        level: pattern(&["companies", "{company}"]),
    });
    policy.assign_subject(
        "alice",
        permit(nm(company), vec![operation_selector("get")]),
    );
    policy.assign_subject("alice", permit(nm(company), list.clone()).private());
    let server = indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed);
    let response = server
        .query_permission_contexts(
            &caller(),
            &query_for(&[company], Profile::ScopedClaims),
            &snapshot_current("v1:auth:1:1", 2_000),
        )
        .unwrap()
        .into_parts()
        .0;
    let mut client = client_for(suite_catalog(), Retention::Multi);
    let (_, ticket) = client
        .dispatch(vec![nm(company)], Profile::ScopedClaims)
        .expect("dispatch");
    let now = ts(1_000, 0);
    assert!(client.receive(ticket, &response, now).accepted());

    for parent in [TEAM, "companies/A/teams/-"] {
        let request = call(SUITE_LIST, bytes_field(1, parent.as_bytes()));
        assert!(
            matches!(
                client
                    .at(now)
                    .offer(request.as_call(), &Ceiling::Unrestricted)
                    .ok(),
                Some(Offer::Atomic(Verdict::Allow))
            ),
            "the client reads ALLOW for {parent}"
        );
        assert!(
            server
                .pin(&caller(), "r1")
                .and_then(|pin| pin.authorize(request.as_call()))
                .is_ok(),
            "the server must agree for {parent}"
        );
    }
}

#[test]
fn scoped_claims_emit_allow_holes_and_deny_and_suppress_conditionals_in_grant_shape() {
    let mut policy = Policy::new();
    policy.roles.push(role_viewer());
    policy.assign_subject(
        "alice",
        Grant::permit(nm(TEAM), Selection::Roles(vec![text("viewer")])),
    );
    policy.assign_subject("alice", forbid(nm(CHILD), vec![operation_selector("get")]));
    let server = indexed_server(policy);
    let snap = snapshot_current("v1:auth:1:1", 100);
    let scoped = server
        .query_permission_contexts(&caller(), &query_for(&[TEAM], Profile::ScopedClaims), &snap)
        .unwrap()
        .into_parts()
        .0;
    assert!(scoped.profile == Profile::ScopedClaims);
    assert!(
        scoped.contexts[0]
            .claims
            .iter()
            .any(|claim| claim.kind == Kind::Allow && !claim.holes.is_empty())
    );
    assert!(
        scoped.contexts[0]
            .claims
            .iter()
            .any(|claim| claim.kind == Kind::Deny)
    );

    let mut conditional = Policy::new();
    let mut grant = permit(nm(TEAM), vec![operation_selector("get")]);
    grant = grant.when("owner").unwrap();
    conditional.assign_subject("alice", grant);
    let server = indexed_server(conditional);
    let scoped = server
        .query_permission_contexts(&caller(), &query_for(&[TEAM], Profile::ScopedClaims), &snap)
        .unwrap()
        .into_parts()
        .0;
    assert!(
        scoped.contexts[0]
            .claims
            .iter()
            .any(|claim| claim.kind == Kind::Conditional)
    );
    let grant_shape = server
        .query_permission_contexts(&caller(), &query_for(&[TEAM], Profile::GrantShaped), &snap)
        .unwrap()
        .into_parts()
        .0;
    assert!(grant_shape.profile == Profile::GrantShaped);
    assert!(grant_shape.contexts[0].claims.is_empty());
}

fn client_with_snapshot(claims: Vec<Group>, kind_profile: Profile) -> Client {
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    let (_, ticket) = client
        .dispatch(vec![nm(TEAM)], kind_profile)
        .expect("dispatch");
    let response = response(
        stamp("alice", "v1:auth:1:1", "e1", 2_000),
        kind_profile,
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        }],
        vec![Context {
            anchor: nm(TEAM),
            requested_anchors: vec![nm(TEAM)],
            claims,
            descendants_omitted: false,
        }],
    );
    let receipt = client.receive(ticket, &response, ts(1_000, 0));
    assert!(receipt.accepted(), "test snapshot must be accepted");
    client
}

fn client_with_suite_snapshot() -> Client {
    let mut client = client_for(suite_catalog(), Retention::Multi);
    let (_, ticket) = client
        .dispatch(vec![nm(TEAM)], Profile::ScopedClaims)
        .expect("dispatch");
    let response = response(
        stamp("alice", "v1:auth:1:1", "e1", 2_000),
        Profile::ScopedClaims,
        vec![KeySet {
            id: 1,
            keys: vec![
                text("widgets.create"),
                text("widgets.get"),
                text("widgets.list"),
                text("widgets.update"),
            ],
        }],
        vec![Context {
            anchor: nm(TEAM),
            requested_anchors: vec![nm(TEAM)],
            claims: vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
            descendants_omitted: false,
        }],
    );
    let receipt = client.receive(ticket, &response, ts(1_000, 0));
    assert!(receipt.accepted(), "suite snapshot must be accepted");
    client
}

#[test]
fn client_receives_offers_and_expires_evidence() {
    let client = client_with_snapshot(
        vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
        Profile::GrantShaped,
    );
    let now = ts(1_000, 0);
    assert!(matches!(
        client
            .at(now)
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));
    assert!(matches!(
        client
            .at(now)
            .offer(get_call(OTHER).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));
    let keys = client.at(now).allowed_keys(&nm(CHILD)).unwrap();
    assert!(keys.iter().any(|key| key.as_bytes() == b"widgets.get"));
    let expired = ts(2_000, 0);
    assert!(matches!(
        client
            .at(expired)
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));
    assert!(client.at(expired).allowed_keys(&nm(CHILD)).is_none());
}

#[test]
fn client_rejects_stale_tickets_profiles_and_services_and_refreshes_on_etag_drift() {
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    let (_, first) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    let (_, second) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    let mut reply = response(
        stamp("alice", "t1", "e1", 2_000),
        Profile::GrantShaped,
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        }],
        vec![context(
            &nm(TEAM),
            vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
        )],
    );
    // Two cold-start replies merge only for the same subject and token.
    assert!(client.receive(first, &reply, ts(1_000, 0)).accepted());
    let accepted = client.receive(second, &reply, ts(1_000, 0));
    assert!(accepted.accepted());
    assert!(accepted.refresh() == RefreshAction::None);

    let (_, third) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    reply.stamp.descriptor_etag = text("e2");
    reply.stamp.token = text("t2");
    let drift = client.receive(third, &reply, ts(1_000, 0));
    assert!(drift.accepted());
    assert!(drift.refresh() == RefreshAction::RefreshDescriptors);

    let (_, wrong_service) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    let mut widened = reply.clone();
    widened.profile = Profile::ScopedClaims;
    let too_rich = client.receive(wrong_service, &widened, ts(1_000, 0));
    assert!(!too_rich.accepted());

    let (_, wrong_service) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    reply.stamp.service = text("other.example");
    assert!(
        !client
            .receive(wrong_service, &reply, ts(1_000, 0))
            .accepted()
    );
}

#[test]
fn client_sign_in_and_authoritative_denial_retain_the_floor_but_clear_evidence() {
    let mut client = client_with_snapshot(
        vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
        Profile::GrantShaped,
    );
    assert!(matches!(
        client
            .at(ts(1_000, 0))
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));
    client.invalidate();
    assert!(matches!(
        client
            .at(ts(1_000, 0))
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));
    let (query, _ticket) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    assert_eq!(
        query.floor.as_ref().map(|t| t.as_bytes()),
        Some(b"v1:auth:1:1".as_slice())
    );
    client.sign_in("session-2").unwrap();
    let (query, _ticket) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    assert!(query.floor.is_none());
}

#[test]
fn client_envelope_rejections_and_context_discard_counts() {
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    let (_, ticket) = client
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    let reply = response(
        stamp("alice", "t1", "e1", 2_000),
        Profile::GrantShaped,
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        }],
        vec![
            context(
                &nm(TEAM),
                vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
            ),
            context(
                &nm(OTHER),
                vec![group(Scope::Resource(nm(OTHER)), 99, Kind::Allow, vec![])],
            ),
        ],
    );
    let receipt = client.receive(ticket, &reply, ts(1_000, 0));
    assert!(receipt.accepted());
    assert_eq!(receipt.discarded_contexts(), 1);
    assert!(matches!(
        client
            .at(ts(1_000, 0))
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));

    // Missing required stamp fields are envelope errors.
    for corrupt in 0..4 {
        let mut fresh = client_for(widgets_catalog(), Retention::Multi);
        let (_, ticket) = fresh
            .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
            .ok()
            .unwrap();
        let mut bad = reply.clone();
        match corrupt {
            0 => bad.stamp.token = text(""),
            1 => bad.stamp.subject = text(""),
            2 => bad.stamp.descriptor_etag = text(""),
            _ => bad.stamp.service = text(""),
        }
        let rejected = fresh.receive(ticket, &bad, ts(1_000, 0));
        assert!(!rejected.accepted(), "corrupt {corrupt}");
    }
}

#[test]
fn client_deny_and_conditional_claims_and_availability_precedence() {
    let denied = client_with_snapshot(
        vec![
            group(
                Scope::Resource(nm(TEAM)),
                1,
                Kind::Allow,
                vec![Scope::Resource(nm(CHILD))],
            ),
            group(Scope::Resource(nm(CHILD)), 1, Kind::Deny, vec![]),
        ],
        Profile::ScopedClaims,
    );
    assert!(matches!(
        denied
            .at(ts(1_000, 0))
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::DenyPolicy))
    ));
    let conditional = client_with_snapshot(
        vec![group(
            Scope::Resource(nm(TEAM)),
            1,
            Kind::Conditional,
            vec![],
        )],
        Profile::ScopedClaims,
    );
    assert!(matches!(
        conditional
            .at(ts(1_000, 0))
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Conditional))
    ));

    let catalog = suite_catalog();
    let update = catalog.method(SUITE_UPDATE).unwrap();
    assert!(update.availability(&Ceiling::Unrestricted).is_ok());
    assert!(update.availability(&read_only_ceiling()) == Err(Unavailable::Ceiling));
    let get = catalog.method(SUITE_GET).unwrap();
    assert!(get.availability(&read_only_ceiling()).is_ok());
    let list = catalog.method(SUITE_LIST).unwrap();
    assert!(list.availability(&read_only_ceiling()).is_ok());
}

#[test]
fn client_empty_dispatch_validation_errors() {
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    assert!(client.dispatch(vec![], Profile::GrantShaped).err() == Some(ClientError::EmptyAnchors));
    assert!(
        client
            .dispatch(vec![nm("companies/A/teams")], Profile::GrantShaped)
            .err()
            == Some(ClientError::InvalidAnchor)
    );
    assert!(
        client
            .dispatch(vec![nm(TEAM), nm(TEAM)], Profile::GrantShaped)
            .err()
            == Some(ClientError::DuplicateAnchor)
    );
    let too_many: Vec<Name> = (0..1025)
        .map(|i| nm(&format!("companies/A/teams/B/widgets/w{i}")))
        .collect();
    assert!(
        client.dispatch(too_many, Profile::GrantShaped).err() == Some(ClientError::TooManyAnchors)
    );
}

#[test]
fn client_receipt_rejects_duplicate_anchors_and_invalid_key_sets() {
    let now = ts(1_000, 0);
    let valid_sets = || {
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        }]
    };
    let valid_context = || {
        context(
            &nm(TEAM),
            vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
        )
    };

    let mut duplicate_anchor = client_for(widgets_catalog(), Retention::Multi);
    let (_, ticket) = duplicate_anchor
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    let mut reply = response(
        stamp("alice", "t1", "e1", 2_000),
        Profile::GrantShaped,
        valid_sets(),
        vec![valid_context(), valid_context()],
    );
    assert!(!duplicate_anchor.receive(ticket, &reply, now).accepted());

    let mut duplicate_keys = client_for(widgets_catalog(), Retention::Multi);
    let (_, ticket) = duplicate_keys
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    let mut sets = valid_sets();
    sets[0].keys.push(text("widgets.get"));
    reply.key_sets = sets;
    reply.contexts = vec![valid_context()];
    assert!(!duplicate_keys.receive(ticket, &reply, now).accepted());

    let mut duplicate_set_ids = client_for(widgets_catalog(), Retention::Multi);
    let (_, ticket) = duplicate_set_ids
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    reply.key_sets = vec![
        KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        },
        KeySet {
            id: 1,
            keys: vec![text("widgets.list")],
        },
    ];
    assert!(!duplicate_set_ids.receive(ticket, &reply, now).accepted());

    let mut shared_requested = client_for(widgets_catalog(), Retention::Multi);
    let (_, ticket) = shared_requested
        .dispatch(vec![nm(TEAM)], Profile::GrantShaped)
        .ok()
        .unwrap();
    reply.key_sets = valid_sets();
    let mut second = valid_context();
    second.anchor = nm(OTHER);
    second.claims[0] = group(Scope::Resource(nm(OTHER)), 1, Kind::Allow, vec![]);
    reply.contexts = vec![valid_context(), second];
    assert!(!shared_requested.receive(ticket, &reply, now).accepted());
}

#[test]
fn client_offer_atomic_batch_checks_every_item() {
    let client = client_with_suite_snapshot();
    let now = ts(1_000, 0);
    let second = "companies/A/teams/B/widgets/w2";
    let inside = batch_update_body(
        &[
            update_body(CHILD, &[], None, false),
            update_body(second, &[], None, false),
        ],
        None,
        false,
    );
    assert!(matches!(
        client
            .at(now)
            .offer(
                call(SUITE_BATCH_UPDATE, inside).as_call(),
                &Ceiling::Unrestricted
            )
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));
    let outside = batch_update_body(
        &[
            update_body(CHILD, &[], None, false),
            update_body(OTHER, &[], None, false),
        ],
        None,
        false,
    );
    assert!(matches!(
        client
            .at(now)
            .offer(
                call(SUITE_BATCH_UPDATE, outside).as_call(),
                &Ceiling::Unrestricted
            )
            .ok(),
        Some(Offer::Atomic(Verdict::Unloaded))
    ));
}

#[test]
fn client_offer_enforces_field_guards_without_conferring_authority() {
    let mut client = client_for(suite_catalog(), Retention::Multi);
    let (_, ticket) = client
        .dispatch(vec![nm(TEAM)], Profile::ScopedClaims)
        .expect("dispatch");
    let reply = response(
        stamp("alice", "v1:auth:1:1", "e1", 2_000),
        Profile::ScopedClaims,
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.setDisplayName"), text("widgets.update")],
        }],
        vec![Context {
            anchor: nm(TEAM),
            requested_anchors: vec![nm(TEAM)],
            claims: vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
            descendants_omitted: false,
        }],
    );
    assert!(client.receive(ticket, &reply, ts(1_000, 0)).accepted());
    let now = ts(1_000, 0);
    let guarded = update_body(CHILD, &[bytes_field(2, b"display")], None, false);
    assert!(matches!(
        client
            .at(now)
            .offer(
                call(SUITE_UPDATE, guarded.clone()).as_call(),
                &Ceiling::Unrestricted
            )
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));

    let mut no_guard_key = client_for(suite_catalog(), Retention::Multi);
    let (_, ticket) = no_guard_key
        .dispatch(vec![nm(TEAM)], Profile::ScopedClaims)
        .expect("dispatch");
    let reply = response(
        stamp("alice", "v1:auth:1:1", "e1", 2_000),
        Profile::ScopedClaims,
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.update")],
        }],
        vec![Context {
            anchor: nm(TEAM),
            requested_anchors: vec![nm(TEAM)],
            claims: vec![group(Scope::Resource(nm(TEAM)), 1, Kind::Allow, vec![])],
            descendants_omitted: false,
        }],
    );
    assert!(
        no_guard_key
            .receive(ticket, &reply, ts(1_000, 0))
            .accepted()
    );
    assert!(!matches!(
        no_guard_key
            .at(now)
            .offer(
                call(SUITE_UPDATE, guarded).as_call(),
                &Ceiling::Unrestricted
            )
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));
    let unguarded = update_body(CHILD, &[bytes_field(2, b"display")], Some(&[]), false);
    assert!(matches!(
        no_guard_key
            .at(now)
            .offer(
                call(SUITE_UPDATE, unguarded).as_call(),
                &Ceiling::Unrestricted
            )
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));
}

#[test]
fn a_resolved_alias_cannot_erase_a_prefix_or_resolve_to_a_collection() {
    let client = client_with_suite_snapshot();
    let advice = client.at(ts(1_000, 0));
    for (target, request) in [
        (Name::root(), format!("aliases/latest/{CHILD}")),
        (
            nm("companies/A/teams"),
            "aliases/latest/B/widgets/w1".to_owned(),
        ),
    ] {
        let hint = authz::client::AliasHint::Resolved {
            supplied: nm("aliases/latest"),
            target,
        };
        let verdict = advice
            .offer_with_aliases(
                call(SUITE_GET, bytes_field(1, request.as_bytes())).as_call(),
                &Ceiling::Unrestricted,
                &[hint],
            )
            .unwrap();
        let Offer::Atomic(actual) = verdict else {
            panic!("Get is atomic");
        };
        assert_eq!(actual, Verdict::Defer, "{request}");
    }
}

#[test]
fn conflicting_alias_hints_never_depend_on_their_order() {
    use authz::client::AliasHint;

    let client = client_with_suite_snapshot();
    let request = call(SUITE_GET, bytes_field(1, b"aliases/latest"));
    let mut hints = [
        AliasHint::Resolved {
            supplied: nm("aliases/latest"),
            target: nm(CHILD),
        },
        AliasHint::Unknown(nm("aliases/latest")),
    ];
    for _ in 0..2 {
        assert!(matches!(
            client.at(ts(1_000, 0)).offer_with_aliases(
                request.as_call(),
                &Ceiling::Unrestricted,
                &hints
            ),
            Ok(Offer::Atomic(Verdict::Defer))
        ));
        hints.reverse();
    }
}

#[test]
fn client_offer_resolves_aliases_like_the_server() {
    let client = client_with_suite_snapshot();
    let now = ts(1_000, 0);
    let alias = "aliases/w1";
    let resolution = authz::client::AliasHint::Resolved {
        supplied: nm(alias),
        target: nm(CHILD),
    };
    let request = call(SUITE_GET, bytes_field(1, alias.as_bytes()));
    assert!(matches!(
        client
            .at(now)
            .offer(request.as_call(), &Ceiling::Unrestricted)
            .ok(),
        Some(Offer::Atomic(Verdict::Defer)) | Some(Offer::Atomic(Verdict::Unloaded))
    ));
    assert!(matches!(
        client
            .at(now)
            .offer_with_aliases(request.as_call(), &Ceiling::Unrestricted, &[resolution])
            .ok(),
        Some(Offer::Atomic(Verdict::Allow))
    ));
    let malformed = authz::client::AliasHint::Resolved {
        supplied: nm("aliases/bad"),
        target: nm("companies/A/teams"),
    };
    assert!(matches!(
        client
            .at(now)
            .offer_with_aliases(
                call(SUITE_GET, bytes_field(1, b"aliases/bad")).as_call(),
                &Ceiling::Unrestricted,
                &[malformed]
            )
            .ok(),
        Some(Offer::Atomic(Verdict::Defer))
    ));
}

#[test]
fn root_grant_shaped_projection_supports_client_method_discovery() {
    let company = nm("companies/A");
    let team = nm(TEAM);
    let confidential = nm("companies/A/teams/C");
    let mut policy = Policy::new();
    policy
        .roles
        .push(Role::new("viewer", vec![read_selector()]));
    policy.roles.push(Role::new(
        "widget-writer",
        vec![operation_selector("update"), operation_selector("create")],
    ));
    policy.assign_subject(
        "alice",
        Grant::permit(company.clone(), Selection::Roles(vec![text("viewer")])),
    );
    policy.assign_subject(
        "alice",
        Grant::permit(team.clone(), Selection::Roles(vec![text("widget-writer")])),
    );
    policy.assign_subject(
        "alice",
        forbid(
            confidential.clone(),
            vec![Selector::class(TYPE, authz::descriptor::AccessClass::Read)],
        ),
    );
    for scope in [company, team.clone(), confidential] {
        policy.visible_parents.push(VisibleParent {
            subject: text("alice"),
            scope,
        });
    }
    let server = authz::store::Store::new(
        suite_catalog(),
        policy,
        Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, suite_handlers(), ErrorPolicy::FailClosed))
    .unwrap_or_else(|_| panic!("indexed suite server"));
    let mut client = client_for(suite_catalog(), Retention::Multi);
    let now = ts(1_000, 0);
    let (query, ticket) = client
        .dispatch(vec![Name::root()], Profile::GrantShaped)
        .expect("root dispatch");
    let response = server
        .query_permission_contexts(&caller(), &query, &snapshot_current("v1:auth:1:1", 2_000))
        .expect("root projection")
        .into_parts()
        .0;
    let receipt = client.receive(ticket, &response, now);
    assert!(receipt.accepted());
    let root = client.at(now).discover(&Ceiling::Unrestricted);
    let update = root
        .iter()
        .find(|entry| entry.rpc().as_bytes() == SUITE_UPDATE.as_bytes())
        .expect("root listing discovers UpdateWidget");
    assert!(
        update.requirements()[0]
            .regions()
            .iter()
            .any(|region| region.scope() == &team && region.holes().is_empty())
    );
}

#[test]
fn usable_methods_lists_scopes_and_root_regions() {
    let client = client_with_suite_snapshot();
    let now = ts(1_000, 0);
    let team = nm(TEAM);
    let child = nm(CHILD);
    let at_team = client
        .at(now)
        .usable_methods_at(&team, &Ceiling::Unrestricted);
    let team_rpcs: Vec<Vec<u8>> = at_team
        .iter()
        .map(|entry| entry.as_bytes().to_vec())
        .collect();
    for rpc in [
        SUITE_GET,
        SUITE_LIST,
        SUITE_CREATE,
        SUITE_UPDATE,
        SUITE_BATCH_GET,
        SUITE_BATCH_UPDATE,
    ] {
        assert!(
            team_rpcs.iter().any(|found| found == rpc.as_bytes()),
            "missing {rpc} in {team_rpcs:?}"
        );
    }
    assert!(
        !team_rpcs
            .iter()
            .any(|found| found == SUITE_SEARCH.as_bytes())
    );

    let at_child = client
        .at(now)
        .usable_methods_at(&child, &Ceiling::Unrestricted);
    let child_rpcs: Vec<Vec<u8>> = at_child
        .iter()
        .map(|entry| entry.as_bytes().to_vec())
        .collect();
    assert!(child_rpcs.iter().any(|found| found == SUITE_GET.as_bytes()));
    assert!(
        !child_rpcs
            .iter()
            .any(|found| found == SUITE_CREATE.as_bytes())
    );
    assert!(
        !child_rpcs
            .iter()
            .any(|found| found == SUITE_LIST.as_bytes())
    );

    let root = client.at(now).discover(&Ceiling::Unrestricted);
    let get = root
        .iter()
        .find(|entry| entry.rpc().as_bytes() == SUITE_GET.as_bytes())
        .expect("root listing includes GetWidget");
    assert!(
        get.requirements()[0]
            .regions()
            .iter()
            .any(|region| region.scope() == &team && region.holes().is_empty())
    );
}

#[test]
fn a_ceiling_refusal_is_reported_before_binding_problems() {
    let client = client_with_suite_snapshot();
    let now = ts(1_000, 0);
    let update_only = Ceiling::Restricted(vec![authz::policy::Limit {
        resource: authz::policy::ResourceType::Exact(text(TYPE)),
        class: authz::descriptor::AccessClass::Update,
    }]);
    // `owner` is guarded by an ADMIN operation, outside this credential.
    let bad_mask = update_body(CHILD, &[], Some(&["items..owner"]), false);
    let nameless = batch_update_body(&[message_field(1, &bytes_field(5, b"bob"))], None, false);
    for (rpc, body) in [(SUITE_UPDATE, bad_mask), (SUITE_BATCH_UPDATE, nameless)] {
        assert!(
            matches!(
                client
                    .at(now)
                    .offer(call(rpc, body).as_call(), &update_only)
                    .ok(),
                Some(Offer::Atomic(Verdict::DenyCeiling))
            ),
            "{rpc}"
        );
    }
}

#[test]
fn a_server_fault_is_not_blamed_on_the_query() {
    let server = direct_query_server();
    let snap = snapshot_current("v1:auth:1:1", 100);
    let mut broken = caller();
    broken = broken.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        Grant::permit(nm("nowhere/x"), Selection::Selectors(vec![read_selector()])),
    ]));
    let ask = |anchors: &[&str]| {
        server
            .query_permission_contexts(&broken, &query_for(anchors, Profile::GrantShaped), &snap)
            .err()
            .map(|e| e.kind)
    };
    assert!(matches!(ask(&[TEAM]), Some(ContextError::Fault)));
    assert!(matches!(
        ask(&[TEAM, TEAM]),
        Some(ContextError::InvalidQuery)
    ));
}

#[test]
fn a_single_snapshot_client_rejects_a_root_reply_that_lost_a_context() {
    let offer = |discarded| {
        let mut client = client_for(widgets_catalog(), Retention::Single);
        let (_, ticket) = client
            .dispatch(vec![Name::root()], Profile::GrantShaped)
            .expect("dispatch");
        let mut reply = response(
            stamp("alice", "v1:auth:1:1", "e1", 2_000),
            Profile::GrantShaped,
            vec![KeySet {
                id: 1,
                keys: vec![text("widgets.get")],
            }],
            vec![Context {
                anchor: Name::root(),
                requested_anchors: vec![Name::root()],
                claims: vec![group(Scope::Root, 1, Kind::Allow, vec![])],
                descendants_omitted: false,
            }],
        );
        reply.discarded = discarded;
        let receipt = client.receive(ticket, &reply, ts(1_000, 0));
        assert_eq!(receipt.discarded_contexts(), discarded);
        client
            .at(ts(1_000, 0))
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted)
            .ok()
    };
    assert!(matches!(offer(0), Some(Offer::Atomic(Verdict::Allow))));
    assert!(matches!(offer(1), Some(Offer::Atomic(Verdict::Unloaded))));
}

#[test]
fn single_latest_dispatch_wins_even_when_the_late_reply_is_malformed() {
    use authz::client::{Receipt, Rejection};
    let mut client = client_for(widgets_catalog(), Retention::Single);
    let server = direct_query_server();
    let now = ts(100, 0);
    assert_eq!(
        client.dispatch(vec![nm(TEAM)], Profile::GrantShaped).err(),
        Some(ClientError::SingleRequiresRoot)
    );
    assert_eq!(
        client
            .dispatch(vec![Name::root()], Profile::ScopedClaims)
            .err(),
        Some(ClientError::SingleRequiresRoot)
    );
    let (_, stale) = client.dispatch_root().unwrap();
    let (root, current) = client.dispatch_root().unwrap();
    let out = server
        .query_permission_contexts(&caller(), &root, &snapshot_current("t1", 200))
        .unwrap();
    let reply = out.response();
    let call = get_call(CHILD);
    assert!(matches!(
        client
            .catalog()
            .offer_from_root(reply, call.as_call(), &Ceiling::Unrestricted, now),
        Ok(Offer::Atomic(Verdict::Allow))
    ));
    assert!(client.receive(current, reply, now).accepted());
    assert!(matches!(client.receive_malformed(stale), Receipt::Ignored));
    assert_eq!(
        client.at(now).allowed_keys(&nm(CHILD)).unwrap(),
        ["widgets.get"]
    );
    let (q, ticket) = client.dispatch_root().unwrap();
    assert_eq!(q.floor.as_deref(), Some("t1"));
    assert!(matches!(
        client.receive_malformed(ticket),
        Receipt::Cleared(Rejection::Malformed)
    ));
    assert!(client.at(now).allowed_keys(&nm(CHILD)).is_none());
    assert_eq!(client.loaded_etag(), Some(server.descriptor_etag()));
    let (q, next) = client.dispatch_root().unwrap();
    assert_eq!(q.floor.as_deref(), Some("t1"));
    let mut incomplete = reply.clone();
    incomplete.stamp.token = "t2".into();
    incomplete.contexts[0].descendants_omitted = true;
    assert!(matches!(
        client.receive(next, &incomplete, now),
        Receipt::Incomplete { .. }
    ));
    assert_eq!(
        client.dispatch_root().unwrap().0.floor.as_deref(),
        Some("t1")
    );
    assert!(matches!(
        client
            .catalog()
            .offer_from_root(&incomplete, call.as_call(), &Ceiling::Unrestricted, now),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
}

fn start(client: &mut Client, name: &str) -> authz::client::Ticket {
    client
        .dispatch(vec![nm(name)], Profile::ScopedClaims)
        .unwrap()
        .1
}

fn reply(subject: &str, token: &str, anchor: &str, kind: Kind) -> Response {
    let profile = if kind == Kind::Allow {
        Profile::GrantShaped
    } else {
        Profile::ScopedClaims
    };
    response(
        stamp(subject, token, "e", 200),
        profile,
        vec![KeySet {
            id: 1,
            keys: vec![text("widgets.get")],
        }],
        vec![context(
            &nm(anchor),
            vec![group(Scope::Resource(nm(anchor)), 1, kind, vec![])],
        )],
    )
}

#[test]
fn a_discarded_context_cannot_move_an_old_grant_ahead_of_a_newer_answer() {
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    let now = ts(50, 0);
    let first = start(&mut client, TEAM);
    assert!(
        client
            .receive(first, &reply("s", "t1", TEAM, Kind::Allow), now)
            .accepted()
    );
    let mut empty = reply("s", "t2", CHILD, Kind::Allow);
    empty.contexts[0].claims.clear();
    let second = start(&mut client, CHILD);
    assert!(client.receive(second, &empty, now).accepted());

    // List binds at a team, so this widget context must be discarded.
    let mut invalid = reply("s", "t1", CHILD, Kind::Allow);
    invalid.key_sets[0].keys.push(text("widgets.list"));
    let third = start(&mut client, CHILD);
    let receipt = client.receive(third, &invalid, now);
    assert!(receipt.accepted());
    assert_eq!(receipt.discarded_contexts(), 1);
    let (query, _) = client.dispatch_root().unwrap();
    assert_eq!(query.floor.as_deref(), Some("t1"));
    let advice = client.at(now);
    assert_eq!(advice.allowed_keys(&nm(CHILD)), Some(vec![]));
    assert_eq!(advice.allowed_keys(&Name::root()), Some(vec![]));
    assert!(advice.discover(&Ceiling::Unrestricted).is_empty());
}

#[test]
fn a_short_grant_cannot_revive_an_earlier_snapshot_with_the_same_token() {
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    let now = ts(50, 0);
    for (token, anchor, kind, expires) in [
        ("t1", TEAM, Kind::Allow, 200),
        ("t2", CHILD, Kind::Deny, 200),
        ("t1", CHILD, Kind::Allow, 100),
    ] {
        let ticket = start(&mut client, anchor);
        let mut response = reply("s", token, anchor, kind);
        response.stamp.expires = ts(expires, 0);
        assert!(client.receive(ticket, &response, now).accepted());
    }
    let ceiling = Ceiling::Unrestricted;
    let get = get_call(CHILD);
    assert!(matches!(
        client.at(now).offer(get.as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));
    let expired = client.at(ts(100, 0));
    assert!(matches!(
        expired.offer(get.as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    assert_eq!(expired.allowed_keys(&nm(CHILD)), None);
    assert!(expired.usable_methods_at(&nm(CHILD), &ceiling).is_empty());
    assert!(expired.discover(&ceiling).is_empty());
}

#[test]
fn a_batch_needs_one_snapshot_even_when_tokens_repeat() {
    let mut client = client_for(suite_catalog(), Retention::Multi);
    let now = ts(50, 0);
    let batch = call(SUITE_BATCH_GET, batch_get_body(&[CHILD, OTHER]));
    for (token, anchor) in [
        ("t1", CHILD),
        ("t2", "companies/A/teams/C/widgets/w1"),
        ("t1", OTHER),
    ] {
        let ticket = start(&mut client, anchor);
        assert!(
            client
                .receive(ticket, &reply("s", token, anchor, Kind::Allow), now)
                .accepted()
        );
    }
    let ceiling = Ceiling::Unrestricted;
    for target in [CHILD, OTHER] {
        assert_eq!(
            client.at(now).allowed_keys(&nm(target)).unwrap(),
            ["widgets.get"]
        );
    }
    assert!(matches!(
        client.at(now).offer(batch.as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    let ticket = start(&mut client, CHILD);
    assert!(
        client
            .receive(ticket, &reply("s", "t1", CHILD, Kind::Allow), now)
            .accepted()
    );
    assert!(matches!(
        client.at(now).offer(batch.as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));
}

#[test]
fn conditional_precedes_mismatched_allow_snapshots() {
    let mut client = client_for(suite_catalog(), Retention::Multi);
    let now = ts(50, 0);
    let third = "companies/A/teams/C/widgets/w1";
    let batch = call(SUITE_BATCH_GET, batch_get_body(&[CHILD, OTHER, third]));
    for (token, anchor, kind) in [
        ("t1", CHILD, Kind::Allow),
        ("t2", OTHER, Kind::Allow),
        ("t2", third, Kind::Conditional),
    ] {
        let ticket = start(&mut client, anchor);
        assert!(
            client
                .receive(ticket, &reply("s", token, anchor, kind), now)
                .accepted()
        );
    }
    assert!(matches!(
        client
            .at(now)
            .offer(batch.as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Conditional))
    ));
    let mut repeated = client_for(suite_catalog(), Retention::Multi);
    for (token, anchor, kind) in [
        ("t1", CHILD, Kind::Allow),
        ("t2", OTHER, Kind::Conditional),
        ("t1", third, Kind::Allow),
    ] {
        let ticket = start(&mut repeated, anchor);
        assert!(
            repeated
                .receive(ticket, &reply("s", token, anchor, kind), now)
                .accepted()
        );
    }
    assert!(matches!(
        repeated
            .at(now)
            .offer(batch.as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Conditional))
    ));
}

#[test]
fn empty_and_discarded_replies_keep_repeated_tokens_distinct_without_storing_frames() {
    let batch = call(SUITE_BATCH_GET, batch_get_body(&[CHILD, OTHER]));
    let ceiling = Ceiling::Unrestricted;
    let now = ts(50, 0);
    for all_discarded in [false, true] {
        let mut client = client_for(suite_catalog(), Retention::Multi);
        let t1 = start(&mut client, CHILD);
        assert!(
            client
                .receive(t1, &reply("s", "t1", CHILD, Kind::Allow), now)
                .accepted()
        );
        let mut middle = reply("s", "t2", CHILD, Kind::Allow);
        if all_discarded {
            middle.key_sets[0].keys.push(text("widgets.list"));
        } else {
            middle.contexts.clear();
        }
        let t2 = start(&mut client, CHILD);
        assert!(client.receive(t2, &middle, now).accepted());
        let t3 = start(&mut client, OTHER);
        assert!(
            client
                .receive(t3, &reply("s", "t1", OTHER, Kind::Allow), now)
                .accepted()
        );
        assert!(matches!(
            client.at(now).offer(batch.as_call(), &ceiling),
            Ok(Offer::Atomic(Verdict::Unloaded))
        ));
        let t4 = start(&mut client, CHILD);
        assert!(
            client
                .receive(t4, &reply("s", "t1", CHILD, Kind::Allow), now)
                .accepted()
        );
        assert!(matches!(
            client.at(now).offer(batch.as_call(), &ceiling),
            Ok(Offer::Atomic(Verdict::Allow))
        ));
    }
}

#[test]
fn consecutive_empty_replies_preserve_snapshot_eras() {
    let batch = call(SUITE_BATCH_GET, batch_get_body(&[CHILD, OTHER]));
    let ceiling = Ceiling::Unrestricted;
    let now = ts(50, 0);

    let mut client = client_for(suite_catalog(), Retention::Multi);
    let t1 = start(&mut client, CHILD);
    assert!(
        client
            .receive(t1, &reply("s", "t1", CHILD, Kind::Allow), now)
            .accepted()
    );
    let mut empty_t2 = reply("s", "t2", CHILD, Kind::Allow);
    empty_t2.contexts.clear();
    let t2 = start(&mut client, CHILD);
    assert!(client.receive(t2, &empty_t2, now).accepted());
    let mut empty_t1 = reply("s", "t1", CHILD, Kind::Allow);
    empty_t1.contexts.clear();
    let t3 = start(&mut client, CHILD);
    assert!(client.receive(t3, &empty_t1, now).accepted());
    let t4 = start(&mut client, OTHER);
    assert!(
        client
            .receive(t4, &reply("s", "t1", OTHER, Kind::Allow), now)
            .accepted()
    );
    assert!(matches!(
        client.at(now).offer(batch.as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    let t5 = start(&mut client, CHILD);
    assert!(
        client
            .receive(t5, &reply("s", "t1", CHILD, Kind::Allow), now)
            .accepted()
    );
    assert!(matches!(
        client.at(now).offer(batch.as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));

    // A same-token empty reply does not split the active slot.
    let mut same = client_for(suite_catalog(), Retention::Multi);
    let s1 = start(&mut same, CHILD);
    assert!(
        same.receive(s1, &reply("s", "t1", CHILD, Kind::Allow), now)
            .accepted()
    );
    let s2 = start(&mut same, CHILD);
    assert!(same.receive(s2, &empty_t1, now).accepted());
    let s3 = start(&mut same, OTHER);
    assert!(
        same.receive(s3, &reply("s", "t1", OTHER, Kind::Allow), now)
            .accepted()
    );
    assert!(matches!(
        same.at(now).offer(batch.as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));
}

#[test]
fn evict_expired_drops_oldest_expired_slots_without_resurrection_or_split() {
    let ceiling = Ceiling::Unrestricted;
    let now = ts(50, 0);

    // Expired newer revocation behind a live ancestor must stay retained.
    let mut rev = client_for(widgets_catalog(), Retention::Multi);
    for (token, anchor, kind, expires) in [
        ("t1", TEAM, Kind::Allow, 500),
        ("t2", CHILD, Kind::Deny, 100),
    ] {
        let ticket = start(&mut rev, anchor);
        let mut r = reply("s", token, anchor, kind);
        r.stamp.expires = ts(expires, 0);
        assert!(rev.receive(ticket, &r, now).accepted());
    }
    assert_eq!(rev.evict_expired(ts(150, 0)), 0);
    assert!(matches!(
        rev.at(ts(150, 0))
            .offer(get_call(CHILD).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    assert_eq!(rev.evict_expired(ts(500, 0)), 2);
    assert!(matches!(
        rev.at(ts(500, 0))
            .offer(get_call(CHILD).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    assert_eq!(rev.at(ts(500, 0)).allowed_keys(&nm(TEAM)), None);

    // Expired prefix drops while keeping newer live slot.
    let mut prefix = client_for(widgets_catalog(), Retention::Multi);
    for (token, anchor, expires) in [("t1", CHILD, 100), ("t2", OTHER, 500)] {
        let ticket = start(&mut prefix, anchor);
        let mut r = reply("s", token, anchor, Kind::Allow);
        r.stamp.expires = ts(expires, 0);
        assert!(prefix.receive(ticket, &r, now).accepted());
    }
    assert_eq!(prefix.evict_expired(ts(150, 0)), 1);
    assert!(matches!(
        prefix
            .at(ts(150, 0))
            .offer(get_call(OTHER).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));
    assert!(matches!(
        prefix
            .at(ts(150, 0))
            .offer(get_call(CHILD).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));

    // Same-slot conflict stays intact until the entire slot expires.
    let mut conflict = client_for(widgets_catalog(), Retention::Multi);
    for (anchor, kind, expires) in [(TEAM, Kind::Allow, 100), (CHILD, Kind::Deny, 500)] {
        let ticket = start(&mut conflict, anchor);
        let mut r = reply("s", "t1", anchor, kind);
        r.stamp.expires = ts(expires, 0);
        assert!(conflict.receive(ticket, &r, now).accepted());
    }
    assert_eq!(conflict.evict_expired(ts(150, 0)), 0);
    assert!(matches!(
        conflict
            .at(ts(150, 0))
            .offer(get_call(CHILD).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    assert_eq!(conflict.evict_expired(ts(500, 0)), 2);

    // Expired newer disjoint slot stays retained while an older slot is live.
    let mut tail = client_for(widgets_catalog(), Retention::Multi);
    for (token, anchor, kind, expires) in [
        ("t1", TEAM, Kind::Deny, 500),
        ("t2", "companies/A/teams/C", Kind::Allow, 100),
    ] {
        let ticket = start(&mut tail, anchor);
        let mut r = reply("s", token, anchor, kind);
        r.stamp.expires = ts(expires, 0);
        assert!(tail.receive(ticket, &r, now).accepted());
    }
    assert_eq!(tail.evict_expired(ts(150, 0)), 0);
    assert_eq!(tail.at(ts(150, 0)).allowed_keys(&Name::root()), None);
}

#[test]
fn retain_slots_drops_oldest_whole_slots_and_keeps_floor_and_in_flight_tickets() {
    let ceiling = Ceiling::Unrestricted;
    let now = ts(50, 0);
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    let third = "companies/A/teams/C/widgets/w1";
    for (token, anchor, kind) in [
        ("t1", CHILD, Kind::Allow),
        ("t1", OTHER, Kind::Deny),
        ("t2", third, Kind::Allow),
    ] {
        let ticket = start(&mut client, anchor);
        assert!(
            client
                .receive(ticket, &reply("s", token, anchor, kind), now)
                .accepted()
        );
    }
    assert_eq!(client.retain_slots(2), 0);
    assert_eq!(client.retain_slots(1), 2);
    assert!(matches!(
        client.at(now).offer(get_call(CHILD).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    assert!(matches!(
        client.at(now).offer(get_call(OTHER).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    assert!(matches!(
        client.at(now).offer(get_call(third).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));

    let in_flight = start(&mut client, CHILD);
    assert_eq!(client.retain_slots(0), 1);
    assert!(matches!(
        client.at(now).offer(get_call(third).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    let (query, _) = client.dispatch_root().unwrap();
    assert_eq!(query.floor.as_deref(), Some("t2"));
    assert!(
        client
            .receive(in_flight, &reply("s", "t3", CHILD, Kind::Allow), now)
            .accepted()
    );
    assert!(matches!(
        client.at(now).offer(get_call(CHILD).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));
}

#[test]
fn compaction_preserves_covering_ancestor_and_same_slot_shadowing() {
    let ceiling = Ceiling::Unrestricted;
    let now = ts(50, 0);
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    for (token, anchor, kind, expires) in [
        ("t1", TEAM, Kind::Allow, 200),
        ("t2", CHILD, Kind::Deny, 200),
        ("t3", TEAM, Kind::Allow, 200),
    ] {
        let ticket = start(&mut client, anchor);
        let mut r = reply("s", token, anchor, kind);
        r.stamp.expires = ts(expires, 0);
        assert!(client.receive(ticket, &r, now).accepted());
    }
    assert!(matches!(
        client.at(now).offer(get_call(CHILD).as_call(), &ceiling),
        Ok(Offer::Atomic(Verdict::Allow))
    ));
    assert_eq!(
        client.at(now).allowed_keys(&nm(TEAM)).unwrap(),
        ["widgets.get"]
    );

    // A newer empty context at the same anchor shadows an older Allow permanently.
    let mut empty = reply("s", "t3", TEAM, Kind::Allow);
    empty.stamp.expires = ts(100, 0);
    empty.contexts[0].claims.clear();
    let ticket = start(&mut client, TEAM);
    assert!(client.receive(ticket, &empty, now).accepted());
    for at in [ts(50, 0), ts(150, 0)] {
        assert!(matches!(
            client.at(at).offer(get_call(CHILD).as_call(), &ceiling),
            Ok(Offer::Atomic(Verdict::Unloaded))
        ));
    }
}

#[test]
fn multi_floor_reset_and_profile_downgrade_do_not_resurrect_a_grant() {
    use authz::client::{Receipt, Rejection};
    let mut client = client_for(widgets_catalog(), Retention::Multi);
    let now = ts(100, 0);
    let first = start(&mut client, TEAM);
    let other = start(&mut client, OTHER);
    let late = start(&mut client, TEAM);
    let advance = start(&mut client, TEAM);
    assert!(
        client
            .receive(other, &reply("s", "1", OTHER, Kind::Allow), now)
            .accepted()
    );
    assert!(
        client
            .receive(first, &reply("s", "1", TEAM, Kind::Allow), now)
            .accepted()
    );
    for name in [CHILD, OTHER] {
        assert_eq!(
            client.at(now).allowed_keys(&nm(name)).unwrap(),
            ["widgets.get"]
        );
    }
    assert!(matches!(
        client.receive(late, &reply("s", "2", TEAM, Kind::Allow), now),
        Receipt::Rejected(Rejection::StaleFloor)
    ));
    assert!(matches!(
        client.receive(advance, &reply("new", "1", TEAM, Kind::Allow), now),
        Receipt::Rejected(Rejection::StaleFloor)
    ));
    let revocation = start(&mut client, TEAM);
    assert!(
        client
            .receive(revocation, &reply("s", "2", TEAM, Kind::Deny), now)
            .accepted()
    );
    assert_eq!(client.at(now).allowed_keys(&nm(CHILD)), Some(vec![]));
    assert!(
        client
            .at(now)
            .with_profile(Profile::GrantShaped)
            .allowed_keys(&nm(CHILD))
            .is_none()
    );
    assert!(matches!(
        client
            .at(now)
            .with_profile(Profile::GrantShaped)
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    let stale = start(&mut client, OTHER);
    let switch = start(&mut client, TEAM);
    assert!(
        client
            .receive(switch, &reply("new", "2", TEAM, Kind::Allow), now)
            .accepted()
    );
    assert!(matches!(
        client.receive(stale, &reply("s", "2", OTHER, Kind::Allow), now),
        Receipt::Ignored
    ));
    assert_eq!(client.subject_context(), Some("new"));
    assert!(client.at(now).allowed_keys(&nm(OTHER)).is_none());
    let before = start(&mut client, TEAM);
    client.invalidate();
    assert!(matches!(
        client.receive(before, &reply("new", "2", TEAM, Kind::Allow), now),
        Receipt::Ignored
    ));
    assert!(client.at(now).allowed_keys(&nm(CHILD)).is_none());
}

#[test]
fn client_with_etag_detects_first_reply_drift_and_survives_sign_in() {
    use authz::client::{Features, RefreshAction};
    use authz::descriptor::AuthzExtensions;
    let now = ts(100, 0);
    assert_eq!(
        Client::new(widgets_catalog(), "s1", Retention::Single)
            .unwrap()
            .with_etag("")
            .err(),
        Some(ClientError::EmptyEtag)
    );
    let server = direct_query_server();
    let mut matching = Client::new(widgets_catalog(), "s1", Retention::Single)
        .unwrap()
        .with_etag(server.descriptor_etag())
        .unwrap();
    assert_eq!(matching.loaded_etag(), Some(server.descriptor_etag()));
    let (query, ticket) = matching.dispatch_root().unwrap();
    let out = server
        .query_permission_contexts(&caller(), &query, &snapshot_current("t1", 200))
        .unwrap();
    let receipt = matching.receive(ticket, out.response(), now);
    assert!(receipt.accepted());
    assert_eq!(receipt.refresh(), RefreshAction::None);

    let mut drifted = Client::from_descriptors(
        WIDGETS_PB,
        SERVICE,
        AuthzExtensions::REFERENCE,
        Features::Core,
        "s1",
        Retention::Single,
    )
    .unwrap()
    .with_etag("\"build-v0\"")
    .unwrap();
    assert_eq!(drifted.loaded_etag(), Some("\"build-v0\""));
    let (query, ticket) = drifted.dispatch_root().unwrap();
    let out = server
        .query_permission_contexts(&caller(), &query, &snapshot_current("t1", 200))
        .unwrap();
    let receipt = drifted.receive(ticket, out.response(), now);
    assert!(receipt.accepted());
    assert_eq!(receipt.refresh(), RefreshAction::RefreshDescriptors);
    drifted.sign_in("s2").unwrap();
    assert_eq!(drifted.loaded_etag(), Some("\"build-v0\""));
}

/// Every method leaves its decision to a named handler and no resource is
/// declared, so the catalog needs no logical API name.
fn handler_only_catalog() -> Catalog {
    use crate::support::desc::*;
    let request = message_def("PingRequest", &[field_def("name", 1, 9, &[])], &[]);
    let authz = method_options(msg(&[handler_policy("ping")]));
    let rpc = rpc_def(
        "Ping",
        ".plain.v1.PingRequest",
        ".plain.v1.PingRequest",
        &[rec(4, &authz)],
        &[],
    );
    let service = service_def("PlainService", &[], &[rpc]);
    let mut files = base_files();
    files.push(proto3_file(
        "plain.proto",
        "plain.v1",
        &["authz/v1/annotations.proto"],
        &[rec(4, &request), rec(6, &service)],
    ));
    catalog(&file_set(&files), "plain.v1.PlainService")
}

#[test]
fn a_client_needs_a_logical_service_and_a_session() {
    assert_eq!(handler_only_catalog().api_service(), None);
    assert_eq!(
        Client::new(handler_only_catalog(), "s1", Retention::Multi).err(),
        Some(ClientError::NoService)
    );
    assert_eq!(
        Client::new(widgets_catalog(), "", Retention::Multi).err(),
        Some(ClientError::EmptySession)
    );
    let mut client = Client::new(widgets_catalog(), "s1", Retention::Multi).unwrap();
    let ticket = start(&mut client, TEAM);
    assert_eq!(client.sign_in("").err(), Some(ClientError::EmptySession));
    // A refused sign-in changes nothing, so the reply still arrives.
    let now = ts(100, 0);
    assert!(
        client
            .receive(ticket, &reply("s", "1", TEAM, Kind::Allow), now)
            .accepted()
    );
}

/// A whole snapshot that allows one key everywhere.
fn root_reply(token: &str) -> Response {
    let keys = vec![text("widgets.get")];
    let everywhere = group(Scope::Root, 1, Kind::Allow, vec![]);
    response(
        stamp("s", token, "e", 200),
        Profile::GrantShaped,
        vec![KeySet { id: 1, keys }],
        vec![context(&Name::root(), vec![everywhere])],
    )
}

#[test]
fn a_fetch_ends_the_same_however_its_reply_is_given() {
    use authz::client::Delivery;
    use authz::request::Encoding;
    let now = ts(100, 0);
    let sent = root_reply("1");
    let raw = [
        (Encoding::Protobuf, sent.encode_protobuf()),
        (Encoding::ProtoJson, sent.encode_protojson()),
    ];
    let raw = raw.map(|(encoding, bytes)| Delivery::RawBytes { encoding, bytes });
    for mode in [Retention::Single, Retention::Multi] {
        for delivery in raw.iter().cloned().chain([Delivery::Typed(sent.clone())]) {
            let mut client = Client::new(widgets_catalog(), "s1", mode).unwrap();
            let (_, ticket) = client.dispatch_root().unwrap();
            assert!(client.finish(ticket, delivery, now).accepted());
            assert!(client.at(now).allowed_keys(&nm(CHILD)).is_some());
        }
    }
}

#[test]
fn a_fetch_without_a_reply_leaves_the_evidence_until_it_expires() {
    use authz::client::{Delivery, Receipt};
    let now = ts(100, 0);
    for mode in [Retention::Single, Retention::Multi] {
        for ended in [Delivery::TransportError, Delivery::Cancelled] {
            let mut client = Client::new(widgets_catalog(), "s1", mode).unwrap();
            let (_, ticket) = client.dispatch_root().unwrap();
            let sent = Delivery::Typed(root_reply("1"));
            assert!(client.finish(ticket, sent, now).accepted());

            let (_, ticket) = client.dispatch_root().unwrap();
            assert!(matches!(
                client.finish(ticket, ended.clone(), now),
                Receipt::Unchanged
            ));
            assert!(client.at(now).allowed_keys(&nm(CHILD)).is_some());
            assert!(client.at(ts(10_000, 0)).allowed_keys(&nm(CHILD)).is_none());
            let (query, late) = client.dispatch_root().unwrap();
            assert_eq!(query.floor.as_deref(), Some("1"));

            // The end of a fetch that no longer counts is not news.
            client.invalidate();
            assert!(matches!(client.finish(late, ended, now), Receipt::Ignored));
        }
    }
}

#[test]
fn a_body_that_cannot_be_read_clears_a_single_snapshot() {
    use authz::client::{Delivery, Receipt, Rejection};
    use authz::request::Encoding;
    let now = ts(100, 0);
    let mut unknown = root_reply("2").encode_protobuf();
    // `profile` is the last value of the field. No profile has the number 9.
    unknown.extend([0x30, 9]);
    let cases = [
        (Encoding::Protobuf, unknown, Rejection::WrongProfile),
        (Encoding::Protobuf, vec![0x0a, 9], Rejection::Malformed),
        (Encoding::ProtoJson, b"{".to_vec(), Rejection::Malformed),
        (Encoding::ProtoJson, vec![b'"', 0xff], Rejection::Malformed),
        (
            Encoding::ProtoJson,
            vec![b' '; (4 << 20) + 1],
            Rejection::Malformed,
        ),
    ];
    for (encoding, bytes, reason) in cases {
        for mode in [Retention::Single, Retention::Multi] {
            let mut client = Client::new(widgets_catalog(), "s1", mode).unwrap();
            let (_, ticket) = client.dispatch_root().unwrap();
            let sent = Delivery::Typed(root_reply("1"));
            assert!(client.finish(ticket, sent, now).accepted());

            let (_, ticket) = client.dispatch_root().unwrap();
            let bytes = bytes.clone();
            let end = client.finish(ticket, Delivery::RawBytes { encoding, bytes }, now);
            let is_kept = client.at(now).allowed_keys(&nm(CHILD)).is_some();
            match mode {
                Retention::Single => assert!(!is_kept && is(end, Receipt::Cleared(reason))),
                Retention::Multi => assert!(is_kept && is(end, Receipt::Rejected(reason))),
            }
        }
    }
    fn is(one: Receipt, other: Receipt) -> bool {
        match (one, other) {
            (Receipt::Cleared(one), Receipt::Cleared(other))
            | (Receipt::Rejected(one), Receipt::Rejected(other)) => one == other,
            _ => false,
        }
    }
}

#[test]
fn refreshing_the_catalog_drops_evidence_and_keeps_the_floor() {
    use authz::client::Receipt;
    let now = ts(100, 0);
    let mut client = Client::new(widgets_catalog(), "s1", Retention::Multi)
        .unwrap()
        .with_etag("\"v0\"")
        .unwrap();
    let ticket = start(&mut client, TEAM);
    assert!(
        client
            .receive(ticket, &reply("s", "7", TEAM, Kind::Allow), now)
            .accepted()
    );
    assert!(client.at(now).allowed_keys(&nm(CHILD)).is_some());

    // A refused refresh leaves the client as it was.
    for (next, etag, error) in [
        (widgets_catalog(), "", ClientError::EmptyEtag),
        (handler_only_catalog(), "\"v1\"", ClientError::NoService),
        (
            catalog(include_bytes!("../fixtures/delegation.pb"), "shop.v1.Shop"),
            "\"v1\"",
            ClientError::NoService,
        ),
    ] {
        assert_eq!(client.refresh_catalog(next, etag).err(), Some(error));
        assert_eq!(client.loaded_etag(), Some("\"v0\""));
        assert!(client.at(now).allowed_keys(&nm(CHILD)).is_some());
    }

    // Evidence was read with the old descriptors, and so was any reply that
    // is still on its way. The floor and the subject belong to the session.
    let late = start(&mut client, TEAM);
    client.refresh_catalog(get_catalog(), "\"v1\"").unwrap();
    assert_eq!(client.loaded_etag(), Some("\"v1\""));
    assert!(client.catalog().method(LIST).is_none());
    assert!(client.at(now).allowed_keys(&nm(CHILD)).is_none());
    assert!(matches!(
        client.receive(late, &reply("s", "8", TEAM, Kind::Allow), now),
        Receipt::Ignored
    ));
    assert_eq!(client.subject_context(), Some("s"));
    let (query, _) = client
        .dispatch(vec![nm(TEAM)], Profile::ScopedClaims)
        .unwrap();
    assert_eq!(query.floor.as_deref(), Some("7"));
}

#[test]
fn stateless_root_snapshot_checks_etag_and_supports_listing_and_aliases() {
    use authz::client::{AliasHint, RefreshAction, Unavailable};
    let catalog = widgets_catalog();
    let server = direct_query_server();
    let now = ts(100, 0);
    let query = Query {
        service: text(DOMAIN),
        anchors: vec![Name::root()],
        maximum: Profile::GrantShaped,
        floor: None,
    };
    let out = server
        .query_permission_contexts(&caller(), &query, &snapshot_current("t1", 200))
        .unwrap();
    let reply = out.response();

    let fresh = catalog.root_snapshot(reply, Some(server.descriptor_etag()), now);
    assert!(fresh.accepted());
    assert_eq!(fresh.refresh(), RefreshAction::None);
    assert_eq!(fresh.descriptor_etag(), Some(server.descriptor_etag()));
    assert_eq!(fresh.discarded_contexts(), 0);
    assert_eq!(
        fresh.advice().allowed_keys(&nm(CHILD)).unwrap(),
        ["widgets.get"]
    );
    assert_eq!(
        fresh
            .advice()
            .usable_methods_at(&nm(TEAM), &Ceiling::Unrestricted),
        [GET, LIST]
    );
    let discovered = fresh.advice().discover(&Ceiling::Unrestricted);
    assert_eq!(discovered.len(), 2);
    assert_eq!(discovered[0].rpc(), GET);
    assert_eq!(discovered[1].rpc(), LIST);

    let alias_call = get_call("companies/A/teams/latest/widgets/w1");
    let alias_hint = AliasHint::Resolved {
        supplied: nm("companies/A/teams/latest"),
        target: nm(TEAM),
    };
    assert!(matches!(
        fresh.advice().offer_with_aliases(
            alias_call.as_call(),
            &Ceiling::Unrestricted,
            &[alias_hint],
        ),
        Ok(Offer::Atomic(Verdict::Allow))
    ));

    // Reuse the same borrowed Catalog with a stale tag: drift is signaled without re-parsing.
    let drifted = catalog.root_snapshot(reply, Some("\"server-v0\""), now);
    assert!(drifted.accepted());
    assert_eq!(drifted.refresh(), RefreshAction::RefreshDescriptors);
    assert_eq!(drifted.descriptor_etag(), Some(server.descriptor_etag()));
    assert!(matches!(
        drifted
            .advice()
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Allow))
    ));

    // An incomplete or expired reply is not accepted and never triggers a descriptor refresh.
    let mut incomplete = reply.clone();
    incomplete.contexts[0].descendants_omitted = true;
    let rejected = catalog.root_snapshot(&incomplete, Some("\"server-v0\""), now);
    assert!(!rejected.accepted());
    assert_eq!(rejected.refresh(), RefreshAction::None);
    assert_eq!(rejected.descriptor_etag(), None);
    assert!(matches!(
        rejected
            .advice()
            .offer(get_call(CHILD).as_call(), &Ceiling::Unrestricted),
        Ok(Offer::Atomic(Verdict::Unloaded))
    ));
    let deny_ceiling = Ceiling::Restricted(vec![]);
    assert_eq!(
        rejected
            .advice()
            .offer(get_call(CHILD).as_call(), &deny_ceiling)
            .err(),
        Some(Unavailable::Ceiling)
    );
}
