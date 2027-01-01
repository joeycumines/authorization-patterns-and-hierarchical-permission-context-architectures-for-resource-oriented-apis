//! Batch steps (§4.3), hoisted fields (§4.5) and the disclosure rule for
//! universal checks (§3.6).

use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::{AccessClass, Catalog, PartialSuccess};
use authz::policy::{Boundary, Policy, VisibleParent};
use authz::policy::{ErrorPolicy, Facts, Grant, Selection, Selector};
use authz::server::{Code, Effect, Evidence, Handlers, Obligation, Presence, Server, Status, Step};

use crate::support::desc::*;
use crate::support::*;

const SECOND: &str = "companies/A/teams/B/widgets/w2";
/// `BatchUpdateWidgets` with an optional top-level parent and one field
/// guard, `setOwner`.
const PARENTED: &str = "widgets.v1.WidgetService/BatchUpdateWidgets";

fn parented_catalog() -> Catalog {
    catalog(
        include_bytes!("../fixtures/archetypes_batch_admin.pb"),
        SERVICE,
    )
}

fn operations(names: &[&str]) -> Vec<Selector> {
    names.iter().map(|name| operation_selector(name)).collect()
}

fn holding(scope: Name, names: &[&str]) -> Policy {
    let mut policy = Policy::new();
    policy.assign_subject("alice", permit(scope, operations(names)));
    policy
}

fn indexed(catalog: Catalog, policy: Policy) -> Server {
    indexed_server_with(catalog, policy, ErrorPolicy::FailClosed)
}

/// What a batch is refused with if every resource that it asks for exists.
fn refusal(server: &Server, rpc: &str, body: Vec<u8>) -> Option<Status> {
    let pin = server.pin(&caller(), "r1").unwrap();
    with_rows(pin.authorize(call(rpc, body).as_call()), &[]).err()
}

fn code(server: &Server, rpc: &str, body: Vec<u8>) -> Option<Code> {
    refusal(server, rpc, body).map(|status| status.code())
}

/// A `BatchUpdateWidgetsRequest` of the parented fixture.
fn parented(parent: &str, items: &[Vec<u8>]) -> Vec<u8> {
    let mut body = Vec::new();
    if !parent.is_empty() {
        body.extend(bytes_field(1, parent.as_bytes()));
    }
    for item in items {
        body.extend(message_field(2, item));
    }
    body
}

fn private_forbid(scope: &str, operation: &str) -> Grant {
    let mut grant = Grant::forbid(nm(scope), Selection::Selectors(operations(&[operation])));
    grant = grant.private();
    grant
}

fn team_boundary(key: &str) -> Boundary {
    Boundary {
        key: text(key),
        level: pattern(&["companies", "{company}", "teams", "{team}"]),
    }
}

/// The resources that a call asks for, without more than whether they exist, and
/// what it is refused with if these are missing.
fn lacking(server: &Server, rpc: &str, body: &[u8], missing: &[&str]) -> (Vec<String>, Code) {
    let pin = server.pin(&caller(), "r1").unwrap();
    let mut step = pin.authorize(call(rpc, body.to_vec()).as_call());
    let mut asked = Vec::new();
    while let Ok(Step::Pending(pending)) = step {
        let name = row_demand(&pending).target().clone();
        let row = if missing.contains(&name.as_str()) {
            Presence::Absent
        } else {
            member()
        };
        let row = observation(&name, "r1", row);
        asked.push(name.as_str().to_owned());
        step = pending.resume(Evidence::Row(row));
    }
    (asked, step.err().expect("the call is refused").code())
}

/// §4.3: once the caller is authorized, a missing resource is what an atomic
/// batch reports, even if something else is wrong with the request.
#[test]
fn a_missing_resource_comes_before_whatever_else_is_wrong() {
    let all = ["update", "setOwner"];
    let server = server_with(parented_catalog(), holding(Name::root(), &all));
    let good = |name| update_body(name, &[], None, false);
    let nameless = || message_field(1, &bytes_field(3, b"bob"));
    let malformed = |name| update_body(name, &[], Some(&["owner..x"]), false);
    for (about, parent, items, asked) in [
        ("empty", TEAM, vec![], &[TEAM][..]),
        (
            "twice",
            TEAM,
            vec![good(CHILD), good(CHILD)],
            &[CHILD, TEAM],
        ),
        (
            "nameless",
            TEAM,
            vec![good(CHILD), nameless()],
            &[CHILD, TEAM],
        ),
        (
            "elsewhere",
            TEAM,
            vec![good(CHILD), good(OTHER)],
            &[CHILD, OTHER, TEAM],
        ),
        (
            "a malformed mask",
            TEAM,
            vec![malformed(CHILD), good(SECOND)],
            &[CHILD, SECOND, TEAM],
        ),
        // Nothing says that there is a company at all, as it is no resource of
        // this API (§3.4).
        (
            "a malformed parent",
            "companies/A",
            vec![good(CHILD)],
            &[CHILD],
        ),
    ] {
        let body = parented(parent, &items);
        let (found, code) = lacking(&server, PARENTED, &body, &[]);
        assert_eq!(found, asked, "{about}");
        assert_eq!(code, Code::InvalidArgument, "{about}");
        for name in asked {
            let (found, code) = lacking(&server, PARENTED, &body, &[name]);
            assert_eq!(found, asked, "{about} {name}");
            assert_eq!(code, Code::NotFound, "{about} {name}");
        }
    }
    // If nothing else is wrong, the handler finds out.
    let pin = server.pin(&caller(), "r1").unwrap();
    let body = parented(TEAM, &[good(CHILD), good(SECOND)]);
    let step = pin.authorize(call(PARENTED, body).as_call());
    assert!(matches!(step, Ok(Step::Ready(_))));
}

/// Whether a parent exists is only for a caller who holds the keys of the batch
/// throughout it. Another one is told what is wrong with the request, and that
/// says nothing about the parent.
#[test]
fn a_batch_does_not_show_that_its_parent_is_missing() {
    let mut policy = holding(nm(CHILD), &["update"]);
    policy.assign_subject("alice", permit(nm(OTHER), operations(&["update"])));
    let server = server_with(parented_catalog(), policy);
    let body = parented(
        TEAM,
        &[
            update_body(CHILD, &[], None, false),
            update_body(OTHER, &[], None, false),
        ],
    );
    let (asked, code) = lacking(&server, PARENTED, &body, &[TEAM]);
    assert_eq!(asked, [CHILD, OTHER]);
    assert_eq!(code, Code::InvalidArgument);
}

/// What an item creates need not exist.
#[test]
fn an_invalid_batch_does_not_ask_for_what_it_creates() {
    let server = server_with(
        suite_catalog(),
        holding(Name::root(), &["update", "create"]),
    );
    let item = |name, creates| update_body(name, &[], None, creates);
    for (items, hoisted, asked) in [
        ([item(CHILD, true), item(CHILD, false)], false, &[CHILD][..]),
        ([item(CHILD, true), item(CHILD, true)], false, &[]),
        ([item(CHILD, false), item(CHILD, false)], true, &[]),
    ] {
        let body = batch_update_body(&items, None, hoisted);
        let (found, code) = lacking(&server, SUITE_BATCH_UPDATE, &body, &[]);
        assert_eq!(found, asked);
        assert_eq!(code, Code::InvalidArgument);
    }
}

/// Whether the parent of what a batch creates is there is for the handler to
/// find out, as for a Create, also if the batch needs another permission on it.
#[test]
fn an_invalid_batch_does_not_ask_for_the_parent_of_what_it_creates() {
    let widget = field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]);
    let one = [parent_request_field(), widget];
    let item = str_field(6, ".etag.v1.CreateWidgetRequest");
    let items = repeated_field_def("requests", 2, 11, &[item]);
    let catalog = api(
        "BatchCreateWidgets",
        requirements(&[
            requirement(2, "create", Some("requests[].parent"), None, &[]),
            requirement(6, "fill", Some("parent"), None, &[]),
        ]),
        ".google.longrunning.Operation",
        false,
        &[
            message_def("CreateWidgetRequest", &one, &[]),
            message_def(
                "BatchCreateWidgetsRequest",
                &[parent_request_field(), items],
                &[],
            ),
        ],
    );
    let server = server_with(catalog, holding(Name::root(), &["create", "fill"]));
    let rpc = "etag.v1.WidgetService/BatchCreateWidgets";
    let elsewhere = bytes_field(1, b"companies/A/teams/C");
    let body = parented(TEAM, &[elsewhere]);
    let (asked, code) = lacking(&server, rpc, &body, &[]);
    assert_eq!((asked, code), (Vec::new(), Code::InvalidArgument));
}

#[test]
fn an_empty_batch_without_a_parent_is_denied() {
    let server = server_with(suite_catalog(), viewer_policy(Name::root()));
    assert_eq!(
        code(&server, SUITE_BATCH_GET, Vec::new()),
        Some(Code::PermissionDenied)
    );
    let mut policy = viewer_policy(Name::root());
    policy.visible_parents.push(VisibleParent {
        subject: text("alice"),
        scope: nm(TEAM),
    });
    policy.assign_subject("alice", forbid(nm(TEAM), vec![read_selector()]));
    let server = indexed(suite_catalog(), policy);
    assert_eq!(
        code(&server, SUITE_BATCH_GET, Vec::new()),
        Some(Code::PermissionDenied)
    );
}

#[test]
fn an_empty_batch_is_invalid_only_when_its_key_holds_below_the_whole_parent() {
    let allowed = server_with(parented_catalog(), holding(nm(TEAM), &["update"]));
    assert_eq!(
        code(&allowed, PARENTED, parented(TEAM, &[])),
        Some(Code::InvalidArgument)
    );
    assert_eq!(
        code(&allowed, PARENTED, parented("companies/A/teams/C", &[])),
        Some(Code::PermissionDenied)
    );
    // No parent supplied leaves no region to prove, whoever asks.
    let everywhere = server_with(parented_catalog(), holding(Name::root(), &["update"]));
    assert_eq!(
        code(&everywhere, PARENTED, Vec::new()),
        Some(Code::PermissionDenied)
    );
    let mut policy = holding(Name::root(), &["update"]);
    // Nothing here reads a widget, so only her own permit lets Alice name one.
    policy.assign_subject("alice", permit(nm(CHILD), operations(&["update"])));
    policy.assign_subject("alice", forbid(nm(CHILD), operations(&["update"])));
    let interrupted = indexed(parented_catalog(), policy);
    assert_eq!(
        code(&interrupted, PARENTED, parented(TEAM, &[])),
        Some(Code::PermissionDenied),
        "a forbid on one widget below the parent fails the universal check"
    );
}

#[test]
fn an_unbindable_item_needs_every_key_it_would_require() {
    // The second item names no widget but populates the guarded owner.
    let nameless = message_field(1, &bytes_field(3, b"bob"));
    let body = parented(TEAM, &[update_body(CHILD, &[], None, false), nameless]);
    let update_only = server_with(parented_catalog(), holding(nm(TEAM), &["update"]));
    assert_eq!(
        code(&update_only, PARENTED, body.clone()),
        Some(Code::PermissionDenied)
    );
    let both = server_with(
        parented_catalog(),
        holding(nm(TEAM), &["update", "setOwner"]),
    );
    assert_eq!(
        code(&both, PARENTED, body),
        Some(Code::InvalidArgument),
        "the item is malformed and the caller may know it"
    );
}

#[test]
fn a_denied_item_outweighs_an_unbindable_one() {
    let body = parented(TEAM, &[Vec::new(), update_body(OTHER, &[], None, false)]);
    let server = server_with(parented_catalog(), holding(nm(TEAM), &["update"]));
    assert_eq!(code(&server, PARENTED, body), Some(Code::PermissionDenied));
}

#[test]
fn an_item_outside_the_top_level_parent_is_invalid_once_authorized() {
    let body = parented(TEAM, &[update_body(OTHER, &[], None, false)]);
    let wide = server_with(parented_catalog(), holding(Name::root(), &["update"]));
    assert_eq!(
        code(&wide, PARENTED, body.clone()),
        Some(Code::InvalidArgument)
    );
    let narrow = server_with(parented_catalog(), holding(nm(TEAM), &["update"]));
    assert_eq!(code(&narrow, PARENTED, body), Some(Code::PermissionDenied));
}

#[test]
fn a_batch_may_omit_its_optional_parent() {
    let body = parented("", &[update_body(CHILD, &[], None, false)]);
    let server = server_with(parented_catalog(), holding(nm(TEAM), &["update"]));
    assert_eq!(code(&server, PARENTED, body), None);
}

#[test]
fn a_malformed_top_level_parent_is_invalid_once_the_items_are_authorized() {
    let body = parented("companies/A", &[update_body(CHILD, &[], None, false)]);
    let allowed = server_with(parented_catalog(), holding(nm(TEAM), &["update"]));
    assert_eq!(
        code(&allowed, PARENTED, body.clone()),
        Some(Code::InvalidArgument)
    );
    let denied = server_with(parented_catalog(), holding(nm(TEAM), &["setOwner"]));
    assert_eq!(code(&denied, PARENTED, body), Some(Code::PermissionDenied));
}

#[test]
fn duplicate_items_are_invalid_after_authorization() {
    let twice = |name: &str| {
        let item = message_field(1, &bytes_field(1, name.as_bytes()));
        concat(&[item.clone(), item])
    };
    let server = server_with(suite_catalog(), viewer_policy(nm(TEAM)));
    assert_eq!(
        code(&server, SUITE_BATCH_GET, twice(CHILD)),
        Some(Code::InvalidArgument)
    );
    assert_eq!(
        code(&server, SUITE_BATCH_GET, twice(OTHER)),
        Some(Code::PermissionDenied)
    );
}

#[test]
fn both_the_hoisted_and_the_item_mask_are_authorized_before_they_are_compared() {
    let body = batch_update_body(
        &[update_body(CHILD, &[], Some(&["slot"]), false)],
        Some(&["display_name"]),
        false,
    );
    // `slot` shares a oneof with the guarded `owner`.
    let without = server_with(suite_catalog(), holding(nm(TEAM), &["update", "setOwner"]));
    assert_eq!(
        code(&without, SUITE_BATCH_UPDATE, body.clone()),
        Some(Code::PermissionDenied),
        "the hoisted mask writes display_name"
    );
    let with = server_with(
        suite_catalog(),
        holding(nm(TEAM), &["update", "setOwner", "setDisplayName"]),
    );
    assert_eq!(
        code(&with, SUITE_BATCH_UPDATE, body),
        Some(Code::InvalidArgument),
        "the masks differ"
    );
}

#[test]
fn a_batch_denial_echoes_the_parent_as_supplied() {
    let server = server_with(parented_catalog(), holding(nm(SECOND), &["update"]));
    let status = refusal(
        &server,
        PARENTED,
        parented(TEAM, &[update_body(CHILD, &[], None, false)]),
    )
    .unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(status.resource().as_bytes(), TEAM.as_bytes());
    let status = refusal(
        &server,
        PARENTED,
        parented("", &[update_body(CHILD, &[], None, false)]),
    )
    .unwrap();
    assert!(status.resource().is_empty(), "no item is identified");
}

#[test]
fn universal_checks_do_not_depend_on_whether_a_private_rule_exists() {
    let open = || {
        let mut policy = viewer_policy(Name::root());
        policy.assign_subject("alice", permit(Name::root(), operations(&["update"])));
        policy.boundaries.push(team_boundary("widgets.list"));
        policy.boundaries.push(team_boundary("widgets.update"));
        policy
    };
    let hidden = || {
        let mut policy = open();
        policy.assign_subject("alice", private_forbid("companies/A/teams/D", "list"));
        policy.assign_subject("alice", private_forbid("companies/A/teams/D", "update"));
        policy
    };
    // Above the boundary both deployments give the same refusal.
    let wildcard = bytes_field(1, b"companies/A/teams/-");
    for policy in [open(), hidden()] {
        let server = indexed(widgets_catalog_with_update(), policy);
        assert_eq!(
            code(&server, SUITE_LIST, wildcard.clone()),
            Some(Code::PermissionDenied)
        );
        // At the boundary the key is decided as usual.
        assert_eq!(
            code(&server, SUITE_LIST, bytes_field(1, TEAM.as_bytes())),
            None
        );
    }
    // A key without a boundary admits no private rule.
    let server = indexed(suite_catalog(), viewer_policy(Name::root()));
    assert_eq!(code(&server, SUITE_LIST, wildcard), None);

    for (policy, expected) in [
        (open(), Code::InvalidArgument),
        (hidden(), Code::InvalidArgument),
    ] {
        let server = indexed(parented_catalog(), without_list(policy));
        assert_eq!(
            code(&server, PARENTED, parented(TEAM, &[])),
            Some(expected),
            "a private rule at the boundary is not below this parent"
        );
    }
}

/// The suite declares both `widgets.list` and `widgets.update`.
fn widgets_catalog_with_update() -> Catalog {
    suite_catalog()
}

/// The batch fixture serves no reads, so drop what it cannot select.
fn without_list(mut policy: Policy) -> Policy {
    policy.roles.clear();
    policy
        .boundaries
        .retain(|boundary| boundary.key == text("widgets.update"));
    let update = operation_selector("update").action;
    policy.bindings.retain(|binding| {
        matches!(binding.grant.selection(), Selection::Selectors(selectors)
            if selectors.iter().all(|selector| same_action(&selector.action, &update)))
    });
    policy
}

fn same_action(left: &authz::policy::Action, right: &authz::policy::Action) -> bool {
    use authz::policy::Action;
    matches!((left, right), (Action::Operation(a), Action::Operation(b)) if a == b)
}

#[test]
fn a_context_above_a_privacy_boundary_says_nothing_about_the_key() {
    let open = || {
        let mut policy = viewer_policy(Name::root());
        policy.boundaries.push(team_boundary("widgets.get"));
        policy
    };
    let mut hidden = open();
    hidden.assign_subject("alice", private_forbid("companies/A/teams/D", "get"));
    let answer = |policy: Policy, anchor: &str| {
        let server = indexed(widgets_catalog(), policy);
        let response = server
            .query_permission_contexts(
                &caller(),
                &query_for(&[anchor], Profile::ScopedClaims),
                &snapshot_current("v1:auth:1:1", 100),
            )
            .unwrap()
            .into_parts()
            .0;
        let names_get = response
            .key_sets
            .iter()
            .flat_map(|set| set.keys.iter())
            .any(|key| key.as_bytes() == b"widgets.get");
        (names_get, response.encode_protobuf())
    };
    let (claimed, without) = answer(open(), "companies/A");
    let (_, with) = answer(hidden, "companies/A");
    assert!(!claimed, "the key is nonprojecting above its boundary");
    assert_eq!(without, with);
    assert!(answer(open(), TEAM).0, "claims project at the boundary");
}

#[test]
fn a_credential_grant_obeys_the_privacy_rules_of_a_stored_one() {
    let mut bearer = caller();
    bearer = bearer.with_grants(authz::server::ResolvedGrants::Supplement(vec![
        private_forbid("companies/A/teams/D", "list"),
    ]));
    let server = indexed(suite_catalog(), viewer_policy(Name::root()));
    let status = server
        .pin(&bearer, "r1")
        .and_then(|pin| pin.authorize(call(SUITE_LIST, bytes_field(1, TEAM.as_bytes())).as_call()))
        .err()
        .expect("no boundary permits a private list rule");
    assert_eq!(status.code(), Code::ServerFault);
    assert_eq!(status.alerts().len(), 1);
    assert_eq!(status.alerts()[0].key(), "widgets.list");
}

#[test]
fn registration_with_handlers_refuses_what_no_handler_serves() {
    let register = |handlers| {
        authz::store::Store::new(suite_catalog(), Policy::new(), Projection::Direct)
            .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
            .is_ok()
    };
    assert!(
        !register(Handlers::none()),
        "Search declares an item_filter"
    );
    let mut handlers = Handlers::none();
    handlers.item_filters.push(text(SUITE_SEARCH));
    assert!(register(handlers));
}

const API: &str = "etag.v1.WidgetService";

/// A one-method API. `streaming` is the server-streaming flag of its RPC.
pub fn api(
    rpc: &str,
    authz: Vec<u8>,
    output: &str,
    streaming: bool,
    messages: &[Vec<u8>],
) -> Catalog {
    api_over(widget_message(), rpc, authz, output, streaming, messages)
}

/// The same, over a `Widget` message of the caller's choosing.
fn api_over(
    widget: Vec<u8>,
    rpc: &str,
    authz: Vec<u8>,
    output: &str,
    streaming: bool,
    messages: &[Vec<u8>],
) -> Catalog {
    let options = method_options(authz);
    api_with_options(widget, rpc, &options, output, streaming, messages)
}

/// The same, over the complete `MethodOptions` of its RPC.
pub fn api_with_options(
    widget: Vec<u8>,
    rpc: &str,
    options: &[u8],
    output: &str,
    streaming: bool,
    messages: &[Vec<u8>],
) -> Catalog {
    let mut extras = Vec::new();
    if streaming {
        extras.push(num(6, 1));
    }
    let method = rpc_def(
        rpc,
        &format!(".etag.v1.{rpc}Request"),
        output,
        &[rec(4, options)],
        &extras,
    );
    let options = if output == ".google.longrunning.Operation" {
        operation_options()
    } else {
        service_options(DOMAIN, true)
    };
    let service = service_def("WidgetService", &[rec(3, &options)], &[method]);
    let mut parts = vec![rec(4, &widget)];
    parts.extend(messages.iter().map(|message| rec(4, message)));
    parts.push(rec(6, &service));
    let mut files = base_files();
    files.push(operations_proto());
    files.push(proto3_file(
        "google/protobuf/field_mask.proto",
        "google.protobuf",
        &[],
        &[rec(
            4,
            &message_def("FieldMask", &[repeated_field_def("paths", 1, 9, &[])], &[]),
        )],
    ));
    files.push(proto3_file(
        "api.proto",
        "etag.v1",
        &[
            "google/protobuf/field_mask.proto",
            "authz/v1/annotations.proto",
            "google/api/resource.proto",
            "google/longrunning/operations.proto",
        ],
        &parts,
    ));
    catalog(&file_set(&files), API)
}

fn obligations_and_effects(
    server: &Server,
    rpc: &str,
    body: Vec<u8>,
) -> (Vec<&'static str>, String) {
    let proceed = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(rpc, body).as_call()))
        .unwrap_or_else(|status| panic!("refused: {:?}", status.code()));
    use authz::server::Evidence;
    let mut step = proceed;
    let mut obligations = Vec::new();
    let outcome = loop {
        match step {
            Step::Ready(outcome) => break outcome,
            Step::Pending(pending) => {
                let evidence = match pending.obligation() {
                    Obligation::FilterItems { .. } => {
                        obligations.push("items");
                        Evidence::Items {
                            revision: "r1".into(),
                            rows: vec![],
                        }
                    }
                    Obligation::FilterParents { .. } => {
                        obligations.push("parents");
                        Evidence::Parents {
                            revision: "r1".into(),
                            rows: vec![],
                        }
                    }
                    _ => panic!("only Search filtering was expected"),
                };
                step = pending.resume(evidence).unwrap();
            }
        }
    };
    let effect = match outcome.effects() {
        [Effect::ListRange(range)] => format!("range {}", range.atoms().len()),
        [Effect::OpenStream] => "stream".to_string(),
        [Effect::NoChange] => "none".to_string(),
        [Effect::Write(name)] => format!("write {}", name.as_str()),
        _ => "other".to_string(),
    };
    (obligations, effect)
}

#[test]
fn explicit_permissions_on_a_wildcard_parent_need_every_parent() {
    let list = || {
        let observe = requirement(1, "observe", None, None, &[rec(4, &[])]);
        let parents = requirement(1, "list", Some("parent"), None, &[str_field(8, "team")]);
        api(
            "ListWidgets",
            requirements(&[observe, parents]),
            ".etag.v1.ListWidgetsResponse",
            false,
            &[
                message_def("ListWidgetsRequest", &[parent_request_field()], &[]),
                message_def(
                    "ListWidgetsResponse",
                    &[repeated_field_def(
                        "widgets",
                        1,
                        11,
                        &[str_field(6, ".etag.v1.Widget")],
                    )],
                    &[],
                ),
            ],
        )
    };
    let rpc = "etag.v1.WidgetService/ListWidgets";
    let body = || bytes_field(1, b"companies/A/teams/-");
    let observer = |scope| {
        let mut policy = holding(scope, &["list"]);
        policy.assign_subject(
            "alice",
            permit(
                Name::root(),
                vec![Selector::operation("widgets.example/service", "observe")],
            ),
        );
        policy
    };
    let everywhere = server_with(list(), observer(nm("companies/A")));
    assert_eq!(
        obligations_and_effects(&everywhere, rpc, body()),
        (vec![], "range 4".to_string())
    );
    let one_team = server_with(list(), observer(nm(TEAM)));
    assert_eq!(code(&one_team, rpc, body()), Some(Code::PermissionDenied));
}

#[test]
fn a_streaming_search_still_owes_its_item_filter() {
    let search = requirement(1, "search", Some("parent"), None, &[]);
    let get = requirement(1, "get", Some("sample"), None, &[num(9, 0)]);
    let authz = concat(&[requirements(&[search, get]), item_filter("get")]);
    let catalog = api(
        "SearchWidgets",
        authz,
        ".etag.v1.SearchWidgetsResponse",
        true,
        &[
            message_def(
                "SearchWidgetsRequest",
                &[
                    parent_request_field(),
                    field_def("sample", 2, 9, &[rec(8, &resource_reference(TYPE))]),
                ],
                &[],
            ),
            message_def("SearchWidgetsResponse", &[], &[]),
        ],
    );
    let rpc = "etag.v1.WidgetService/SearchWidgets";
    let mut handlers = Handlers::none();
    handlers.item_filters.push(text(rpc));
    let server = authz::store::Store::new(
        catalog,
        holding(Name::root(), &["search", "get"]),
        Projection::Direct,
    )
    .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
    .unwrap();
    let body = concat(&[
        bytes_field(1, TEAM.as_bytes()),
        bytes_field(2, CHILD.as_bytes()),
    ]);
    assert_eq!(
        obligations_and_effects(&server, rpc, body),
        (vec!["items"], "stream".to_string())
    );
}

/// A stream can collide with a name like any other method (§4.3). The name is
/// decided before it opens, and opening it is all that is released.
#[test]
fn a_stream_that_creates_is_held_until_its_name_is_free() {
    let names = [CHILD, SECOND];
    let run = |rpc: &str, field: &str, operations: &[(u64, &str)], taken: Option<&str>| {
        let (number, extra) = (1, rec(8, &resource_reference(TYPE)));
        let is_batch = field.ends_with("[]");
        let message = match field.trim_end_matches("[]") {
            name if is_batch => repeated_field_def(name, number, 9, &[extra]),
            name => field_def(name, number, 9, &[extra]),
        };
        let needs: Vec<_> = operations
            .iter()
            .map(|(class, name)| requirement(*class, name, Some(field), None, &[]))
            .collect();
        let catalog = api(
            rpc,
            requirements(&needs),
            ".etag.v1.Widget",
            true,
            &[message_def(&format!("{rpc}Request"), &[message], &[])],
        );
        let held: Vec<_> = operations.iter().map(|(_, name)| *name).collect();
        let server = server_with(catalog, holding(Name::root(), &held));
        let count = if is_batch { 2 } else { 1 };
        let body: Vec<_> = names[..count]
            .iter()
            .map(|name| bytes_field(number as u32, name.as_bytes()))
            .collect();
        let rpc = format!("etag.v1.WidgetService/{rpc}");
        let pin = server.pin(&caller(), "r1")?;
        let mut step = pin.authorize(call(&rpc, concat(&body)).as_call())?;
        let mut asked = Vec::new();
        loop {
            let pending = match step {
                Step::Ready(ready) => {
                    let is_stream = |effect: &Effect| matches!(effect, Effect::OpenStream);
                    assert!(ready.effects().iter().all(is_stream));
                    assert_eq!(ready.effects().len(), count);
                    return Ok(asked);
                }
                Step::Pending(pending) => pending,
            };
            let Obligation::Destination { parent, id, .. } = pending.obligation() else {
                panic!("nothing else is asked");
            };
            let name = format!("{parent}/widgets/{id}");
            let row = if taken == Some(&name) {
                Presence::Member(Facts::unknown())
            } else {
                Presence::Absent
            };
            let observation = authz::server::Observation {
                name: nm(&name),
                revision: "r1".into(),
                row,
            };
            asked.push(name);
            step = pending.resume(Evidence::Destination(observation))?;
        }
    };
    let create: &[_] = &[(2, "import")];
    for (rpc, field, count) in [("ImportWidget", "name", 1), ("ImportWidgets", "names[]", 2)] {
        let asked =
            run(rpc, field, create, None).unwrap_or_else(|e: Status| panic!("{:?}", e.code()));
        assert_eq!(asked, names[..count]);
        let refusal = run(rpc, field, create, Some(names[count - 1]))
            .err()
            .unwrap();
        assert_eq!(
            refusal.code(),
            Code::PermissionDenied,
            "nothing shows the name"
        );
    }
    // What replaces a name may find it taken.
    let replace: &[_] = &[(4, "delete"), (2, "import")];
    for (rpc, field) in [("ResetWidget", "name"), ("ResetWidgets", "names[]")] {
        assert!(run(rpc, field, replace, None).is_ok_and(|asked| asked.is_empty()));
    }
}

#[test]
fn a_partial_batch_reports_each_item_at_its_index() {
    let catalog = || {
        api(
            "BatchUpdateWidgets",
            standard(&[]),
            ".google.longrunning.Operation",
            false,
            &[
                message_def(
                    "UpdateWidgetRequest",
                    &[field_def(
                        "widget",
                        1,
                        11,
                        &[str_field(6, ".etag.v1.Widget")],
                    )],
                    &[],
                ),
                message_def(
                    "BatchUpdateWidgetsRequest",
                    &[
                        parent_request_field(),
                        repeated_field_def(
                            "requests",
                            2,
                            11,
                            &[str_field(6, ".etag.v1.UpdateWidgetRequest")],
                        ),
                        field_def("return_partial_success", 3, 8, &[]),
                    ],
                    &[],
                ),
            ],
        )
    };
    let rpc = "etag.v1.WidgetService/BatchUpdateWidgets";
    let outside = "companies/A/teams/C/widgets/w1";
    let named = |name: &str| message_field(1, &bytes_field(1, name.as_bytes()));
    let finish = |scope: &str, items: &[Vec<u8>]| {
        let mut handlers = Handlers::none();
        handlers.partial_batches.push(text(rpc));
        let server = authz::store::Store::new(
            catalog(),
            holding(nm(scope), &["update"]),
            Projection::Direct,
        )
        .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
        .unwrap();
        let mut body = parented(TEAM, items);
        body.extend(int_field(3, 1));
        server
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body).as_call()))
            .map(finish_partial)
    };
    let run = |scope: &str, items: &[Vec<u8>]| {
        finish(scope, items).map(|outcome| {
            let failures: Vec<(usize, Code)> = outcome
                .failed_requests()
                .iter()
                .map(|(index, status)| (*index, status.code()))
                .collect();
            (outcome.effects().len(), failures)
        })
    };
    let items = [
        named(CHILD),
        named(outside),
        Vec::new(),
        named(SECOND),
        named(SECOND),
    ];
    let invalid = Code::InvalidArgument;
    let denied = Code::PermissionDenied;
    assert_eq!(
        run("companies/A", &items).unwrap(),
        (
            1,
            vec![(1, invalid), (2, invalid), (3, invalid), (4, invalid)]
        )
    );
    assert_eq!(
        run(TEAM, &items).unwrap(),
        (
            1,
            vec![(1, denied), (2, invalid), (3, invalid), (4, invalid)]
        )
    );
    assert_eq!(
        run(CHILD, &items).unwrap(),
        (1, vec![(1, denied), (2, denied), (3, denied), (4, denied)])
    );
    let aborted = run(CHILD, &items[1..]).unwrap_err();
    assert_eq!(aborted.code(), Code::Aborted);
    // An effect belongs to its request, whatever failed before it.
    let outcome = finish(CHILD, &[named(outside), named(CHILD)]).unwrap();
    assert!(outcome.effect_of(0).is_none());
    assert!(matches!(outcome.effect_of(1), Some(Effect::Write(name)) if *name == nm(CHILD)));
    assert!(outcome.effect_of(2).is_none());
    let failures = aborted.failed_requests();
    assert_eq!(failures.len(), 4);
    for (expected, (index, status)) in failures.iter().enumerate() {
        assert_eq!(expected, *index);
        assert_eq!(status.code(), denied);
    }
    assert_eq!(aborted.message(), "None of the requests succeeded.");
    assert!(!aborted.wire_eq(&Status::aborted(aborted.domain())));
    assert!(aborted.wire_eq(&aborted.clone()));
}

/// AIP-151 names a message of the same package without qualifying it, and
/// AIP-233 to AIP-235 name that message when every item fails.
#[test]
fn operation_metadata_decides_partial_success_and_its_error() {
    let update = message_def(
        "UpdateWidgetRequest",
        &[field_def(
            "widget",
            1,
            11,
            &[str_field(6, ".etag.v1.Widget")],
        )],
        &[],
    );
    let batch = message_def(
        "BatchUpdateWidgetsRequest",
        &[repeated_field_def(
            "requests",
            2,
            11,
            &[str_field(6, ".etag.v1.UpdateWidgetRequest")],
        )],
        &[],
    );
    let reports = |name| message_def(name, &[field_def("failed_requests", 1, 9, &[])], &[]);
    let build = |metadata: &str| {
        let info = concat(&[
            str_field(1, "BatchUpdateWidgetsResponse"),
            str_field(2, metadata),
        ]);
        let options = concat(&[method_options(standard(&[])), rec(1049, &info)]);
        api_with_options(
            widget_message(),
            "BatchUpdateWidgets",
            &options,
            ".google.longrunning.Operation",
            false,
            &[
                update.clone(),
                batch.clone(),
                reports("BatchUpdateWidgetsOperationMetadata"),
                message_def("Silent", &[], &[]),
            ],
        )
    };
    let rpc = "etag.v1.WidgetService/BatchUpdateWidgets";
    let partial = |catalog: &Catalog| {
        let batch = catalog.method(rpc).unwrap().batch().unwrap();
        batch.partial_success()
    };
    let items = [message_field(1, &bytes_field(1, CHILD.as_bytes()))];
    for metadata in [
        "BatchUpdateWidgetsOperationMetadata",
        "etag.v1.BatchUpdateWidgetsOperationMetadata",
    ] {
        let catalog = build(metadata);
        assert_eq!(partial(&catalog), PartialSuccess::Always, "{metadata}");
        let mut handlers = Handlers::none();
        handlers.partial_batches.push(text(rpc));
        let server = authz::store::Store::new(catalog, Policy::new(), Projection::Direct)
            .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
            .unwrap();
        let status = refusal(&server, rpc, parented("", &items)).unwrap();
        assert_eq!(status.code(), Code::Aborted);
        assert_eq!(
            status.message(),
            format!(
                "None of the requests succeeded, refer to the {metadata}.failed_requests \
                 for individual error details"
            )
        );
        assert_eq!(status.failed_requests().len(), 1);
    }
    for metadata in ["", "Silent", "v1.BatchUpdateWidgetsOperationMetadata"] {
        assert_eq!(
            partial(&build(metadata)),
            PartialSuccess::Never,
            "{metadata}"
        );
    }
}

/// A `Widget` whose `owner` takes `setOwner` to write.
fn guarded_widget() -> Vec<u8> {
    message_def(
        "Widget",
        &[
            field_def("name", 1, 9, &[]),
            field_def("owner", 2, 9, &[rec(8, &field_authz(1, "setOwner"))]),
        ],
        &[rec(
            7,
            &resource_options(
                TYPE,
                "companies/{company}/teams/{team}/widgets/{widget}",
                "widgets",
            ),
        )],
    )
}

/// §4.2: an empty BatchCreate item parent is the batch's. The guards of the
/// item's fields are checked there too.
#[test]
fn a_guard_on_a_batch_create_item_uses_the_parent_it_inherits() {
    let catalog = api_over(
        guarded_widget(),
        "BatchCreateWidgets",
        standard(&[]),
        ".google.longrunning.Operation",
        false,
        &[
            message_def(
                "CreateWidgetRequest",
                &[
                    parent_request_field(),
                    field_def("widget", 2, 11, &[str_field(6, ".etag.v1.Widget")]),
                ],
                &[],
            ),
            message_def(
                "BatchCreateWidgetsRequest",
                &[
                    parent_request_field(),
                    repeated_field_def(
                        "requests",
                        2,
                        11,
                        &[str_field(6, ".etag.v1.CreateWidgetRequest")],
                    ),
                ],
                &[],
            ),
        ],
    );
    let server = server_with(catalog, holding(nm(TEAM), &["create", "setOwner"]));
    let rpc = "etag.v1.WidgetService/BatchCreateWidgets";
    let item = |parent: &str| {
        let mut item = message_field(2, &bytes_field(2, b"alice"));
        if !parent.is_empty() {
            item.extend(bytes_field(1, parent.as_bytes()));
        }
        item
    };
    assert_eq!(code(&server, rpc, parented(TEAM, &[item(TEAM)])), None);
    assert_eq!(code(&server, rpc, parented(TEAM, &[item("")])), None);
    assert_eq!(
        code(&server, rpc, parented("companies/A/teams/C", &[item("")])),
        Some(Code::PermissionDenied)
    );
}

/// §4.2: a parent that matches no binding pattern binds no target, and the
/// root is the parent of a top-level resource only when none is supplied.
/// §4.3: such an item is invalid for a caller who may create at the root.
#[test]
fn a_top_level_batch_create_item_cannot_name_a_parent() {
    let shelf = message_def(
        "Widget",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options(TYPE, "widgets/{widget}", "widgets"),
        )],
    );
    let created = |parent: &[Vec<u8>]| {
        let mut fields = parent.to_vec();
        fields.push(field_def(
            "widget",
            2,
            11,
            &[str_field(6, ".etag.v1.Widget")],
        ));
        api_over(
            shelf.clone(),
            "BatchCreateWidgets",
            standard(&[]),
            ".google.longrunning.Operation",
            false,
            &[
                message_def("CreateWidgetRequest", &fields, &[]),
                message_def(
                    "BatchCreateWidgetsRequest",
                    &[repeated_field_def(
                        "requests",
                        2,
                        11,
                        &[str_field(6, ".etag.v1.CreateWidgetRequest")],
                    )],
                    &[],
                ),
            ],
        )
    };
    let rpc = "etag.v1.WidgetService/BatchCreateWidgets";
    let widget = || message_field(2, &[]);
    let under = |parent: &[u8]| concat(&[bytes_field(1, parent), widget()]);
    let holder = || holding(Name::root(), &["create"]);
    let creator = server_with(created(&[parent_request_field()]), holder());
    let stranger = server_with(created(&[parent_request_field()]), Policy::new());
    assert_eq!(code(&creator, rpc, parented("", &[widget()])), None);
    for parent in ["companies/A", "widgets/w1", "-", "/"] {
        let body = || parented("", &[under(parent.as_bytes())]);
        assert_eq!(code(&creator, rpc, body()), Some(Code::InvalidArgument));
        assert_eq!(code(&stranger, rpc, body()), Some(Code::PermissionDenied));
    }
    let undeclared = server_with(created(&[]), holder());
    assert_eq!(code(&undeclared, rpc, parented("", &[widget()])), None);
}

/// §4.4: a batch without items binds nothing, so advice leaves it to the
/// server even where policy refuses what the batch itself requires.
#[test]
fn advice_leaves_an_empty_batch_to_the_server() {
    use authz::client::{Offer, Retention, Verdict};
    use authz::policy::Ceiling;
    // The batch reads `name` once and uses each of `names`.
    let batch = || {
        api_over(
            widget_message(),
            "UseWidgets",
            requirements(&[
                requirement(1, "get", Some("name"), None, &[]),
                requirement(6, "use", Some("names[]"), None, &[]),
            ]),
            ".etag.v1.Widget",
            false,
            &[message_def(
                "UseWidgetsRequest",
                &[
                    name_request_field(),
                    repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]),
                ],
                &[],
            )],
        )
    };
    let mut policy = holding(nm(TEAM), &["get", "use"]);
    // Only her own permit lets Alice name the scope of the forbid.
    policy.assign_subject("alice", permit(nm(CHILD), operations(&["get"])));
    policy.assign_subject("alice", forbid(nm(CHILD), operations(&["get"])));
    let server = indexed(batch(), policy);
    let mut client = client_for(batch(), Retention::Multi);
    let (query, ticket) = client
        .dispatch(vec![nm(TEAM), nm(CHILD)], Profile::ScopedClaims)
        .unwrap();
    let reply = server
        .query_permission_contexts(&caller(), &query, &snapshot_current("v1:auth:1:1", 2_000))
        .unwrap();
    let now = ts(1_000, 0);
    assert!(client.receive(ticket, reply.response(), now).accepted());
    let offered = |name: &str, items: &[&str]| {
        let mut body = bytes_field(1, name.as_bytes());
        for item in items {
            body.extend(bytes_field(2, item.as_bytes()));
        }
        let request = call("etag.v1.WidgetService/UseWidgets", body);
        match client
            .at(now)
            .offer(request.as_call(), &Ceiling::Unrestricted)
        {
            Ok(Offer::Atomic(verdict)) => verdict,
            _ => panic!("one verdict for the whole batch"),
        }
    };
    assert_eq!(offered(SECOND, &[SECOND]), Verdict::Allow);
    assert_eq!(offered(CHILD, &[SECOND]), Verdict::DenyPolicy);
    assert_eq!(offered(SECOND, &[]), Verdict::Defer);
    assert_eq!(offered(CHILD, &[]), Verdict::Defer);
}

/// §4.4: a ceiling is checked before anything is bound, so it settles what a
/// batch would require of each item even when it has none.
#[test]
fn advice_applies_a_ceiling_to_an_empty_batch() {
    use authz::client::{Offer, Retention, Verdict};
    use authz::policy::{Ceiling, Limit, ResourceType};
    let only = |classes: &[AccessClass]| {
        let limit = |class: &AccessClass| Limit {
            resource: ResourceType::Exact(text(TYPE)),
            class: *class,
        };
        Ceiling::Restricted(classes.iter().map(limit).collect())
    };
    let client = client_for(suite_catalog(), Retention::Multi);
    let offered = |allow_missing: bool, ceiling: Ceiling| {
        let body = batch_update_body(&[], None, allow_missing);
        match client
            .at(ts(1_000, 0))
            .offer(call(SUITE_BATCH_UPDATE, body).as_call(), &ceiling)
        {
            Ok(Offer::Atomic(verdict)) => verdict,
            _ => panic!("one verdict for the whole batch"),
        }
    };
    let update = [AccessClass::Update];
    let upsert = [AccessClass::Update, AccessClass::Create];
    assert_eq!(offered(false, only(&update)), Verdict::Defer);
    assert_eq!(offered(true, only(&update)), Verdict::DenyCeiling);
    assert_eq!(offered(true, only(&upsert)), Verdict::Defer);
}

/// §4.3: a guard is item-level only when an item's field triggers it. The
/// widget below is written once, whatever the names beside it are.
#[test]
fn a_top_level_write_in_a_partial_batch_belongs_to_the_whole_request() {
    let rpc = "etag.v1.WidgetService/UpdateWidget";
    let catalog = api_over(
        guarded_widget(),
        "UpdateWidget",
        requirements(&[
            requirement(3, "update", Some("widget.name"), Some(TYPE), &[]),
            requirement(3, "relabel", Some("names[]"), None, &[]),
        ]),
        ".google.longrunning.Operation",
        false,
        &[message_def(
            "UpdateWidgetRequest",
            &[
                field_def("widget", 1, 11, &[str_field(6, ".etag.v1.Widget")]),
                repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]),
                field_def("return_partial_success", 3, 8, &[]),
                field_def(
                    "update_mask",
                    4,
                    11,
                    &[str_field(6, ".google.protobuf.FieldMask")],
                ),
            ],
            &[],
        )],
    );
    let mut handlers = Handlers::none();
    handlers.partial_batches.push(text(rpc));
    let mut policy = holding(Name::root(), &["update", "relabel"]);
    policy.assign_subject(
        "bob",
        permit(Name::root(), operations(&["update", "relabel", "setOwner"])),
    );
    let server = authz::store::Store::new(catalog, policy, Projection::Direct)
        .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
        .unwrap();
    let body = |owner: &[u8]| {
        let mut widget = bytes_field(1, CHILD.as_bytes());
        if !owner.is_empty() {
            widget.extend(bytes_field(2, owner));
        }
        concat(&[
            message_field(1, &widget),
            bytes_field(2, CHILD.as_bytes()),
            bytes_field(2, SECOND.as_bytes()),
            int_field(3, 1),
        ])
    };
    assert_eq!(code(&server, rpc, body(b"")), None);
    let status = refusal(&server, rpc, body(b"mallory")).expect("setOwner is not granted");
    assert_eq!(status.code(), Code::PermissionDenied);
    assert!(status.permission() == text("widgets.setOwner"));
    // What the whole request writes has to exist, whatever becomes of its items.
    let (asked, code) = lacking(&server, rpc, &body(b""), &[CHILD]);
    assert_eq!((&asked[..], code), (&[text(CHILD)][..], Code::NotFound));

    // The same holds of a mask no one can read: it is the request's defect.
    let bob = authz::server::Caller::new(authz::server::CallerIdentity {
        subject: "bob",
        subject_context_id: "bob/session",
    })
    .unwrap();
    let allowed = |body| {
        let pin = server.pin(&bob, "r1").unwrap();
        with_rows(pin.authorize(call(rpc, body).as_call()), &[]).err()
    };
    assert!(allowed(body(b"mallory")).is_none());
    let unreadable = concat(&[body(b""), message_field(4, &field_mask(&["owner..x"]))]);
    let status = allowed(unreadable).expect("the mask is malformed");
    assert_eq!(status.code(), Code::InvalidArgument);
}

/// An item keeps its own defect even when no permission is checked per item.
#[test]
fn an_unreadable_item_mask_fails_only_its_item_of_a_partial_batch() {
    let rpc = "etag.v1.WidgetService/BatchUpdateWidgets";
    let catalog = api(
        "BatchUpdateWidgets",
        requirements(&[requirement(
            3,
            "rewriteInventory",
            None,
            None,
            &[rec(4, &[])],
        )]),
        ".google.longrunning.Operation",
        false,
        &[
            message_def(
                "UpdateWidgetRequest",
                &[
                    field_def("widget", 1, 11, &[str_field(6, ".etag.v1.Widget")]),
                    field_def(
                        "update_mask",
                        2,
                        11,
                        &[str_field(6, ".google.protobuf.FieldMask")],
                    ),
                ],
                &[],
            ),
            message_def(
                "BatchUpdateWidgetsRequest",
                &[
                    repeated_field_def(
                        "requests",
                        1,
                        11,
                        &[str_field(6, ".etag.v1.UpdateWidgetRequest")],
                    ),
                    field_def("return_partial_success", 2, 8, &[]),
                ],
                &[],
            ),
        ],
    );
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![Selector::operation(
                "widgets.example/service",
                "rewriteInventory",
            )],
        ),
    );
    let mut handlers = Handlers::none();
    handlers.partial_batches.push(text(rpc));
    let server = authz::store::Store::new(catalog, policy, Projection::Direct)
        .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
        .unwrap();
    let item = |name: &str, path: &str| {
        message_field(
            1,
            &concat(&[
                message_field(1, &bytes_field(1, name.as_bytes())),
                message_field(2, &field_mask(&[path])),
            ]),
        )
    };
    let body = concat(&[
        item(CHILD, "name"),
        item(SECOND, "name..x"),
        int_field(2, 1),
    ]);
    let Ok(proceed) = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(rpc, body).as_call()))
    else {
        panic!("the first item is sound")
    };
    let outcome = finish_partial(proceed);
    let failures: Vec<(usize, Code)> = outcome
        .failed_requests()
        .iter()
        .map(|(index, status)| (*index, status.code()))
        .collect();
    assert_eq!(failures, vec![(1, Code::InvalidArgument)]);
}

/// AIP-133 names the field for a chosen ID after the resource. An ID that no
/// name can have, or that two items choose, is a defect of its item (§4.3).
#[test]
fn a_chosen_id_that_cannot_be_created_fails_its_batch_or_only_its_item() {
    let part = message_def(
        "WidgetPart",
        &[field_def("name", 1, 9, &[])],
        &[rec(
            7,
            &resource_options(
                "widgets.example/WidgetPart",
                "companies/{company}/teams/{team}/widgetParts/{widget_part}",
                "widgetParts",
            ),
        )],
    );
    let parent = || {
        let reference = child_reference("widgets.example/WidgetPart");
        field_def("parent", 1, 9, &[rec(8, &reference)])
    };
    let messages = [
        message_def(
            "CreateWidgetPartRequest",
            &[
                parent(),
                field_def("widget_part", 2, 11, &[str_field(6, ".etag.v1.WidgetPart")]),
                field_def("widget_part_id", 3, 9, &[]),
            ],
            &[],
        ),
        message_def(
            "BatchCreateWidgetPartsRequest",
            &[
                parent(),
                repeated_field_def(
                    "requests",
                    2,
                    11,
                    &[str_field(6, ".etag.v1.CreateWidgetPartRequest")],
                ),
                field_def("return_partial_success", 3, 8, &[]),
            ],
            &[],
        ),
    ];
    let rpc = "etag.v1.WidgetService/BatchCreateWidgetParts";
    let server = |held: bool| {
        let catalog = api_over(
            part.clone(),
            "BatchCreateWidgetParts",
            standard(&[]),
            ".google.longrunning.Operation",
            false,
            &messages,
        );
        let mut policy = Policy::new();
        if held {
            let create = Selector::operation("widgets.example/WidgetPart", "create");
            policy.assign_subject("alice", permit(nm(TEAM), vec![create]));
        }
        let mut handlers = Handlers::none();
        handlers.partial_batches.push(text(rpc));
        authz::store::Store::new(catalog, policy, Projection::Direct)
            .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
            .unwrap()
    };
    let (holder, other) = (server(true), server(false));
    let body = |ids: &[&str], partial: bool| {
        let items: Vec<_> = ids.iter().map(|id| bytes_field(3, id.as_bytes())).collect();
        concat(&[parented(TEAM, &items), int_field(3, partial.into())])
    };
    let failures = |ids: &[&str]| -> Vec<(usize, Code)> {
        let mut step = holder
            .pin(&caller(), "r1")
            .and_then(|pin| pin.authorize(call(rpc, body(ids, true)).as_call()))
            .expect("some item can be created");
        loop {
            let Step::Pending(pending) = step else {
                panic!("partial results must be acknowledged")
            };
            let Obligation::Destination { parent, id, .. } = pending.obligation() else {
                let outcome = finish_partial(Step::Pending(pending));
                let failed = outcome.failed_requests().iter();
                return failed
                    .map(|(index, status)| (*index, status.code()))
                    .collect();
            };
            let id = if id.is_empty() { "assigned" } else { id };
            let name = nm(&format!("{parent}/widgetParts/{id}"));
            let free = observation(&name, "r1", authz::server::Presence::Absent);
            step = pending
                .resume(authz::server::Evidence::Destination(free))
                .unwrap();
        }
    };
    let invalid = Code::InvalidArgument;
    assert_eq!(failures(&["a", "b", ""]), []);
    assert_eq!(failures(&["", "", "a"]), [], "the server assigns two IDs");
    let long = "w".repeat(65_536);
    for id in ["-", "..", "a/b", "%2F", &long] {
        assert_eq!(failures(&["a", id, "b"]), [(1, invalid)], "{id:.9}");
        for (server, expected) in [(&holder, invalid), (&other, Code::PermissionDenied)] {
            let refused = code(server, rpc, body(&["a", id], false));
            assert_eq!(refused, Some(expected), "{id:.9}");
        }
    }
    assert_eq!(failures(&["a", "b", "a"]), [(0, invalid), (2, invalid)]);
    assert_eq!(code(&holder, rpc, body(&["a", "a"], false)), Some(invalid));
    assert_eq!(code(&holder, rpc, body(&["a", "b"], false)), None);
}

fn finish_partial(step: Step) -> authz::server::Ready {
    let Step::Pending(pending) = step else {
        panic!("partial results must be acknowledged")
    };
    assert!(pending.batch_failures().is_some());
    pending
        .resume(authz::server::Evidence::Batch {
            revision: "r1".into(),
            failures: vec![],
        })
        .unwrap()
        .require_ready()
        .unwrap()
}

/// An AIP `BatchGetWidgets` over `names`, with a top-level parent.
fn batch_get(requirement_list: &[Vec<u8>]) -> Catalog {
    batch_get_declared(requirements(requirement_list))
}

fn batch_get_declared(authz: Vec<u8>) -> Catalog {
    api(
        "BatchGetWidgets",
        authz,
        ".etag.v1.BatchGetWidgetsResponse",
        false,
        &[
            message_def(
                "BatchGetWidgetsRequest",
                &[
                    parent_request_field(),
                    repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]),
                ],
                &[],
            ),
            message_def(
                "BatchGetWidgetsResponse",
                &[repeated_field_def(
                    "widgets",
                    1,
                    11,
                    &[str_field(6, ".etag.v1.Widget")],
                )],
                &[],
            ),
        ],
    )
}

/// A wildcard parent holds the items of every parent it matches (§4.2).
#[test]
fn a_wildcard_batch_parent_bounds_its_items_like_a_concrete_one() {
    let rpc = "etag.v1.WidgetService/BatchGetWidgets";
    let refused = |scope: Name, names: &[&str]| {
        let catalog = batch_get_declared(standard(&["team"]));
        let server = server_with(catalog, holding(scope, &["get"]));
        let mut body = bytes_field(1, b"companies/A/teams/-");
        for name in names {
            body.extend(bytes_field(2, name.as_bytes()));
        }
        code(&server, rpc, body)
    };
    let company = || nm("companies/A");
    let other_team = "companies/A/teams/C/widgets/w1";
    let other_company = "companies/B/teams/B/widgets/w1";
    let (invalid, denied) = (Code::InvalidArgument, Code::PermissionDenied);
    assert_eq!(refused(company(), &[CHILD, other_team]), None);
    let outside = [CHILD, other_company];
    assert_eq!(refused(Name::root(), &outside), Some(invalid));
    assert_eq!(refused(company(), &outside), Some(denied));
    // A name that binds nothing is malformed only to a caller who holds the
    // key below every parent that the wildcard matches (§4.3).
    let unbound = [CHILD, "widgets/w1"];
    assert_eq!(refused(company(), &unbound), Some(invalid));
    assert_eq!(refused(nm(TEAM), &unbound), Some(denied));
}

#[test]
fn outer_permission_is_resolved_before_a_known_atomic_item_refusal() {
    use authz::server::{Evidence, Presence};
    let catalog = batch_get(&[
        requirement(1, "inspect", Some("parent"), None, &[]),
        requirement(1, "get", Some("names[]"), None, &[]),
    ]);
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        permit(Name::root(), operations(&["inspect"]))
            .when("owner")
            .unwrap(),
    );
    let server = indexed(catalog, policy);
    let pin = server.pin(&caller(), "r1").unwrap();
    let request = call(
        "etag.v1.WidgetService/BatchGetWidgets",
        concat(&[
            bytes_field(1, TEAM.as_bytes()),
            bytes_field(2, CHILD.as_bytes()),
        ]),
    );
    for allowed in [false, true] {
        let Step::Pending(outer) = pin.authorize(request.as_call()).unwrap() else {
            panic!("outer check required");
        };
        assert_eq!(row_demand(&outer).target(), &nm(TEAM));
        let mut facts = authz::policy::Facts::unknown();
        facts.predicate_result("owner", allowed);
        let denied = outer
            .resume(Evidence::Row(observation(
                &nm(TEAM),
                "r1",
                Presence::Member(facts),
            )))
            .err()
            .unwrap();
        assert_eq!(
            denied.permission(),
            if allowed {
                "widgets.get"
            } else {
                "widgets.inspect"
            }
        );
        assert_eq!(denied.resource(), TEAM);
    }
}

#[test]
fn a_batch_authorized_at_the_root_still_validates_its_item_names() {
    let rpc = "etag.v1.WidgetService/BatchGetWidgets";
    let inventory = || batch_get(&[requirement(1, "readInventory", None, None, &[rec(4, &[])])]);
    let reader = |operation: &str| {
        let mut policy = Policy::new();
        policy.assign_subject(
            "alice",
            permit(
                Name::root(),
                vec![Selector::operation("widgets.example/service", operation)],
            ),
        );
        policy
    };
    let body = |parent: &str, names: &[&str]| {
        let mut body = Vec::new();
        if !parent.is_empty() {
            body.extend(bytes_field(1, parent.as_bytes()));
        }
        for name in names {
            body.extend(bytes_field(2, name.as_bytes()));
        }
        body
    };
    let server = server_with(inventory(), reader("readInventory"));
    let run = |body| code(&server, rpc, body);
    assert_eq!(run(body("", &[CHILD, SECOND])), None);
    assert_eq!(run(body(TEAM, &[CHILD, SECOND])), None);
    for (parent, names) in [
        (TEAM, &[CHILD, CHILD][..]),
        (TEAM, &[OTHER][..]),
        (TEAM, &[CHILD, "widgets/w1"][..]),
        (TEAM, &[][..]),
    ] {
        assert_eq!(
            run(body(parent, names)),
            Some(Code::InvalidArgument),
            "{parent} {names:?}"
        );
    }
    // Without a parent nothing proves the caller may learn an item is bad.
    assert_eq!(
        run(body("", &[CHILD, "widgets/w1"])),
        Some(Code::PermissionDenied)
    );
    let nobody = server_with(inventory(), Policy::new());
    assert_eq!(
        code(&nobody, rpc, body(TEAM, &[CHILD, CHILD])),
        Some(Code::PermissionDenied)
    );
}

/// §4.3: AIP-231 to AIP-235 make the items of a standard batch distinct and put
/// them under its parent, also where the RPC declares its own permissions. A
/// custom batch has neither rule. In both, an item outside the parent is
/// authorized by itself, and nothing is said of the request before that.
#[test]
fn only_a_standard_batch_requires_distinct_items_under_its_parent() {
    let checked = |rpc: &str| {
        let widgets = repeated_field_def("widgets", 1, 11, &[str_field(6, ".etag.v1.Widget")]);
        let names = repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]);
        let fields = [parent_request_field(), names];
        api(
            rpc,
            requirements(&[requirement(1, "check", Some("names[]"), None, &[])]),
            &format!(".etag.v1.{rpc}Response"),
            false,
            &[
                message_def(&format!("{rpc}Request"), &fields, &[]),
                message_def(&format!("{rpc}Response"), &[widgets], &[]),
            ],
        )
    };
    let body = |names: &[&str]| {
        let mut body = bytes_field(1, TEAM.as_bytes());
        for name in names {
            body.extend(bytes_field(2, name.as_bytes()));
        }
        body
    };
    for (rpc, due) in [
        ("BatchGetWidgets", Some(Code::InvalidArgument)),
        ("CompareWidgets", None),
    ] {
        let path = format!("{API}/{rpc}");
        let run = |scope: &str, names: &[&str]| {
            let server = indexed(checked(rpc), holding(nm(scope), &["check"]));
            code(&server, &path, body(names))
        };
        assert_eq!(run(TEAM, &[CHILD, SECOND]), None);
        assert_eq!(run(TEAM, &[CHILD, CHILD]), due);
        assert_eq!(run(TEAM, &[CHILD, OTHER]), Some(Code::PermissionDenied));
        assert_eq!(run("companies/A", &[CHILD, OTHER]), due);
    }
}

#[test]
fn an_explicit_batch_parent_must_be_the_parent_of_its_items() {
    let catalog = |reference: Vec<u8>| {
        let method = rpc_def(
            "BatchDeleteWidgets",
            ".etag.v1.BatchDeleteWidgetsRequest",
            ".etag.v1.BatchDeleteWidgetsResponse",
            &[rec(
                4,
                &method_options(requirements(&[requirement(
                    4,
                    "delete",
                    Some("names[]"),
                    None,
                    &[],
                )])),
            )],
            &[],
        );
        let service = service_def(
            "WidgetService",
            &[rec(3, &service_options(DOMAIN, true))],
            &[method],
        );
        let request = message_def(
            "BatchDeleteWidgetsRequest",
            &[
                field_def("parent", 1, 9, &[rec(8, &reference)]),
                repeated_field_def("names", 2, 9, &[rec(8, &resource_reference(TYPE))]),
            ],
            &[],
        );
        let mut files = base_files();
        files.push(proto3_file(
            "api.proto",
            "etag.v1",
            &["authz/v1/annotations.proto", "google/api/resource.proto"],
            &[
                rec(4, &widget_message()),
                rec(4, &request),
                rec(
                    4,
                    &message_def(
                        "BatchDeleteWidgetsResponse",
                        &[repeated_field_def(
                            "widgets",
                            1,
                            11,
                            &[str_field(6, ".etag.v1.Widget")],
                        )],
                        &[],
                    ),
                ),
                rec(6, &service),
            ],
        ));
        Catalog::interpret(&file_set(&files), API)
    };
    assert!(catalog(child_reference(TYPE)).is_ok());
    assert!(catalog(resource_reference(TYPE)).is_err());
}

#[test]
fn hoisted_targets_and_conditions_count_for_every_item() {
    let catalog = || {
        api(
            "ArchiveWidgets",
            requirements(&[
                requirement(3, "archive", Some("requests[].name"), None, &[]),
                requirement(
                    6,
                    "notify",
                    Some("requests[].name"),
                    None,
                    &[str_field(6, "requests[].loud")],
                ),
                requirement(3, "fill", Some("requests[].destination"), None, &[]),
            ]),
            ".etag.v1.ArchiveWidgetsResponse",
            false,
            &[
                message_def(
                    "ArchiveWidgetRequest",
                    &[
                        name_request_field(),
                        field_def("loud", 2, 8, &[]),
                        field_def("destination", 3, 9, &[rec(8, &resource_reference(TYPE))]),
                    ],
                    &[],
                ),
                message_def(
                    "ArchiveWidgetsRequest",
                    &[
                        repeated_field_def(
                            "requests",
                            1,
                            11,
                            &[str_field(6, ".etag.v1.ArchiveWidgetRequest")],
                        ),
                        field_def("loud", 2, 8, &[]),
                        field_def("destination", 3, 9, &[rec(8, &resource_reference(TYPE))]),
                    ],
                    &[],
                ),
                message_def("ArchiveWidgetsResponse", &[], &[]),
            ],
        )
    };
    let rpc = "etag.v1.WidgetService/ArchiveWidgets";
    let item = |destination: &str| {
        let mut item = bytes_field(1, CHILD.as_bytes());
        if !destination.is_empty() {
            item.extend(bytes_field(3, destination.as_bytes()));
        }
        message_field(1, &item)
    };
    let run = |policy: Policy, parts: &[Vec<u8>]| {
        code(&server_with(catalog(), policy), rpc, concat(parts))
    };
    let team = || holding(nm(TEAM), &["archive", "fill"]);
    let loud = int_field(2, 1);
    let hoisted = |name: &str| bytes_field(3, name.as_bytes());

    assert_eq!(run(team(), &[item(SECOND)]), None);
    assert_eq!(run(team(), &[item(""), hoisted(SECOND)]), None);
    assert_eq!(
        run(team(), &[item(SECOND), loud.clone()]),
        Some(Code::PermissionDenied),
        "the hoisted condition activates notify"
    );
    assert_eq!(
        run(team(), &[item(SECOND), hoisted(OTHER)]),
        Some(Code::PermissionDenied),
        "the hoisted destination is authorized too"
    );
    let wide = holding(nm("companies/A"), &["archive", "fill", "notify"]);
    assert_eq!(
        run(wide, &[item(SECOND), hoisted(OTHER), loud]),
        Some(Code::InvalidArgument),
        "the destinations differ"
    );
    assert_eq!(
        run(team(), &[]),
        Some(Code::PermissionDenied),
        "no items leave nothing to authorize"
    );
}

#[test]
fn an_explicit_get_acts_on_its_own_name_and_proves_absence_through_list() {
    use authz::server::Presence;
    let observe = requirement(1, "observe", None, None, &[rec(4, &[])]);
    let get = requirement(1, "get", Some("name"), None, &[]);
    let catalog = api(
        "GetWidget",
        requirements(&[observe, get]),
        ".etag.v1.Widget",
        false,
        &[message_def(
            "GetWidgetRequest",
            &[name_request_field()],
            &[],
        )],
    );
    let mut policy = holding(nm(TEAM), &["get"]);
    policy.assign_subject(
        "alice",
        permit(
            Name::root(),
            vec![Selector::operation("widgets.example/service", "observe")],
        ),
    );
    let server = server_with(catalog, policy);
    let rpc = "etag.v1.WidgetService/GetWidget";
    let proceed = server
        .pin(&caller(), "r1")
        .and_then(|pin| pin.authorize(call(rpc, bytes_field(1, CHILD.as_bytes())).as_call()))
        .unwrap();
    let Step::Pending(read) = proceed else {
        panic!("Get reads its row")
    };
    assert!(*row_demand(&read).target() == nm(CHILD));
    let status = read
        .resume(authz::server::Evidence::Row(observation(
            &nm(CHILD),
            "r1",
            Presence::Absent,
        )))
        .err()
        .unwrap();
    assert_eq!(status.code(), Code::NotFound);
}

#[test]
fn one_private_key_does_not_hide_the_other_keys_of_its_rule() {
    // The forbid crosses the boundary of widgets.get only.
    let mut policy = viewer_policy(Name::root());
    policy.assign_subject("alice", permit(Name::root(), operations(&["update"])));
    for level in [4, 6] {
        let all = [
            "companies",
            "{company}",
            "teams",
            "{team}",
            "widgets",
            "{widget}",
        ];
        policy.boundaries.push(Boundary {
            key: text("widgets.get"),
            level: pattern(&all[..level]),
        });
    }
    policy.assign_subject("alice", forbid(nm(CHILD), operations(&["get", "update"])));
    let response = indexed(suite_catalog(), policy)
        .query_permission_contexts(
            &caller(),
            &query_for(&[TEAM], Profile::ScopedClaims),
            &snapshot_current("v1:auth:1:1", 100),
        )
        .unwrap()
        .into_parts()
        .0;
    let claimed = |name: &[u8]| {
        response
            .key_sets
            .iter()
            .any(|set| set.keys.iter().any(|key| key.as_bytes() == name))
    };
    assert!(claimed(b"widgets.update"), "this forbid is disclosable");
    assert!(!claimed(b"widgets.get"), "this one is not");
}

/// Each way to name operation metadata, compiled by Buf rather than built here.
#[test]
fn compiled_batches_infer_their_partial_success() {
    let bytes = include_bytes!("../fixtures/partials.pb");
    let catalog = Catalog::interpret(bytes, "partials.v1.WidgetService").unwrap();
    let modes: Vec<_> = catalog
        .methods()
        .iter()
        .filter_map(|method| method.batch())
        .map(|batch| batch.partial_success())
        .collect();
    assert_eq!(
        modes,
        [
            PartialSuccess::Always,
            PartialSuccess::RequestSelected,
            PartialSuccess::RequestSelected,
            PartialSuccess::Never,
        ]
    );
}
