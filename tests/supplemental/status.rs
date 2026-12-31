//! The text of a denial, its error domain, and what only the operator is told
//! (§§3.3, 4.3).

use crate::support::{desc::*, *};
use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::AccessClass;
use authz::policy::{AlertKind, Ceiling, ErrorPolicy, Limit, Policy, ResourceType, ScopedCeiling};
use authz::server::{Code, Handlers, ResolvedGrants, Server, Status};
use authz::store::Store;

/// The denial of a Get of a name as the caller wrote it.
fn denied(name: &str) -> Status {
    let server = server_with(get_catalog(), Policy::new());
    let pin = server.pin(&caller(), "r1").unwrap();
    let status = pin.authorize(get_call(name).as_call()).err().unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
    let expected = format!(
        "Permission 'widgets.get' denied on resource '{}' (or it might not exist).",
        status.resource()
    );
    assert_eq!(status.message(), expected);
    status
}

#[test]
fn a_denial_repeats_at_most_1024_bytes_of_a_name() {
    let longest = "w".repeat(1024);
    assert_eq!(denied(&longest).resource(), longest);
    let cut = format!("{}...", "w".repeat(1021));
    for longer in [1025, 1026, 70_000] {
        assert_eq!(denied(&"w".repeat(longer)).resource(), cut, "{longer}");
    }
    // A character or an escape is there in full or not at all.
    for unit in ["\n", "\r", "'", "\\", "é", "€", "😀"] {
        let shown = match unit {
            "\n" => "\\n",
            "\r" => "\\r",
            "'" => "\\'",
            "\\" => "\\\\",
            other => other,
        };
        for before in 0..5 {
            let prefix = "w".repeat(before);
            let whole = (1024 - before) / shown.len();
            let fits = denied(&(prefix.clone() + &unit.repeat(whole)));
            assert_eq!(fits.resource(), prefix.clone() + &shown.repeat(whole));
            let cut = denied(&(prefix.clone() + &unit.repeat(whole + 1)));
            let kept = (1021 - before) / shown.len();
            assert_eq!(cut.resource(), prefix + &shown.repeat(kept) + "...");
        }
    }
}

#[test]
fn a_supplied_name_cannot_end_its_quote_or_its_line() {
    let forged = "w' (or it might not exist).\r\nroot\\\u{0}\u{1b}\u{7f}é";
    let shown = r"w\' (or it might not exist).\r\nroot\\???é";
    assert_eq!(denied(forged).resource(), shown);
}

/// A denial that is about no permission does not quote an empty one. Its
/// metadata still has every key.
#[test]
fn a_denial_without_a_permission_names_none() {
    let server = server_with(get_catalog(), Policy::new());
    let pin = server.pin(&caller(), "r1").unwrap();
    let unknown = call("widgets.v1.WidgetService/Unregistered", Vec::new());
    let status = pin.authorize(unknown.as_call()).err().unwrap();
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(
        status.message(),
        "Permission denied (or the resource might not exist)."
    );
    assert_eq!((status.permission(), status.resource()), ("", ""));
}

/// Only a service of handler policies can do without an API service name, and
/// so without a domain for its errors.
#[test]
fn a_server_reports_errors_under_its_domain() {
    let options = rec(4, &method_options(handler_policy("owner")));
    let rpc = rpc_def("Act", ".own.v1.Empty", ".own.v1.Empty", &[options], &[]);
    let service = service_def("Service", &[rec(3, &service_options("", true))], &[rpc]);
    let mut files = base_files();
    files.push(proto3_file(
        "own.proto",
        "own.v1",
        &["authz/v1/annotations.proto"],
        &[rec(4, &message_def("Empty", &[], &[])), rec(6, &service)],
    ));
    let unnamed = || {
        let catalog = catalog(&file_set(&files), "own.v1.Service");
        assert_eq!(catalog.api_service(), None);
        let store = Store::new(catalog, Policy::new(), Projection::Direct).unwrap();
        let mut handlers = Handlers::none();
        handlers.policies.push("owner".into());
        Server::register(store, handlers, ErrorPolicy::FailClosed).unwrap()
    };
    let named = || server_with(get_catalog(), Policy::new());
    for (server, domain) in [
        (unnamed(), ""),
        (unnamed().with_error_domain("own.example"), "own.example"),
        (named(), DOMAIN),
        (
            named().with_error_domain("errors.example"),
            "errors.example",
        ),
    ] {
        assert_eq!(server.domain(), domain);
        let missing = call("own.v1.Service/Unregistered", Vec::new());
        let pin = server.pin(&caller(), "r1").unwrap();
        let status = pin.authorize(missing.as_call()).err().unwrap();
        assert_eq!(status.domain(), domain);
    }
}

/// A permit that comes with a session can reach over a ceiling below it. Every
/// call then fails, whichever resource it is about, and the operator learns
/// which permit and which keys.
#[test]
fn a_session_permit_over_a_ceiling_is_reported_to_the_operator() {
    let mut policy = Policy::new();
    policy.ceilings.push(ScopedCeiling {
        scope: nm(TEAM),
        ceiling: Ceiling::Restricted(vec![Limit {
            resource: ResourceType::Exact(TYPE.into()),
            class: AccessClass::Update,
        }]),
    });
    let store = Store::new(suite_catalog(), policy, Projection::Direct).unwrap();
    let server = Server::register(store, suite_handlers(), ErrorPolicy::FailClosed).unwrap();
    let scope = nm("companies/A");
    let selectors = ["get", "update"].map(operation_selector).to_vec();
    let actor = |scope: Name| {
        let grant = permit(scope, selectors.clone());
        caller().with_grants(ResolvedGrants::Replace(vec![grant]))
    };
    let status = server.pin(&actor(scope.clone()), "r1").err().unwrap();
    assert_eq!(status.code(), Code::ServerFault);
    assert_eq!((status.permission(), status.resource()), ("", ""));
    let [alert] = status.alerts() else {
        panic!("one key crosses the ceiling");
    };
    assert_eq!(alert.kind(), AlertKind::BroaderThanCeiling);
    assert_eq!(alert.key(), "widgets.get");
    assert_eq!(*alert.scope(), scope);

    let query = query_for(&[TEAM], Profile::GrantShaped);
    let error = server
        .query_permission_contexts(&actor(scope), &query, &snapshot_current("t1", 100))
        .err()
        .unwrap();
    assert_eq!(error.alerts.len(), 1);
    assert_eq!(error.alerts[0].kind(), AlertKind::BroaderThanCeiling);

    // At the site itself, or beside it, the ceiling only narrows the permit.
    for scope in [TEAM, "companies/A/teams/C"] {
        let pin = server.pin(&actor(nm(scope)), "r1").unwrap();
        assert!(pin.alerts().is_empty(), "{scope}");
    }
}
