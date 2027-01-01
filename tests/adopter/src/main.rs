use authz::Name;
mod delegation;
mod polling;
mod sessions;
use authz::client::{Client, Offer, RefreshAction, Retention, Verdict};
use authz::context::{Profile, Projection as ContextProjection, Snapshot};
use authz::descriptor::{AccessClass, Catalog};
use authz::freshness::{Source, Timestamp};
use authz::policy::{Alert, Ceiling, ErrorPolicy, Facts, Grant, Selection, Selector};
use authz::policy::{Policy, Role};
use authz::request::{Call, EncodedCall, Encoding, Gateway, HttpMethod};
use authz::server::{
    Caller, Code, Effect, Evidence, Handlers, Obligation, Observation, Presence, Ready, Server,
    Status, Step,
};

const SUITE_SERVICE: &str = "suite.v1.WidgetService";
const SUITE_BYTES: &[u8] = include_bytes!("../../fixtures/suite.pb");

fn at(seconds: i64) -> Timestamp {
    Timestamp::new(seconds, 0).expect("valid timestamp")
}

fn caller() -> Caller {
    Caller::new(authz::server::CallerIdentity {
        subject: "alice",
        subject_context_id: "alice/session-1",
    })
    .unwrap()
}

fn snapshot(token: &str) -> Snapshot {
    Snapshot {
        source: Source::current(token).unwrap(),
        proof_expiry: at(2_000),
        session_expiry: at(2_000),
    }
}

/// `PATCH /v1/{name}` as the service's HTTP front end receives it (AIP-134).
/// The gateway turns it into the call that client and server both read.
fn patch(catalog: &Catalog, target: &str) -> EncodedCall {
    let route = Gateway::new(
        catalog,
        "suite.v1.WidgetService/UpdateWidget",
        HttpMethod::Patch,
        "/v1/{widget.name=companies/*/teams/*/widgets/*}",
        Some("widget"),
    )
    .expect("valid route");
    route
        .normalize(HttpMethod::Patch, target, b"{}", &[])
        .expect("well-formed request")
        .call
}

/// Alerts are for whoever runs the service. They never go to the caller.
fn tell_operator(alerts: &[Alert]) {
    for alert in alerts {
        eprintln!("authz: {alert}");
    }
}

/// What every handler does with a step, inside the transaction that will run
/// the call: answer what it asks for until the call is released or refused.
fn settle(mut step: Step, stored: &[Name]) -> Result<Ready, Status> {
    loop {
        tell_operator(step.alerts());
        let pending = match step {
            Step::Ready(ready) => return Ok(ready),
            Step::Pending(pending) => pending,
        };
        let row = match pending.obligation() {
            Obligation::Read(demand) => Observation {
                name: demand.target().clone(),
                revision: pending.revision().into(),
                row: if stored.contains(demand.target()) {
                    Presence::Member(Facts::unknown())
                } else {
                    Presence::Absent
                },
            },
            // This handler can answer nothing else, so the call is refused.
            _ => return Err(pending.deny()),
        };
        step = pending
            .resume(Evidence::Row(row))
            .inspect_err(|refused| tell_operator(refused.alerts()))?;
    }
}

fn json(rpc: &str, body: &str) -> EncodedCall {
    EncodedCall {
        rpc: rpc.into(),
        encoding: Encoding::ProtoJson,
        body: body.into(),
    }
}

fn suite_policy(writer_binding: bool) -> Policy {
    let mut policy = Policy::new();
    policy.roles.push(Role::new(
        "viewer",
        vec![Selector::class("widgets.example/Widget", AccessClass::Read)],
    ));
    let company = Name::parse("companies/A").expect("company name");
    policy.assign_subject(
        "alice",
        Grant::permit(
            company.clone(),
            Selection::Roles(vec![String::from("viewer")]),
        ),
    );
    policy.roles.push(Role::new(
        "widget-writer",
        vec![
            Selector::operation("widgets.example/Widget", "update"),
            Selector::operation("widgets.example/Widget", "create"),
        ],
    ));
    // Bob may edit widgets in Team B but not create them.
    policy.assign_subject(
        "bob",
        Grant::permit(
            Name::parse("companies/A/teams/B").expect("team name"),
            Selection::Selectors(vec![Selector::operation(
                "widgets.example/Widget",
                "update",
            )]),
        ),
    );
    if writer_binding {
        let team = Name::parse("companies/A/teams/B").expect("team name");
        policy.assign_subject(
            "alice",
            Grant::permit(team, Selection::Roles(vec![String::from("widget-writer")])),
        );
    }
    let confidential = Name::parse("companies/A/teams/C").expect("team name");
    policy.assign_subject(
        "alice",
        Grant::forbid(
            confidential.clone(),
            Selection::Selectors(vec![Selector::class(
                "widgets.example/Widget",
                AccessClass::Read,
            )]),
        ),
    );
    policy.visible_parents.push(authz::policy::VisibleParent {
        subject: String::from("alice"),
        scope: company.clone(),
    });
    policy.visible_parents.push(authz::policy::VisibleParent {
        subject: String::from("alice"),
        scope: Name::parse("companies/A/teams/B").expect("team name"),
    });
    policy.visible_parents.push(authz::policy::VisibleParent {
        subject: String::from("alice"),
        scope: confidential,
    });
    policy
}

fn suite_server(writer_binding: bool) -> Server {
    let mut handlers = Handlers::none();
    handlers
        .item_filters
        .push("suite.v1.WidgetService/SearchWidgets".into());
    authz::store::Store::new(
        Catalog::interpret(SUITE_BYTES, SUITE_SERVICE).expect("suite descriptors"),
        suite_policy(writer_binding),
        ContextProjection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
    )
    .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
    .expect("indexed server registration")
}

fn fetch(
    client: &mut Client,
    server: &Server,
    anchors: Vec<Name>,
    maximum: Profile,
    now: Timestamp,
    token: &str,
) {
    let (query, ticket) = client.dispatch(anchors, maximum).expect("dispatch");
    let (response, alerts) = server
        .query_permission_contexts(&caller(), &query, &snapshot(token))
        .expect("projection")
        .into_parts();
    tell_operator(&alerts);
    let receipt = client.receive(ticket, &response, now);
    assert!(receipt.accepted(), "snapshot accepted");
    assert_eq!(receipt.refresh(), RefreshAction::None);
}

fn offer_is(client: &Client, call: Call<'_>, verdict: Verdict, now: Timestamp) -> bool {
    matches!(
        client.at(now).offer(call, &Ceiling::Unrestricted).ok(),
        Some(Offer::Atomic(found)) if found == verdict
    )
}

fn main() -> Result<(), Status> {
    delegation::run();
    polling::run();
    sessions::run(&suite_server(true), SUITE_BYTES, SUITE_SERVICE);
    // Capability diff: adding ListWidgets must show up for existing roles
    // before deploying the new descriptors.
    let previous = Catalog::interpret(
        include_bytes!("../../fixtures/get.pb"),
        "widgets.v1.WidgetService",
    )
    .expect("invalid service descriptors");
    let catalog = Catalog::interpret(
        include_bytes!("../../fixtures/widgets.pb"),
        "widgets.v1.WidgetService",
    )
    .expect("invalid service descriptors");
    let viewer = Role::new(
        "viewer",
        vec![Selector::class("widgets.example/Widget", AccessClass::Read)],
    );
    let diff = catalog.capability_diff(Some(&previous), std::slice::from_ref(&viewer));
    assert_eq!(diff.roles[0].gained.len(), 1);
    assert_eq!(diff.roles[0].gained[0].as_bytes(), b"widgets.list");

    // Simplest deployment: one current source, additive grants, root snapshot.
    let mut policy = Policy::new();
    policy.roles.push(viewer);
    let team = Name::parse("companies/A/teams/B").expect("invalid grant scope");
    policy.assign_subject(
        "alice",
        Grant::permit(team.clone(), Selection::Roles(vec!["viewer".into()])),
    );
    let server = Server::new(catalog, policy).expect("invalid policy");
    let rpc = "widgets.v1.WidgetService/ListWidgets";
    let list = Call::protobuf(rpc, b"\x0a\x13companies/A/teams/B");
    let ready = server.authorize(&caller(), list)?.require_ready()?;
    assert_eq!(ready.list_parent(), Some(&team));
    let outside = Call::protobuf(rpc, b"\x0a\x13companies/Z/teams/B");
    assert_eq!(
        server.authorize(&caller(), outside).err().unwrap().code(),
        Code::PermissionDenied
    );
    // A browser tab still has the descriptors from before ListWidgets, under
    // the tag they were served with. The reply tells it to load the new ones,
    // and then it offers the method.
    let poll = |client: &mut Client, token: &str| {
        let (query, ticket) = client.dispatch_root().unwrap();
        let (response, alerts) = server
            .query_permission_contexts(&caller(), &query, &snapshot(token))
            .unwrap()
            .into_parts();
        tell_operator(&alerts);
        let receipt = client.receive(ticket, &response, at(1000));
        assert!(receipt.accepted());
        receipt.refresh()
    };
    let mut tab = Client::new(previous, "browser/1", Retention::Single)
        .and_then(|client| client.with_etag("yesterday"))
        .unwrap();
    assert_eq!(poll(&mut tab, "one"), RefreshAction::RefreshDescriptors);
    assert!(!offer_is(&tab, list, Verdict::Allow, at(1000)));
    let current = Catalog::interpret(
        include_bytes!("../../fixtures/widgets.pb"),
        "widgets.v1.WidgetService",
    )
    .unwrap();
    tab.refresh_catalog(current, server.descriptor_etag())
        .unwrap();
    assert_eq!(poll(&mut tab, "two"), RefreshAction::None);
    assert!(offer_is(&tab, list, Verdict::Allow, at(1000)));

    // In a service these three values come from authentication, a consistent
    // storage snapshot and the RPC transport, respectively.
    let revision = "r42";
    let call = EncodedCall {
        rpc: ("widgets.v1.WidgetService/GetWidget").into(),
        encoding: Encoding::Protobuf,
        body: b"\x0a\x1ecompanies/A/teams/B/widgets/w1".to_vec(),
    };
    // The handler reads only what a step asks for, at the pinned revision.
    let stored = [Name::parse("companies/A/teams/B/widgets/w1").unwrap()];
    let step = server
        .pin(&caller(), revision)?
        .authorize(call.as_call())
        .inspect_err(|refused| tell_operator(refused.alerts()))?;
    let result = settle(step, &stored)?;
    let [Effect::Read(name)] = result.effects() else {
        panic!("expected one authorized read");
    };
    assert_eq!(name.as_str().as_bytes(), b"companies/A/teams/B/widgets/w1");

    // §4.6 walkthrough: indexed Grant-Shaped projection because Team C carries
    // a forbid. Alice is a reader of company A and a writer of Team B.
    let now = at(1_000);
    let mut client = Client::new(
        Catalog::interpret(SUITE_BYTES, SUITE_SERVICE).expect("suite descriptors"),
        "session-1",
        Retention::Multi,
    )
    .unwrap();
    let mut server = suite_server(true);
    fetch(
        &mut client,
        &server,
        vec![Name::root()],
        Profile::GrantShaped,
        now,
        "v1:auth:1:1",
    );
    let root_methods = client.at(now).discover(&Ceiling::Unrestricted);
    let update_root = root_methods
        .iter()
        .find(|entry| entry.rpc().as_bytes() == b"suite.v1.WidgetService/UpdateWidget")
        .expect("root listing discovers UpdateWidget");
    assert!(
        update_root.requirements()[0]
            .regions()
            .iter()
            .any(|region| region.scope() == &team && region.holes().is_empty())
    );

    fetch(
        &mut client,
        &server,
        vec![team.clone()],
        Profile::ScopedClaims,
        now,
        "v1:auth:1:2",
    );
    let team_methods = client
        .at(now)
        .usable_methods_at(&team, &Ceiling::Unrestricted);
    for rpc in [
        "suite.v1.WidgetService/GetWidget",
        "suite.v1.WidgetService/ListWidgets",
        "suite.v1.WidgetService/UpdateWidget",
    ] {
        assert!(
            team_methods.iter().any(|entry| entry == rpc),
            "Team B listing includes {rpc}"
        );
    }
    let update = patch(client.catalog(), "/v1/companies/A/teams/B/widgets/w1");
    assert!(offer_is(&client, update.as_call(), Verdict::Allow, now));
    let step = server.pin(&caller(), "r42")?.authorize(update.as_call())?;
    let ready = settle(step, &stored)?;
    assert!(matches!(ready.effects(), [Effect::Write(name)] if name == &stored[0]));

    // A batch asks for one row at a time. Match effects with requests by
    // index: a batch that may succeed in part leaves out what it refused.
    let batch = json(
        "suite.v1.WidgetService/BatchGetWidgets",
        r#"{"requests":[
            {"name":"companies/A/teams/B/widgets/w1"},
            {"name":"companies/A/teams/D/widgets/w7"}]}"#,
    );
    let rows = [
        stored[0].clone(),
        Name::parse("companies/A/teams/D/widgets/w7").unwrap(),
    ];
    let step = server.pin(&caller(), "r42")?.authorize(batch.as_call())?;
    let ready = settle(step, &rows)?;
    for (request, row) in rows.iter().enumerate() {
        assert!(matches!(ready.effect_of(request), Some(Effect::Read(name)) if name == row));
    }

    // An upsert needs create as well as update (AIP-134). Alice holds both.
    // Bob holds only update, so he is refused before any row is read.
    let upsert = patch(
        client.catalog(),
        "/v1/companies/A/teams/B/widgets/w2?allowMissing=true",
    );
    assert!(offer_is(&client, upsert.as_call(), Verdict::Allow, now));
    assert!(matches!(
        server.pin(&caller(), "r42")?.authorize(upsert.as_call())?,
        Step::Pending(_)
    ));
    let bob = Caller::new(authz::server::CallerIdentity {
        subject: "bob",
        subject_context_id: "bob/session-1",
    })
    .unwrap();
    let refused = server
        .pin(&bob, "r42")?
        .authorize(upsert.as_call())
        .err()
        .expect("create is missing");
    assert_eq!(refused.code(), Code::PermissionDenied);
    assert_eq!(refused.permission(), "widgets.create");
    assert!(matches!(
        server.pin(&bob, "r42")?.authorize(update.as_call())?,
        Step::Pending(_)
    ));

    // One query at company A answers for every team. Team C makes a List
    // across all teams impossible, and Search filters instead.
    fetch(
        &mut client,
        &server,
        vec![Name::parse("companies/A").expect("company name")],
        Profile::ScopedClaims,
        now,
        "v1:auth:1:3",
    );
    let everywhere = r#"{"parent":"companies/A/teams/-"}"#;
    let list_all = json("suite.v1.WidgetService/ListWidgets", everywhere);
    assert!(offer_is(
        &client,
        list_all.as_call(),
        Verdict::DenyPolicy,
        now
    ));
    assert_eq!(
        server
            .authorize(&caller(), list_all.as_call())
            .err()
            .map(|status| status.code()),
        Some(Code::PermissionDenied)
    );

    // Team C carries a read forbid, so its reads are denied rather than
    // offered even though Alice reads the rest of company A.
    let confidential = Name::parse("companies/A/teams/C").expect("team name");
    fetch(
        &mut client,
        &server,
        vec![confidential],
        Profile::ScopedClaims,
        now,
        "v1:auth:1:4",
    );
    let confidential_get = json(
        "suite.v1.WidgetService/GetWidget",
        r#"{"name":"companies/A/teams/C/widgets/w1"}"#,
    );
    assert!(offer_is(
        &client,
        confidential_get.as_call(),
        Verdict::DenyPolicy,
        now
    ));

    // Revocation takes effect at the server immediately. The client still
    // shows the action until the denial tells it to evict and refresh.
    server.replace_policy(suite_policy(false)).unwrap();
    let revoked = server;
    assert!(offer_is(&client, update.as_call(), Verdict::Allow, now));
    let denied = revoked
        .pin(&caller(), "r43")
        .and_then(|pin| pin.authorize(update.as_call()))
        .err()
        .expect("the writer grant is gone");
    assert_eq!(denied.code(), Code::PermissionDenied);
    client.invalidate();
    assert!(offer_is(&client, update.as_call(), Verdict::Unloaded, now));
    let edited = Name::parse(denied.resource()).expect("the denial names the widget");
    assert!(team.covers(&edited));
    fetch(
        &mut client,
        &revoked,
        vec![team.clone()],
        Profile::ScopedClaims,
        now,
        "v1:auth:1:5",
    );
    assert!(
        !client
            .at(now)
            .usable_methods_at(&team, &Ceiling::Unrestricted)
            .iter()
            .any(|entry| entry.as_bytes() == b"suite.v1.WidgetService/UpdateWidget")
    );
    assert!(offer_is(
        &client,
        update.as_call(),
        Verdict::DenyPolicy,
        now
    ));
    Ok(())
}
