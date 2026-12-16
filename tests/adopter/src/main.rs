use authz::Name;
use authz::Text;
use authz::client::{Client, Offer, Retention, Verdict};
use authz::context::{Profile, Projection as ContextProjection, Snapshot};
use authz::descriptor::{AccessClass, Catalog};
use authz::freshness::{Source, Timestamp};
use authz::policy::{Ceiling, ErrorPolicy, Grant, Selection, Selector};
use authz::request::Call;
use authz::server::{Caller, Code, Effect, Handlers, Observation, Presence, Server, Status, Step};
use authz::store::{Policy, Role};

const SUITE_SERVICE: &str = "suite.v1.WidgetService";
const SUITE_BYTES: &[u8] = include_bytes!("../../fixtures/suite.pb");

fn at(seconds: i64) -> Timestamp {
    Timestamp::new(seconds, 0).expect("valid timestamp")
}

fn caller() -> Caller {
    Caller::new("alice", "alice/session-1")
}

fn snapshot(token: &str) -> Snapshot {
    Snapshot {
        source: Source::Current {
            token: Text::from(token),
        },
        proof_expiry: at(2_000),
        session_expiry: at(2_000),
    }
}

fn bytes_field(number: u8, bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![(number << 3) | 2];
    let mut length = bytes.len();
    while length >= 0x80 {
        out.push((length as u8) | 0x80);
        length >>= 7;
    }
    out.push(length as u8);
    out.extend_from_slice(bytes);
    out
}

fn update_call(name: &[u8]) -> Call {
    let widget = bytes_field(1, name);
    Call::protobuf(
        &format!("{SUITE_SERVICE}/UpdateWidget"),
        bytes_field(1, &widget),
    )
}

fn suite_policy(writer_binding: bool) -> Policy {
    let mut policy = Policy::empty();
    policy.roles.push(Role::new(
        "viewer",
        vec![Selector::class("widgets.example/Widget", AccessClass::Read)],
    ));
    let company = Name::parse(b"companies/A").expect("company name");
    policy.assign(
        "alice",
        Grant::permit(
            company.clone(),
            Selection::Roles(vec![Text::from("viewer")]),
        ),
    );
    policy.roles.push(Role::new(
        "widget-writer",
        vec![
            Selector::operation("widgets.example/Widget", "update"),
            Selector::operation("widgets.example/Widget", "create"),
        ],
    ));
    if writer_binding {
        let team = Name::parse(b"companies/A/teams/B").expect("team name");
        policy.assign(
            "alice",
            Grant::permit(team, Selection::Roles(vec![Text::from("widget-writer")])),
        );
    }
    let confidential = Name::parse(b"companies/A/teams/C").expect("team name");
    policy.assign(
        "alice",
        Grant::forbid(
            confidential.clone(),
            Selection::Selectors(vec![Selector::class(
                "widgets.example/Widget",
                AccessClass::Read,
            )]),
        ),
    );
    policy.visible_parents.push(authz::store::VisibleParent {
        subject: Text::from("alice"),
        scope: company.clone(),
    });
    policy.visible_parents.push(authz::store::VisibleParent {
        subject: Text::from("alice"),
        scope: Name::parse(b"companies/A/teams/B").expect("team name"),
    });
    policy.visible_parents.push(authz::store::VisibleParent {
        subject: Text::from("alice"),
        scope: confidential,
    });
    policy
}

fn suite_server(writer_binding: bool) -> Server {
    Server::register(
        Catalog::interpret(SUITE_BYTES, SUITE_SERVICE).expect("suite descriptors"),
        suite_policy(writer_binding),
        ContextProjection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        },
        Handlers::none(),
        ErrorPolicy::FailClosed,
    )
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
    let (query, ticket) = client.dispatch(anchors, maximum).ok().expect("dispatch");
    let response = server
        .query_permission_contexts(&caller(), &query, &snapshot(token), &[])
        .ok()
        .expect("projection");
    let receipt = client.receive(ticket, &response, now);
    assert!(receipt.accepted && receipt.completed, "snapshot accepted");
}

fn offer_is(client: &Client, call: &Call, verdict: Verdict, now: Timestamp) -> bool {
    matches!(
        client.offer(call, &Ceiling::Unrestricted, now).ok(),
        Some(Offer::Atomic(found)) if found == verdict
    )
}

fn main() -> Result<(), Status> {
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
    let diff = catalog.capability_diff(&previous, std::slice::from_ref(&viewer));
    assert_eq!(diff.roles[0].gained.len(), 1);
    assert_eq!(diff.roles[0].gained[0].as_bytes(), b"widgets.list");

    // Simplest deployment: one current source, additive grants, root snapshot.
    let mut policy = Policy::empty();
    policy.roles.push(viewer);
    let team = Name::parse(b"companies/A/teams/B").expect("invalid grant scope");
    policy.assign(
        "alice",
        Grant::permit(team.clone(), Selection::Roles(vec!["viewer".into()])),
    );
    let server = Server::new(catalog, policy).expect("invalid policy");

    // In a service these three values come from authentication, a consistent
    // storage snapshot and the RPC transport, respectively.
    let revision = "r42";
    let call = Call::protobuf(
        "widgets.v1.WidgetService/GetWidget",
        b"\x0a\x1ecompanies/A/teams/B/widgets/w1".to_vec(),
    );
    let gate = server.authorize(&caller(), &call, revision)?;
    let result = match gate.begin() {
        Step::Read(read) => {
            // The host reads only after the demand, using the specified
            // revision. This example's store contains exactly one member.
            let stored = Name::parse(b"companies/A/teams/B/widgets/w1").unwrap();
            assert_eq!(read.revision().as_bytes(), revision.as_bytes());
            let row = if read.target() == &stored {
                Presence::Member(authz::policy::Facts::unknown())
            } else {
                Presence::Absent
            };
            let name = read.target().clone();
            read.finish(Observation {
                name,
                revision: revision.into(),
                row,
            })?
        }
        Step::Complete(outcome) => outcome,
    };
    let [Effect::Read(name)] = result.effects() else {
        panic!("expected one authorized read");
    };
    assert_eq!(name.to_bytes(), b"companies/A/teams/B/widgets/w1");

    // §4.6 walkthrough: indexed Grant-Shaped projection because Team C carries
    // a forbid. Alice is a reader of company A and a writer of Team B.
    let now = at(1_000);
    let mut client = Client::new(
        Catalog::interpret(SUITE_BYTES, SUITE_SERVICE).expect("suite descriptors"),
        Text::from("session-1"),
        Retention::Multi,
    );
    let server = suite_server(true);
    fetch(
        &mut client,
        &server,
        vec![Name::root()],
        Profile::GrantShaped,
        now,
        "v1:auth:1:1",
    );
    let root_methods = client.usable_methods(None, &Ceiling::Unrestricted, now);
    let update_root = root_methods
        .iter()
        .find(|entry| entry.rpc.as_bytes() == b"suite.v1.WidgetService/UpdateWidget")
        .expect("root listing discovers UpdateWidget");
    assert!(
        update_root
            .regions
            .iter()
            .any(|region| region.scope == team && region.holes.is_empty())
    );

    fetch(
        &mut client,
        &server,
        vec![team.clone()],
        Profile::ScopedClaims,
        now,
        "v1:auth:1:2",
    );
    let team_methods = client.usable_methods(Some(&team), &Ceiling::Unrestricted, now);
    for rpc in [
        "suite.v1.WidgetService/GetWidget",
        "suite.v1.WidgetService/ListWidgets",
        "suite.v1.WidgetService/UpdateWidget",
    ] {
        assert!(
            team_methods
                .iter()
                .any(|entry| entry.rpc == Text::from(rpc)),
            "Team B listing includes {rpc}"
        );
    }
    let widget = b"companies/A/teams/B/widgets/w1";
    let update = update_call(widget);
    assert!(offer_is(&client, &update, Verdict::Allow, now));

    // Team C carries a read forbid, so its reads are denied rather than
    // offered even though Alice reads the rest of company A.
    let confidential = Name::parse(b"companies/A/teams/C").expect("team name");
    fetch(
        &mut client,
        &server,
        vec![confidential],
        Profile::ScopedClaims,
        now,
        "v1:auth:1:3",
    );
    let confidential_get = Call::protobuf(
        "suite.v1.WidgetService/GetWidget",
        bytes_field(1, b"companies/A/teams/C/widgets/w1"),
    );
    assert!(offer_is(
        &client,
        &confidential_get,
        Verdict::DenyPolicy,
        now
    ));

    // Revocation takes effect at the server immediately; advice is evicted on
    // the authoritative denial and refreshed on the next request.
    let revoked = suite_server(false);
    assert_eq!(
        revoked
            .authorize(&caller(), &update, "r43")
            .err()
            .map(|s| s.code),
        Some(Code::PermissionDenied)
    );
    assert!(offer_is(&client, &update, Verdict::Allow, now));
    client.note_authoritative_denial(Some(&team));
    assert!(offer_is(&client, &update, Verdict::Unloaded, now));
    fetch(
        &mut client,
        &revoked,
        vec![team.clone()],
        Profile::ScopedClaims,
        now,
        "v1:auth:1:4",
    );
    assert!(
        !client
            .usable_methods(Some(&team), &Ceiling::Unrestricted, now)
            .iter()
            .any(|entry| entry.rpc.as_bytes() == b"suite.v1.WidgetService/UpdateWidget")
    );
    assert!(offer_is(&client, &update, Verdict::DenyPolicy, now));
    Ok(())
}
