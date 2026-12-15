use authz::Name;
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{Facts, Grant, Selection, Selector};
use authz::request::Call;
use authz::server::{Caller, Effect, Observation, Presence, Server, Status, Step};
use authz::store::{Policy, Role};

fn main() -> Result<(), Status> {
    let catalog = Catalog::interpret(
        include_bytes!("../../fixtures/get.pb"),
        "widgets.v1.WidgetService",
    )
    .expect("invalid service descriptors");

    let mut policy = Policy::empty();
    policy.roles.push(Role::new(
        "viewer",
        vec![Selector::class("widgets.example/Widget", AccessClass::Read)],
    ));
    let team = Name::parse(b"companies/A/teams/B").expect("invalid grant scope");
    policy.assign(
        "alice",
        Grant::permit(team, Selection::Roles(vec!["viewer".into()])),
    );
    let server = Server::new(catalog, policy).expect("invalid policy");

    // In a service these three values come from authentication, a consistent
    // storage snapshot and the RPC transport, respectively.
    let caller = Caller::new("alice", "alice/session-1");
    let revision = "r42";
    let call = Call::protobuf(
        "widgets.v1.WidgetService/GetWidget",
        b"\x0a\x1ecompanies/A/teams/B/widgets/w1".to_vec(),
    );
    let gate = server.authorize(&caller, &call, revision)?;
    let result = match gate.begin() {
        Step::Read(read) => {
            // The host reads only after the demand, using the specified
            // revision. This example's store contains exactly one member.
            let stored = Name::parse(b"companies/A/teams/B/widgets/w1").unwrap();
            assert_eq!(read.revision().as_bytes(), revision.as_bytes());
            let row = if read.target() == &stored {
                Presence::Member(Facts::unknown())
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
    Ok(())
}
