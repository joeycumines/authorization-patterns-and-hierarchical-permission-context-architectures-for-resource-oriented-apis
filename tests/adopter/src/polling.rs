//! `GetOperation` has no resource of this API in its request, so the service
//! decides it in its own code (§4.1): whoever may read a widget may follow the
//! work on it.

use authz::Name;
use authz::context::Projection;
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{ErrorPolicy, Grant, Policy, Selection, Selector};
use authz::request::Call;
use authz::server::{
    Code, Evidence, Handlers, Obligation, Pin, Point, PolicyOutcome, Ready, Server, Status, Step,
};
use authz::store::Store;

const GET_OPERATION: &str = "google.longrunning.Operations/GetOperation";
const POLICY: &str = "operation_creator_recheck";

/// Which widget each operation works on, as the service's database has it.
fn subject_of(operation: &str) -> Option<Name> {
    let widget = match operation {
        "operations/1" => "companies/A/teams/B/widgets/w1",
        "operations/2" => "companies/Z/teams/B/widgets/w1",
        _ => return None,
    };
    Some(widget.parse().unwrap())
}

/// The refusal names the operation as the caller wrote it, and never the
/// widget. An operation that is not there gets the same refusal.
fn recheck(pin: &Pin<'_>, call: Call<'_>) -> Result<PolicyOutcome, Status> {
    let operation = pin.named_call(call)?.texts("name")?.pop();
    let supplied = operation.as_ref().map(|name| name.as_str());
    let widget = supplied.and_then(subject_of);
    if let Some(widget) = &widget {
        let point = pin.check("widgets.get", Some(widget));
        super::tell_operator(point.alerts());
        if matches!(point, Point::Allowed { .. }) {
            return Ok(PolicyOutcome::Allowed);
        }
    }
    Ok(PolicyOutcome::Denied {
        permission: None,
        resource: operation,
    })
}

fn poll(pin: &Pin<'_>, call: Call<'_>) -> Result<Ready, Status> {
    let Step::Pending(pending) = pin.authorize(call)? else {
        unreachable!("the descriptors leave this method to a policy")
    };
    assert!(matches!(pending.obligation(), Obligation::HandlerPolicy(name) if name == POLICY));
    let decision = Evidence::Policy {
        name: POLICY.into(),
        revision: pending.revision().into(),
        outcome: recheck(pin, call)?,
    };
    pending.resume(decision)?.require_ready()
}

pub fn run() {
    let descriptors = include_bytes!("../../fixtures/archetypes_ops.pb");
    let catalog = Catalog::interpret(descriptors, "widgets.v1.WidgetService").unwrap();
    let mut policy = Policy::new();
    policy.assign_subject(
        "alice",
        Grant::permit(
            "companies/A".parse().unwrap(),
            Selection::Selectors(vec![Selector::class(
                "widgets.example/Widget",
                AccessClass::Read,
            )]),
        ),
    );
    let mut handlers = Handlers::none();
    handlers.policies.push(POLICY.into());
    let server = Store::new(catalog, policy, Projection::Direct)
        .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
        .unwrap();
    let pin = server.pin(&super::caller(), "r42").unwrap();
    let get = |body: &'static [u8]| poll(&pin, Call::protobuf(GET_OPERATION, body));

    assert!(get(b"\x0a\x0coperations/1").is_ok());
    for hidden in [&b"\x0a\x0coperations/2"[..], b"\x0a\x0coperations/3"] {
        let refused = get(hidden).err().unwrap();
        assert_eq!(refused.code(), Code::PermissionDenied);
        assert_eq!(refused.resource().as_bytes(), &hidden[2..]);
    }
}
