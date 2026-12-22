//! Map verified application facts once. This mapping belongs to the service,
//! not the authorization engine. No policy write is needed at sign-in.

use authz::Name;
use authz::client::{Offer, Verdict};
use authz::context::{Profile, Query};
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{
    Action, Ceiling, Grant, Limit, Policy, ResourceType, Role, Selection, Selector,
};
use authz::request::Call;
use authz::server::{Caller, CallerIdentity, Point, ResolvedGrants, Server};

const WIDGET: &str = "shop.example/Widget";
const PREVIEW: &str = "shop.v1.Shop/Preview";
const RELABEL: &str = "shop.v1.Shop/Relabel";

struct Verified<'a> {
    identity: CallerIdentity<'a>,
    company: Name,
    staff_sites: Option<Vec<Name>>,
    admin: bool,
    read: bool,
    write: bool,
}

fn map(input: Verified<'_>) -> Caller {
    let reader = |site| Grant::permit(site, Selection::Roles(vec!["reader".into()]));
    let mut grants = vec![];
    // Staff with both roles still get *only* the listed sites, never writes.
    if let Some(sites) = input.staff_sites {
        grants.extend(sites.into_iter().map(reader));
    } else if input.admin {
        grants.push(reader(input.company.clone()));
        grants.push(Grant::permit(
            input.company,
            Selection::Selectors(vec![Selector::operation(WIDGET, "relabel")]),
        ));
    }
    grants.push(Grant::permit(
        Name::root(),
        Selection::Selectors(vec![Selector::operation(
            "shop.example/service",
            "browseCatalog",
        )]),
    ));
    let mut consent = vec![];
    if input.read {
        consent.push(Limit {
            resource: ResourceType::Any,
            class: AccessClass::Read,
        });
    }
    if input.write {
        consent.push(Limit {
            resource: ResourceType::Any,
            class: AccessClass::Update,
        });
    }
    Caller::new(input.identity)
        .unwrap()
        .with_grants(ResolvedGrants::Replace(grants))
        .with_ceiling(Ceiling::Restricted(consent))
}

pub fn run() {
    let descriptors = include_bytes!("../../fixtures/delegation.pb");
    let catalog = || Catalog::interpret(descriptors, "shop.v1.Shop").unwrap();
    let reader = Role::new(
        "reader",
        vec![Selector {
            resource: ResourceType::Any,
            action: Action::Class(AccessClass::Read),
        }],
    );
    // Selection includes a root-only key. A company binding of that same
    // role reaches only the widget key.
    assert_eq!(catalog().expand_role(&reader).unwrap().len(), 2);
    let mut policy = Policy::new();
    policy.roles.push(reader);
    policy.assign_subject(
        "test",
        Grant::permit(
            "companies/A".parse().unwrap(),
            Selection::Roles(vec!["reader".into()]),
        ),
    );
    let server = Server::new(catalog(), policy).unwrap();
    let test = Caller::new(CallerIdentity {
        subject: "test",
        subject_context_id: "test/session",
    })
    .unwrap();
    assert!(matches!(
        server
            .pin(&test, "v1")
            .unwrap()
            .check("service.browseCatalog", Some(&Name::root())),
        Point::Denied(_)
    ));
    let local = catalog();
    for (staff, read, write, preview, relabel) in [
        (false, true, false, true, false),
        (false, false, true, false, true),
        (false, true, true, true, true),
        (true, true, true, false, false),
        (true, false, true, false, false),
    ] {
        let context_id = format!("delegation/{staff}/{read}/{write}");
        let actor = map(Verified {
            identity: CallerIdentity {
                subject: "alice",
                subject_context_id: &context_id,
            },
            company: "companies/A".parse().unwrap(),
            staff_sites: staff.then(|| vec!["companies/B".parse().unwrap()]),
            admin: true,
            read,
            write,
        });
        let pin = server.pin(&actor, "v1").unwrap();
        let query = Query {
            service: "shop.example".into(),
            anchors: vec![Name::root()],
            maximum: Profile::GrantShaped,
            floor: None,
        };
        let projection = pin
            .query_permission_contexts(&query, &super::snapshot("v1"))
            .unwrap();
        assert!(projection.alerts().is_empty());
        for (rpc, body, allowed) in [
            ("shop.v1.Shop/BrowseCatalog", r#"{}"#, read),
            (PREVIEW, r#"{"name":"companies/A/widgets/one"}"#, preview),
            (
                PREVIEW,
                r#"{"name":"companies/B/widgets/one"}"#,
                staff && read,
            ),
            (RELABEL, r#"{"name":"companies/A/widgets/one"}"#, relabel),
        ] {
            let call = Call::proto_json(rpc, body.as_bytes());
            let offered = local.offer_from_root(
                projection.response(),
                call,
                &Ceiling::Unrestricted,
                super::at(1000),
            );
            assert_eq!(
                matches!(offered, Ok(Offer::Atomic(Verdict::Allow))),
                allowed
            );
            // Proceeding can still require membership; never commit here.
            assert_eq!(pin.authorize(call).is_ok(), allowed, "{rpc} {body}");
        }
    }
}
