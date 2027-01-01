//! A batch whose item names are looked up only once its operation is
//! authorized, and what the served reads show of one resource (§4.3).

use crate::batch::api;
use crate::support::desc::*;
use crate::support::*;
use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{
    Assignment, Boundary, Ceiling, ErrorPolicy, Facts, Grant, Limit, Membership, Policy, Recipient,
    ResourceType, Selector, VisibleParent,
};
use authz::request::EncodedCall;
use authz::server::{
    Alias, Caller, CallerIdentity, Code, Evidence, Handlers, Obligation, Pending, Pin, Presence,
    ServedRead, Server, Status, Step, Visibility,
};
use authz::store::Store;

const BATCH: &str = "etag.v1.WidgetService/BatchGetWidgets";
const SECOND: &str = "companies/A/teams/B/widgets/w2";
const ALIAS: &str = "companies/A/teams/mine/widgets/w1";

/// A batch that needs `observe` on the service and `get` on each item.
fn observed_batch() -> Catalog {
    let observe = requirement(1, "observe", None, None, &[rec(4, &[])]);
    let get = requirement(1, "get", Some("names[]"), None, &[]);
    let names = repeated_field_def("names", 1, 9, &[rec(8, &resource_reference(TYPE))]);
    let widgets = repeated_field_def("widgets", 1, 11, &[str_field(6, ".etag.v1.Widget")]);
    api(
        "BatchGetWidgets",
        requirements(&[observe, get]),
        ".etag.v1.BatchGetWidgetsResponse",
        false,
        &[
            message_def("BatchGetWidgetsRequest", &[names], &[]),
            message_def("BatchGetWidgetsResponse", &[widgets], &[]),
        ],
    )
}

/// A caller who can get what is in Team B, and may observe or not.
fn server(may_observe: bool) -> Server {
    let mut policy = Policy::new();
    policy.assign_subject("alice", permit(nm(TEAM), vec![operation_selector("get")]));
    if may_observe {
        let observe = permit(
            Name::root(),
            vec![Selector::operation("widgets.example/service", "observe")],
        );
        policy.assign_subject("alice", observe);
    }
    server_with(observed_batch(), policy)
}

fn alias(target: Option<&str>) -> Alias {
    match target {
        Some(target) => resolved("companies/A/teams/mine", target, Visibility::OwnResource),
        None => Alias::Missing {
            supplied: nm("companies/A/teams/mine"),
        },
    }
}

fn resolved(supplied: &str, target: &str, visibility: Visibility) -> Alias {
    Alias::Resolved {
        supplied: nm(supplied),
        target: nm(target),
        visibility,
    }
}

fn body(names: &[&str]) -> Vec<u8> {
    let names = names.iter().map(|name| bytes_field(1, name.as_bytes()));
    concat(&names.collect::<Vec<_>>())
}

/// The batch once its operation is decided.
fn begin(server: &Server, names: &[&str]) -> Result<Pending, Status> {
    let pin = server.pin(&caller(), "r1")?;
    first_phase(&pin, &call(BATCH, body(names)), &[])
}

/// A call that waits for the names of its items.
fn first_phase(pin: &Pin<'_>, call: &EncodedCall, aliases: &[Alias]) -> Result<Pending, Status> {
    match pin.authorize_in_phases(call.as_call(), aliases)? {
        Step::Pending(pending) if matches!(pending.obligation(), Obligation::BatchAliases) => {
            Ok(pending)
        }
        _ => panic!("the items are not decided"),
    }
}

fn code(step: Result<Step, Status>) -> Option<Code> {
    step.err().map(|status| status.code())
}

const FAULT: Option<Code> = Some(Code::ServerFault);

#[test]
fn a_refused_operation_never_asks_for_the_names_of_its_items() {
    let status = begin(&server(false), &[ALIAS]).err().expect("a refusal");
    assert_eq!(status.code(), Code::PermissionDenied);
    assert_eq!(status.permission(), "service.observe");

    let pending = begin(&server(true), &[ALIAS]).map_err(|_| ()).unwrap();
    assert!(matches!(pending.obligation(), Obligation::BatchAliases));
}

#[test]
fn names_that_are_looked_up_late_decide_as_early_ones_do() {
    let server = server(true);
    let pin = server.pin(&caller(), "r1").unwrap();
    let outside = "companies/A/teams/C";
    for (names, target, is_ready) in [
        (&[ALIAS, SECOND][..], Some(TEAM), true),
        // Both name one widget.
        (&[ALIAS, CHILD][..], Some(TEAM), false),
        (&[ALIAS][..], Some(outside), false),
        (&[CHILD, ALIAS][..], None, false),
        (&[CHILD][..], None, true),
        (&["companies/A/teams/C/widgets/w1"][..], Some(TEAM), false),
    ] {
        let request = call(BATCH, body(names));
        let aliases = [alias(target)];
        let one = pin.authorize_with_aliases(request.as_call(), &aliases);
        let pending = begin(&server, names).map_err(|_| ()).unwrap();
        let two = pin.resolve_batch(pending, "r1", &aliases);
        match (with_rows(one, &[]), with_rows(two, &[])) {
            (Ok(Step::Ready(_)), Ok(Step::Ready(_))) => assert!(is_ready),
            (Err(one), Err(two)) => {
                assert!(
                    !is_ready && one.wire_eq(&two),
                    "{names:?}: {one:?} is {two:?}"
                );
            }
            _ => panic!("{names:?} are decided twice, in two ways"),
        }
    }
}

#[test]
fn a_lookup_that_does_not_fit_the_call_is_a_fault_of_the_host() {
    let server = server(true);
    let pin = server.pin(&caller(), "r1").unwrap();
    let waiting = || begin(&server, &[ALIAS]).map_err(|_| ()).unwrap();
    let mine = || alias(Some(TEAM));

    assert_eq!(code(pin.resolve_batch(waiting(), "r1", &[mine()])), None);
    assert_eq!(code(pin.resolve_batch(waiting(), "r2", &[mine()])), FAULT);
    assert_eq!(code(pin.resolve_batch(waiting(), "", &[mine()])), FAULT);
    let twice = [mine(), alias(None)];
    assert_eq!(code(pin.resolve_batch(waiting(), "r1", &twice)), FAULT);

    // Only this lookup answers it, and it answers nothing else.
    let rows = Evidence::Items {
        revision: "r1".into(),
        rows: Vec::new(),
    };
    assert_eq!(code(waiting().resume(rows)), FAULT);
    let owner = permit(Name::root(), vec![read_selector()]);
    let suite = reader(owner.when("owner").unwrap());
    let suite = suite.pin(&caller(), "r1").unwrap();
    let Ok(Step::Pending(read)) = suite.authorize(suite_get_call(CHILD).as_call()) else {
        panic!("the owner is not known")
    };
    assert_eq!(code(suite.resolve_batch(read, "r1", &[])), FAULT);
}

/// A deployment and the caller it decides for. Each case below changes one part.
struct Deployment {
    /// The number of a request field that decides nothing.
    view: u64,
    /// Held by alice and bob alike.
    grants: Vec<Grant>,
    boundaries: Vec<(&'static str, &'static str)>,
    predicates: &'static [&'static str],
    errors: ErrorPolicy,
    caller: Caller,
    revision: &'static str,
}

fn identified(subject: &str, context: &str) -> Caller {
    Caller::new(CallerIdentity {
        subject,
        subject_context_id: context,
    })
    .unwrap()
}

fn get(scope: &str) -> Grant {
    permit(nm(scope), vec![operation_selector("get")])
}

fn owned(grant: Grant) -> Grant {
    grant.when("owner").unwrap()
}

fn watch(more: &[&str]) -> Grant {
    let mut selectors = vec![Selector::operation("widgets.example/service", "observe")];
    selectors.extend(more.iter().map(|operation| operation_selector(operation)));
    permit(Name::root(), selectors)
}

/// The batch needs `observe` on the service, and `inspect` and `get` on each
/// item. Alice may do the first two anywhere, and get what she owns in Team B.
fn deployment() -> Deployment {
    Deployment {
        view: 2,
        grants: vec![watch(&["inspect"]), owned(get(TEAM))],
        boundaries: vec![("widgets.get", "companies/{company}/teams/{team}")],
        predicates: &["owner", "author"],
        errors: ErrorPolicy::FailClosed,
        caller: identified("alice", "s1"),
        revision: "r1",
    }
}

impl Deployment {
    fn server(&self) -> Server {
        let mut policy = Policy::new();
        for subject in ["alice", "bob"] {
            policy.memberships.push(Membership {
                group: "staff".into(),
                subject: subject.into(),
            });
            for scope in [TEAM, "companies/A"] {
                policy.visible_parents.push(VisibleParent {
                    subject: subject.into(),
                    scope: nm(scope),
                });
            }
        }
        for grant in &self.grants {
            policy.bindings.push(Assignment {
                recipient: Recipient::Group("staff".into()),
                grant: grant.clone(),
            });
        }
        for (key, level) in &self.boundaries {
            policy.boundaries.push(Boundary {
                key: text(key),
                level: pattern(&[level]),
            });
        }
        let mut handlers = Handlers::none();
        for predicate in self.predicates {
            handlers.predicates.push(text(predicate));
        }
        let projection = Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: None,
        };
        let catalog = listed(
            "BatchGetWidgets",
            &[
                requirement(1, "observe", None, None, &[rec(4, &[])]),
                requirement(1, "inspect", Some("names[]"), None, &[]),
            ],
            field_def("view", self.view, 5, &[]),
            ".etag.v1.Widgets",
        );
        Store::new(catalog, policy, projection)
            .and_then(|store| Server::register(store, handlers, self.errors))
            .unwrap()
    }
}

/// What the second deployment says of a call that the first one began.
fn go_on(first: &Deployment, second: &Deployment) -> Option<Code> {
    let (began, goes_on) = (first.server(), second.server());
    let call = call(BATCH, body(&[ALIAS]));
    let pin = began.pin(&first.caller, first.revision).unwrap();
    let pending = first_phase(&pin, &call, &[]).map_err(|_| ()).unwrap();
    let pin = goes_on.pin(&second.caller, second.revision).unwrap();
    code(pin.resolve_batch(pending, first.revision, &[alias(Some(TEAM))]))
}

#[test]
fn a_batch_goes_on_only_as_it_began() {
    // A server that is built anew from the same parts is no other one.
    assert_eq!(go_on(&deployment(), &deployment()), None);

    let read = |resource: &str| Limit {
        resource: ResourceType::Exact(resource.into()),
        class: AccessClass::Read,
    };
    // This ceiling takes nothing from the grants.
    let reads = Ceiling::Restricted(vec![read(TYPE), read("widgets.example/service")]);
    type Change = Box<dyn Fn(&mut Deployment)>;
    let last = |grant: Grant| -> Change { Box::new(move |other| other.grants[1] = grant.clone()) };
    let cases: Vec<(&str, Change)> = vec![
        ("revision", Box::new(|other| other.revision = "r2")),
        (
            "session",
            Box::new(|other| other.caller = identified("alice", "s2")),
        ),
        (
            "principal",
            Box::new(|other| other.caller = identified("bob", "s1")),
        ),
        (
            "credential",
            Box::new(move |other| {
                other.caller = identified("alice", "s1").with_ceiling(reads.clone());
            }),
        ),
        (
            "error policy",
            Box::new(|other| other.errors = ErrorPolicy::SkipErrors),
        ),
        (
            "handlers",
            Box::new(|other| other.predicates = &["author", "owner"]),
        ),
        ("descriptors", Box::new(|other| other.view = 3)),
        ("no boundary", Box::new(|other| other.boundaries.clear())),
        (
            "boundary level",
            Box::new(|other| other.boundaries[0].1 = "companies/{company}"),
        ),
        (
            "boundary key",
            Box::new(|other| other.boundaries[0].0 = "widgets.inspect"),
        ),
        (
            "number of grants",
            Box::new(|other| other.grants.push(owned(get(TEAM)))),
        ),
        ("scope", last(owned(get("companies/A")))),
        (
            "keys",
            Box::new(|other| other.grants[0] = watch(&["inspect", "get"])),
        ),
        (
            "effect",
            last(owned(forbid(nm(TEAM), vec![operation_selector("get")]))),
        ),
        ("predicate", last(get(TEAM).when("author").unwrap())),
        ("no predicate", last(get(TEAM))),
        ("possible error", last(owned(get(TEAM)).fallible())),
    ];
    for (part, change) in cases {
        let mut other = deployment();
        change(&mut other);
        assert_eq!(go_on(&deployment(), &other), FAULT, "{part}");
    }

    let holds = |grant: Grant| {
        let mut holds = deployment();
        holds.grants[1] = grant;
        holds
    };
    assert_eq!(go_on(&holds(get(TEAM)), &holds(get(TEAM).private())), FAULT);
}

/// A method that decides `operation` by one field and its items by `names`.
fn listed(rpc: &str, operation: &[Vec<u8>], field: Vec<u8>, output: &str) -> Catalog {
    let names = repeated_field_def("names", 1, 9, &[rec(8, &resource_reference(TYPE))]);
    let widgets = repeated_field_def("widgets", 1, 11, &[str_field(6, ".etag.v1.Widget")]);
    let mut all = operation.to_vec();
    all.push(requirement(1, "get", Some("names[]"), None, &[]));
    api(
        rpc,
        requirements(&all),
        output,
        false,
        &[
            message_def(&format!("{rpc}Request"), &[names, field], &[]),
            message_def("Widgets", &[widgets], &[]),
        ],
    )
}

#[test]
fn an_alias_of_a_name_that_the_operation_was_decided_by_comes_too_late() {
    let reference = |name: &str| field_def(name, 2, 9, &[rec(8, &resource_reference(TYPE))]);
    let parent = field_def("parent", 2, 9, &[rec(8, &child_reference(TYPE))]);
    let on_source = |class: u64, operation: &str| {
        let on_source = requirement(class, operation, Some("source"), None, &[]);
        listed(
            "CopyWidgets",
            &[on_source],
            reference("source"),
            ".etag.v1.Widgets",
        )
    };
    let observe = requirement(1, "observe", None, None, &[rec(4, &[])]);

    let own = |supplied: &str, target: &str| resolved(supplied, target, Visibility::OwnResource);
    let hidden = |supplied: &str, target: &str| resolved(supplied, target, Visibility::Hidden);
    let missing = |supplied: &str| Alias::Missing {
        supplied: nm(supplied),
    };
    let company = || own("companies/mine", "companies/A");
    const SOURCE: &str = "companies/mine/teams/B/widgets/w9";
    const KNOWN: &str = "companies/A/teams/B/widgets/w9";

    // The operation reads a widget, creates one beside it, or decides nothing
    // about the name that the batch or the method is about.
    let reads = || on_source(1, "inspect");
    let creates = || on_source(2, "create");
    let batch = || listed("BatchGetWidgets", &[], parent.clone(), ".etag.v1.Widgets");
    let singular = || {
        let name = reference("name");
        listed(
            "GetWidget",
            std::slice::from_ref(&observe),
            name,
            ".etag.v1.Widget",
        )
    };
    for (catalog, name, early, late) in [
        // Only the way to the name differs.
        (reads(), KNOWN, vec![], own(TEAM, TEAM)),
        (
            reads(),
            SOURCE,
            vec![company()],
            own(TEAM, "companies/A/teams/C"),
        ),
        (reads(), SOURCE, vec![company()], hidden(TEAM, TEAM)),
        (reads(), SOURCE, vec![company()], missing(TEAM)),
        // The new widget has a parent that is there.
        (creates(), SOURCE, vec![company()], missing(KNOWN)),
        (batch(), TEAM, vec![], own(TEAM, TEAM)),
        (
            singular(),
            SOURCE,
            vec![company()],
            own(TEAM, "companies/A/teams/C"),
        ),
        (singular(), SOURCE, vec![company()], hidden(TEAM, TEAM)),
    ] {
        let mut selectors = vec![Selector::operation("widgets.example/service", "observe")];
        selectors.extend(["get", "inspect", "create"].map(operation_selector));
        selectors.retain(|one| {
            catalog
                .validate_selectors(std::slice::from_ref(one))
                .is_ok()
        });
        let mut policy = Policy::new();
        policy.assign_subject("alice", permit(Name::root(), selectors));
        let rpc = text(catalog.methods()[0].rpc());
        let server = server_with(catalog, policy);
        let pin = server.pin(&caller(), "r1").unwrap();
        let request = call(
            &rpc,
            concat(&[
                body(&["companies/A/teams/D/widgets/w1"]),
                bytes_field(2, name.as_bytes()),
            ]),
        );
        let waiting = || first_phase(&pin, &request, &early).map_err(|_| ()).unwrap();
        // What is said of an item's name alone comes in time.
        let item = own("companies/A/teams/D", "companies/A/teams/E");
        assert_eq!(code(pin.resolve_batch(waiting(), "r1", &[item])), None);
        assert_eq!(code(pin.resolve_batch(waiting(), "r1", &[late])), FAULT);
    }
}

#[test]
fn a_batch_goes_on_whatever_its_parent_named() {
    let parent = field_def("parent", 2, 9, &[rec(8, &child_reference(TYPE))]);
    let catalog = listed("BatchGetWidgets", &[], parent, ".etag.v1.Widgets");
    let server = server_with(catalog, {
        let mut policy = Policy::new();
        policy.assign_subject(
            "alice",
            permit(Name::root(), vec![operation_selector("get")]),
        );
        policy
    });
    let pin = server.pin(&caller(), "r1").unwrap();
    for (parent, early) in [
        (TEAM, vec![]),
        ("companies/A/teams/-", vec![]),
        ("companies//teams/B", vec![]),
        ("companies/A/teams/mine", vec![alias(None)]),
        ("companies/A/teams/mine", vec![alias(Some(TEAM))]),
    ] {
        let request = call(
            BATCH,
            concat(&[body(&[CHILD]), bytes_field(2, parent.as_bytes())]),
        );
        let one = pin.authorize_with_aliases(request.as_call(), &early);
        let pending = first_phase(&pin, &request, &early).map_err(|_| ()).unwrap();
        let two = pin.resolve_batch(pending, "r1", &[]);
        match (one, two) {
            (Ok(Step::Ready(_)), Ok(Step::Ready(_))) => {}
            (Err(one), Err(two)) => assert!(one.wire_eq(&two), "{parent}: {one:?} is {two:?}"),
            _ => panic!("{parent} is decided twice, in two ways"),
        }
    }
}

#[test]
fn a_batch_goes_on_after_a_parent_that_stands_for_many() {
    let parent = field_def("parent", 2, 9, &[rec(8, &child_reference(TYPE))]);
    let list = requirement(1, "list", Some("parent"), None, &[str_field(8, "team")]);
    let catalog = listed("CompareWidgets", &[list], parent, ".etag.v1.Widgets");
    let server = server_with(catalog, {
        let mut policy = Policy::new();
        let both = vec![operation_selector("list"), operation_selector("get")];
        policy.assign_subject("alice", permit(nm("companies/A"), both));
        policy
    });
    let pin = server.pin(&caller(), "r1").unwrap();
    let request = |company: &str| {
        let parent = format!("{company}/teams/-");
        call(
            "etag.v1.WidgetService/CompareWidgets",
            concat(&[body(&[CHILD]), bytes_field(2, parent.as_bytes())]),
        )
    };
    assert!(first_phase(&pin, &request("companies/B"), &[]).is_err());
    let pending = first_phase(&pin, &request("companies/A"), &[])
        .map_err(|_| ())
        .unwrap();
    assert!(matches!(
        pin.resolve_batch(pending, "r1", &[]),
        Ok(Step::Ready(_))
    ));
}

#[test]
fn a_call_with_two_lists_waits_for_the_names_in_both() {
    let list = |name: &str, number: u64| {
        repeated_field_def(name, number, 9, &[rec(8, &resource_reference(TYPE))])
    };
    let on = |operation: &str, path: &str| requirement(3, operation, Some(path), None, &[]);
    let catalog = api(
        "MergeWidgets",
        requirements(&[on("merge", "sources[]"), on("absorb", "targets[]")]),
        ".etag.v1.Widget",
        false,
        &[message_def(
            "MergeWidgetsRequest",
            &[list("sources", 1), list("targets", 2)],
            &[],
        )],
    );
    let both = || vec![operation_selector("merge"), operation_selector("absorb")];
    let mut policy = Policy::new();
    policy.assign_subject("alice", permit(nm("companies/A"), both()));
    policy.assign_subject("alice", forbid(nm("companies/A/teams/C"), both()));
    policy.visible_parents.push(VisibleParent {
        subject: "alice".into(),
        scope: nm("companies/A/teams/C"),
    });
    let server = indexed_server_with(catalog, policy, ErrorPolicy::FailClosed);
    let pin = server.pin(&caller(), "r1").unwrap();
    let request = call(
        "etag.v1.WidgetService/MergeWidgets",
        concat(&[
            bytes_field(1, CHILD.as_bytes()),
            bytes_field(2, ALIAS.as_bytes()),
        ]),
    );
    for (target, expected) in [
        (TEAM, None),
        ("companies/A/teams/C", Some(Code::PermissionDenied)),
    ] {
        let aliases = [alias(Some(target))];
        let one = pin.authorize_with_aliases(request.as_call(), &aliases);
        assert_eq!(code(one), expected);
        let pending = first_phase(&pin, &request, &[]).map_err(|_| ()).unwrap();
        assert_eq!(code(pin.resolve_batch(pending, "r1", &aliases)), expected);
    }
}

#[test]
fn a_call_without_items_has_one_phase() {
    let server = server_with(suite_catalog(), viewer_policy(Name::root()));
    let pin = server.pin(&caller(), "r1").unwrap();
    let Ok(Step::Pending(read)) = pin.authorize_in_phases(suite_get_call(CHILD).as_call(), &[])
    else {
        panic!("Get reads its row")
    };
    assert!(*row_demand(&read).target() == nm(CHILD));

    // An empty batch is as invalid as it is in one step.
    let empty = call(SUITE_BATCH_GET, Vec::new());
    let one = pin.authorize(empty.as_call()).err().unwrap();
    let two = pin.authorize_in_phases(empty.as_call(), &[]).err().unwrap();
    assert!(one.wire_eq(&two));
}

/// The widgets of the suite, whose Get and List are served.
fn reader(grant: Grant) -> Server {
    let mut policy = Policy::new();
    policy.assign_subject("alice", grant);
    indexed_server_with(suite_catalog(), policy, ErrorPolicy::FailClosed)
}

#[test]
fn a_resource_is_readable_if_a_served_get_or_list_shows_it() {
    for operation in ["get", "list"] {
        let server = reader(permit(nm(TEAM), vec![operation_selector(operation)]));
        let pin = server.pin(&caller(), "r1").unwrap();
        for (name, shown) in [
            (CHILD, true),
            ("companies/A/teams/C/widgets/w1", false),
            // Neither names a widget.
            (TEAM, false),
            ("companies/A/teams/B/gears/g1", false),
        ] {
            let read = pin.check_served_read(&nm(name));
            let expected = if shown {
                matches!(read, ServedRead::Readable)
            } else {
                matches!(read, ServedRead::Hidden)
            };
            assert!(expected, "{operation} of {name}");
        }
    }
    // An update proves nothing about reading.
    let server = reader(permit(nm(TEAM), vec![operation_selector("update")]));
    let pin = server.pin(&caller(), "r1").unwrap();
    let read = pin.check_served_read(&nm(CHILD));
    assert!(matches!(read, ServedRead::Hidden));
}

#[test]
fn a_served_read_that_depends_on_the_row_asks_for_it() {
    let grant = permit(nm(TEAM), vec![operation_selector("get")]);
    let server = reader(grant.when("owner").unwrap());
    let pin = server.pin(&caller(), "r1").unwrap();
    let ask = || match pin.check_served_read(&nm(CHILD)) {
        ServedRead::NeedsFacts(read) => read,
        _ => panic!("the owner is not known"),
    };
    assert_eq!(ask().demand().target(), &nm(CHILD));
    assert_eq!(ask().demand().predicates(), ["owner"]);
    assert_eq!(ask().revision(), "r1");
    let owned = |owned: bool| {
        let mut facts = Facts::unknown();
        facts.predicate_result("owner", owned);
        Presence::Member(facts)
    };
    let end = |name: &str, revision: &str, row| {
        let read = ask().finish(observation(&nm(name), revision, row));
        read.map(|read| matches!(read, ServedRead::Readable))
            .map_err(|status| status.code())
    };
    assert_eq!(end(CHILD, "r1", owned(true)), Ok(true));
    assert_eq!(end(CHILD, "r1", owned(false)), Ok(false));
    assert_eq!(
        end(CHILD, "r1", Presence::Member(Facts::unknown())),
        Ok(false)
    );
    assert_eq!(end(CHILD, "r1", Presence::Absent), Ok(false));
    assert_eq!(end(CHILD, "r1", Presence::NonMember), Ok(false));
    let fault = Err(Code::ServerFault);
    assert_eq!(end(CHILD, "r2", owned(true)), fault);
    assert_eq!(end(OTHER, "r1", owned(true)), fault);
}

#[test]
fn absence_is_reported_to_whoever_can_list_the_collection() {
    let missing = "companies/A/teams/B/widgets/none";
    for (operation, told) in [("list", true), ("get", false)] {
        let server = reader(permit(nm(TEAM), vec![operation_selector(operation)]));
        let pin = server.pin(&caller(), "r1").unwrap();
        assert_eq!(pin.may_report_missing(&nm(missing)), told, "{operation}");
        assert!(!pin.may_report_missing(&nm("companies/A/teams/C/widgets/none")));
    }
}
