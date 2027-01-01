//! What a missing resource means for a call, and that a batch answers for its
//! operation and its items as the singular methods would (§4.3).

use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::Catalog;
use authz::policy::{ErrorPolicy, Facts, Grant, Policy, Selector};
use authz::server::{Alias, Effect, Evidence, Obligation, Presence, Server, Status, Step};
use authz::store::Store;

use crate::disclosure::{found, unknown};
use crate::support::desc::*;
use crate::support::*;

const SECOND: &str = "companies/A/teams/B/widgets/w2";
const OTHER_TEAM: &str = "companies/A/teams/C";
const LONG_RUNNING: &str = ".google.longrunning.Operation";

/// A service of teams and widgets with these methods, each with its output
/// and declaration, and their request messages. To watch is to stream.
fn server(methods: &[(&str, &str, Vec<u8>)], messages: &[Vec<u8>], policy: Policy) -> Server {
    let mut all = vec![list_of("teams"), list_of("widgets")];
    let mut handlers = suite_handlers();
    for (rpc, output, declared) in methods {
        let input = format!(".etag.v1.{rpc}Request");
        let options = rec(4, &method_options(declared.clone()));
        let streams = num(6, rpc.starts_with("Watch").into());
        all.push(rpc_def(rpc, &input, output, &[options], &[streams]));
        if *output == LONG_RUNNING {
            let path = format!("etag.v1.WidgetService/{rpc}");
            handlers.partial_batches.push(path);
        }
    }
    handlers
        .deployment
        .push("google.longrunning.Operations/GetOperation".into());
    let bytes = team_service_with(&operation_options(), messages, &all);
    let catalog = Catalog::interpret(&bytes, "etag.v1.WidgetService").unwrap();
    let projection = Projection::Indexed {
        maximum: Profile::ScopedClaims,
        descendant_budget: None,
    };
    Store::new(catalog, policy, projection)
        .and_then(|store| Server::register(store, handlers, ErrorPolicy::FailClosed))
        .unwrap()
}

/// What a caller holds everywhere: each operation on a type, and whether only
/// on what it owns.
fn held(grants: &[(&str, &str, bool)]) -> Policy {
    let mut policy = Policy::new();
    for (ty, operation, if_owner) in grants {
        let grant: Grant = permit(Name::root(), vec![Selector::operation(ty, operation)]);
        let grant = if *if_owner {
            grant.when("owner").unwrap()
        } else {
            grant
        };
        policy.assign_subject("alice", grant);
    }
    policy
}

/// The rows that a call asks for, and its end, if these resources are missing.
/// The caller owns the others.
fn end(
    server: &Server,
    rpc: &str,
    body: &[u8],
    aliases: &[Alias],
    missing: &[&str],
) -> (Vec<String>, String) {
    let pin = server.pin(&caller(), "r1").unwrap();
    let rpc = format!("etag.v1.WidgetService/{rpc}");
    let mut step = pin.authorize_with_aliases(call(&rpc, body.to_vec()).as_call(), aliases);
    let mut asked = Vec::new();
    let code = |status: &Status| format!("{:?}", status.code());
    loop {
        let pending = match step {
            Err(status) => return (asked, code(&status)),
            Ok(Step::Ready(ready)) => {
                let effects = ready.effects().iter().map(|effect| match effect {
                    Effect::NoChange => "nothing",
                    Effect::Write(_) => "write",
                    Effect::Delete(_) => "delete",
                    _ => "other",
                });
                return (asked, effects.collect::<Vec<_>>().join(" "));
            }
            Ok(Step::Pending(pending)) => pending,
        };
        let evidence = match pending.obligation() {
            Obligation::Read(demand) => {
                let name = demand.target().clone();
                let row = if missing.contains(&name.as_str()) {
                    Presence::Absent
                } else {
                    let mut facts = Facts::unknown();
                    facts.predicate_result("owner", true);
                    Presence::Member(facts)
                };
                asked.push(name.as_str().to_owned());
                Evidence::Row(observation(&name, "r1", row))
            }
            Obligation::PartialBatch => {
                let items = pending.batch_failures().unwrap();
                let items = items.iter().map(|item| match item {
                    Some(status) => code(status),
                    None => "passes".into(),
                });
                return (asked, items.collect::<Vec<_>>().join(" "));
            }
            _ => panic!("nothing else is asked"),
        };
        step = pending.resume(evidence);
    }
}

fn answer(server: &Server, rpc: &str, body: &[u8], missing: &[&str]) -> String {
    end(server, rpc, body, &[], missing).1
}

fn named(number: u64, name: &str, ty: &str) -> Vec<u8> {
    field_def(name, number, 9, &[rec(8, &resource_reference(ty))])
}

fn listed(number: u64, name: &str, ty: &str) -> Vec<u8> {
    repeated_field_def(name, number, 9, &[rec(8, &resource_reference(ty))])
}

fn flag(number: u64, name: &str) -> Vec<u8> {
    field_def(name, number, 8, &[])
}

/// The requirement to create what the method updates, if it may be missing.
fn creation(field: &str, condition: &str) -> Vec<u8> {
    let when = [str_field(6, condition), num(9, 1)];
    requirement(2, "create", Some(field), None, &when)
}

/// A method that may create the resource it updates passes without it, or is
/// denied if its grants depend on that row. So does one that also has items.
#[test]
fn an_upsert_does_not_need_what_it_may_create() {
    let needs = [
        requirement(3, "update", Some("name"), None, &[]),
        creation("name", "allow_missing"),
    ];
    let relabel = requirement(3, "relabel", Some("names[]"), None, &[]);
    let fields = [
        named(1, "name", TYPE),
        listed(2, "names", TYPE),
        flag(3, "return_partial_success"),
        flag(4, "allow_missing"),
    ];
    let messages =
        ["SyncWidgetRequest", "SyncWidgetsRequest"].map(|name| message_def(name, &fields, &[]));
    let both = [&needs[..], &[relabel]].concat();
    let methods = [
        ("SyncWidget", ".etag.v1.Widget", requirements(&needs)),
        ("SyncWidgets", LONG_RUNNING, requirements(&both)),
    ];
    for (if_owner, creates, single, whole) in [
        (false, 1, "write", "passes"),
        (true, 1, "PermissionDenied", "PermissionDenied"),
        (false, 0, "NotFound", "NotFound"),
        (true, 0, "NotFound", "NotFound"),
    ] {
        let grants = [
            (TYPE, "update", if_owner),
            (TYPE, "create", false),
            (TYPE, "relabel", false),
            (TYPE, "list", false),
        ];
        let server = server(&methods, &messages, held(&grants));
        let name = concat(&[bytes_field(1, CHILD.as_bytes()), int_field(4, creates)]);
        assert_eq!(answer(&server, "SyncWidget", &name, &[CHILD]), single);
        let items = bytes_field(2, SECOND.as_bytes());
        let batch = concat(&[name, items, int_field(3, 1)]);
        assert_eq!(answer(&server, "SyncWidgets", &batch, &[CHILD]), whole);
    }
}

/// The same holds for a stream, and for each item of a custom batch, whose
/// operation as a whole needs nothing.
#[test]
fn an_item_that_may_create_its_resource_is_denied_without_it() {
    let needs = |field: &str, condition: &str| {
        let update = requirement(3, "update", Some(field), None, &[]);
        requirements(&[update, creation(field, condition)])
    };
    let one = [named(1, "name", TYPE), flag(2, "allow_missing")];
    let many = repeated_field_def(
        "requests",
        1,
        11,
        &[str_field(6, ".etag.v1.SyncWidgetRequest")],
    );
    let messages = [
        message_def("SyncWidgetRequest", &one, &[]),
        message_def("WatchWidgetRequest", &one, &[]),
        message_def("SyncWidgetsRequest", &[many], &[]),
    ];
    let methods = [
        (
            "SyncWidget",
            ".etag.v1.Widget",
            needs("name", "allow_missing"),
        ),
        (
            "WatchWidget",
            ".etag.v1.Widget",
            needs("name", "allow_missing"),
        ),
        (
            "SyncWidgets",
            ".etag.v1.Widget",
            needs("requests[].name", "requests[].allow_missing"),
        ),
    ];
    let grants = [
        (TYPE, "update", true),
        (TYPE, "create", false),
        (TYPE, "list", false),
    ];
    let server = server(&methods, &messages, held(&grants));
    for (creates, expected) in [(1, "PermissionDenied"), (0, "NotFound")] {
        let item = concat(&[bytes_field(1, CHILD.as_bytes()), int_field(2, creates)]);
        for rpc in ["SyncWidget", "WatchWidget"] {
            assert_eq!(answer(&server, rpc, &item, &[CHILD]), expected, "{rpc}");
        }
        let batch = message_field(1, &item);
        assert_eq!(answer(&server, "SyncWidgets", &batch, &[CHILD]), expected);
    }
}

/// What the operation is about has to exist, whether or not an item names the
/// same resource, and however the caller holds the permission for the item.
#[test]
fn a_partial_batch_fails_as_a_whole_without_its_own_resource() {
    let declared = requirements(&[
        requirement(3, "update", Some("name"), None, &[]),
        requirement(3, "tag", Some("names[]"), None, &[]),
    ]);
    let fields = [
        named(1, "name", TEAM_TYPE),
        listed(2, "names", TEAM_TYPE),
        flag(3, "return_partial_success"),
    ];
    let messages = [message_def("TagTeamsRequest", &fields, &[])];
    let methods = [("TagTeams", LONG_RUNNING, declared)];
    for (if_owner, lists) in [(false, true), (true, true), (true, false)] {
        let mut grants = vec![(TEAM_TYPE, "update", false), (TEAM_TYPE, "tag", if_owner)];
        if lists {
            grants.push((TEAM_TYPE, "list", false));
        }
        let server = server(&methods, &messages, held(&grants));
        for item in [TEAM, OTHER_TEAM] {
            let body = concat(&[
                bytes_field(1, TEAM.as_bytes()),
                bytes_field(2, item.as_bytes()),
                int_field(3, 1),
            ]);
            assert_eq!(answer(&server, "TagTeams", &body, &[]), "passes");
            assert_eq!(answer(&server, "TagTeams", &body, &[TEAM]), "NotFound");
        }
    }
}

/// How a batch says that what it deletes may be missing.
#[derive(Clone, Copy, PartialEq)]
enum Form {
    /// For each item, in the request of the singular method.
    Each,
    /// The same field, once for all items.
    Hoisted,
    /// For all items, which are bare names.
    Names,
}

/// Methods that delete one widget and several. The first can name a successor,
/// for which it declares a permission of the same class ahead of its own.
fn deletion(form: Form, policy: Policy) -> Server {
    let one = [
        named(1, "name", TYPE),
        flag(2, "allow_missing"),
        named(3, "successor", TYPE),
    ];
    let item = str_field(6, ".etag.v1.DeleteWidgetRequest");
    let items = match form {
        Form::Names => listed(1, "names", TYPE),
        _ => repeated_field_def("requests", 1, 11, &[item]),
    };
    let many = [
        items,
        flag(2, "allow_missing"),
        flag(3, "return_partial_success"),
    ];
    let messages = [
        message_def("DeleteWidgetRequest", &one, &[]),
        message_def("BatchDeleteWidgetsRequest", &many, &[]),
    ];
    let declared = |name: &str, successor: &str| {
        let delete = requirement(4, "delete", Some(name), None, &[]);
        let link = requirement(4, "link", Some(successor), None, &[]);
        requirements(&[link, delete])
    };
    let each = match form {
        Form::Names => standard(&[]),
        _ => declared("requests[].name", "requests[].successor"),
    };
    let methods = [
        (
            "DeleteWidget",
            ".google.protobuf.Empty",
            declared("name", "successor"),
        ),
        ("BatchDeleteWidgets", LONG_RUNNING, each),
    ];
    server(&methods, &messages, policy)
}

fn delete_one(name: &str, successor: &str, spares: bool) -> Vec<u8> {
    let name = bytes_field(1, name.as_bytes());
    let successor = bytes_field(3, successor.as_bytes());
    concat(&[name, int_field(2, spares.into()), successor])
}

fn delete_all(form: Form, items: &[(&str, &str)], spares: bool, partial: bool) -> Vec<u8> {
    let mut body = int_field(3, partial.into());
    for (name, successor) in items {
        body.extend(match form {
            Form::Names => bytes_field(1, name.as_bytes()),
            _ => message_field(
                1,
                &delete_one(name, successor, spares && form == Form::Each),
            ),
        });
    }
    body.extend(int_field(2, (spares && form != Form::Each).into()));
    body
}

/// Delete with `allow_missing` answers `OK` for a missing resource wherever it
/// would otherwise say `NOT_FOUND` (AIP-135), also as an item of a batch, which
/// can say so for itself or for all (AIP-235).
#[test]
fn a_batch_delete_may_find_its_resources_gone() {
    let items = [(CHILD, OTHER), (SECOND, OTHER)];
    for form in [Form::Each, Form::Hoisted, Form::Names] {
        for (lists, spares, row) in [
            (true, false, "NotFound"),
            (true, true, "nothing"),
            (false, false, "PermissionDenied"),
            (false, true, "PermissionDenied"),
        ] {
            let mut grants = vec![(TYPE, "delete", true), (TYPE, "link", false)];
            if lists {
                grants.push((TYPE, "list", false));
            }
            let server = deletion(form, held(&grants));
            let one = delete_one(CHILD, OTHER, spares);
            assert_eq!(answer(&server, "DeleteWidget", &one, &[CHILD]), row);
            // An atomic batch answers as one, and a partial one for each.
            let batch = |partial| {
                let body = delete_all(form, &items, spares, partial);
                answer(&server, "BatchDeleteWidgets", &body, &[CHILD])
            };
            let (whole, first) = match row {
                "nothing" => ("nothing delete", "passes"),
                _ => (row, row),
            };
            assert_eq!(batch(false), whole);
            assert_eq!(batch(true), format!("{first} passes"));
        }
        // An absence that is no failure leaves what is wrong with the request.
        let server = deletion(
            form,
            held(&[(TYPE, "delete", false), (TYPE, "link", false)]),
        );
        for (spares, asked, expected) in [
            (false, vec![CHILD.to_string()], "NotFound"),
            (true, vec![], "InvalidArgument"),
        ] {
            let twice = delete_all(form, &[items[0], items[0]], spares, false);
            let found = end(&server, "BatchDeleteWidgets", &twice, &[], &[CHILD]);
            assert_eq!(found, (asked, expected.to_string()));
        }
    }
}

/// A delete may change other resources too. If its own may be gone, and is, it
/// changes none of them. What it does to an item is what the item's own
/// permission is for.
#[test]
fn a_delete_without_its_resource_leaves_its_items_alone() {
    let fields = [
        named(1, "name", TYPE),
        flag(2, "allow_missing"),
        listed(3, "others", TYPE),
        flag(4, "return_partial_success"),
    ];
    let messages = [message_def("DeleteWidgetRequest", &fields, &[])];
    let declared = requirements(&[
        requirement(4, "delete", Some("name"), None, &[]),
        requirement(3, "unlink", Some("others[]"), None, &[]),
    ]);
    let methods = [("DeleteWidget", LONG_RUNNING, declared)];
    let others = [OTHER, SECOND].map(|name| bytes_field(3, name.as_bytes()));
    // The handler of an atomic batch finds out itself what is missing, unless
    // a decision depends on it.
    for (if_owner, partial) in [(true, false), (true, true), (false, true)] {
        let grants = [
            (TYPE, "delete", if_owner),
            (TYPE, "unlink", true),
            (TYPE, "list", false),
        ];
        let server = server(&methods, &messages, held(&grants));
        for (spares, missing, effect) in [
            (true, vec![], "write"),
            (false, vec![CHILD], "NotFound"),
            (true, vec![CHILD], "nothing"),
        ] {
            let flags = [int_field(2, spares.into()), int_field(4, partial.into())];
            for count in [1, 2] {
                let items = others[..count].concat();
                let body = concat(&[bytes_field(1, CHILD.as_bytes()), flags.concat(), items]);
                let expected = match effect {
                    "NotFound" => effect.to_string(),
                    _ if partial => vec!["passes"; count].join(" "),
                    _ => vec![effect; count].join(" "),
                };
                let found = answer(&server, "DeleteWidget", &body, &missing);
                assert_eq!(found, expected, "{if_owner} {partial} {spares} {count}");
            }
        }
    }
}

/// An update that also needs a permission to delete something in the resource is
/// still an update, and so is each one of a batch.
#[test]
fn an_extra_permission_does_not_make_an_update_a_delete() {
    let updates = |field: &str| {
        let update = requirement(3, "update", Some(field), None, &[]);
        let purge = requirement(4, "purge", Some(field), None, &[]);
        requirements(&[update, purge])
    };
    let of = |ty| str_field(6, ty);
    let widget = field_def("widget", 1, 11, &[of(".etag.v1.Widget")]);
    let items = repeated_field_def("requests", 1, 11, &[of(".etag.v1.UpdateWidgetRequest")]);
    let messages = [
        message_def("UpdateWidgetRequest", &[widget], &[]),
        message_def("BatchUpdateWidgetsRequest", &[items], &[]),
    ];
    let one = updates("widget.name");
    let all = updates("requests[].widget.name");
    let methods = [
        ("UpdateWidget", ".etag.v1.Widget", one),
        ("BatchUpdateWidgets", LONG_RUNNING, all),
    ];
    let grants = [(TYPE, "update", false), (TYPE, "purge", false)];
    let server = server(&methods, &messages, held(&grants));
    let items = [CHILD, SECOND].map(|name| update_body(name, &[], None, false));
    assert_eq!(answer(&server, "UpdateWidget", &items[0], &[]), "write");
    let batch = batch_update_body(&items, None, false);
    let found = answer(&server, "BatchUpdateWidgets", &batch, &[]);
    assert_eq!(found, "write write");
}

/// The same holds for a name that leads nowhere, and for one that leads to what
/// the caller may neither see nor delete. It does not hold for another name.
#[test]
fn a_batch_delete_may_name_what_does_not_exist() {
    let alias = "companies/A/teams/B/widgets/mine";
    let mut policy = held(&[(TYPE, "list", false), (TYPE, "link", false)]);
    policy.assign_subject(
        "alice",
        permit(nm(TEAM), vec![operation_selector("delete")]),
    );
    for form in [Form::Each, Form::Hoisted] {
        let server = deletion(form, policy.clone());
        for (item, spares, single) in [
            ((alias, OTHER), false, "NotFound"),
            ((alias, OTHER), true, "nothing"),
            ((CHILD, alias), false, "NotFound"),
            ((CHILD, alias), true, "NotFound"),
        ] {
            for lead in [unknown(alias), found(alias, OTHER)] {
                let hidden = matches!(lead, Alias::Resolved { .. });
                if hidden && item.1 == alias {
                    continue;
                }
                let leads = [lead];
                let one = delete_one(item.0, item.1, spares);
                let found = end(&server, "DeleteWidget", &one, &leads, &[]).1;
                assert_eq!(found, single, "{item:?} {hidden}");
                let batch = |partial| {
                    let body = delete_all(form, &[item, (SECOND, OTHER)], spares, partial);
                    end(&server, "BatchDeleteWidgets", &body, &leads, &[]).1
                };
                let (whole, first) = match single {
                    "nothing" => ("nothing delete", "passes"),
                    _ => (single, single),
                };
                assert_eq!(batch(false), whole, "{item:?} {hidden}");
                assert_eq!(batch(true), format!("{first} passes"), "{item:?} {hidden}");
            }
        }
    }
}

/// A name that leads to what the caller may not see changes nothing (§4.3): a
/// call that lacks its resource ends as it would with an unknown name there.
#[test]
fn a_missing_resource_beside_a_hidden_name_is_reported() {
    let fields = [named(1, "name", TEAM_TYPE), named(2, "widget", TYPE)];
    let of = str_field(6, ".etag.v1.MeetTeamRequest");
    let items = repeated_field_def("requests", 1, 11, &[of]);
    let messages = [
        message_def("MeetTeamRequest", &fields, &[]),
        message_def("BatchMeetTeamsRequest", &[items], &[]),
    ];
    let alias = "companies/A/teams/B/widgets/mine";
    let body = concat(&[
        bytes_field(1, TEAM.as_bytes()),
        bytes_field(2, alias.as_bytes()),
    ]);
    let twice = [bytes_field(1, &body), bytes_field(1, &body)].concat();
    let (missing, denied) = ("NotFound", "PermissionDenied");
    // Whether the widget's team has to be entered or the widget itself, whether
    // the caller can list teams, and how a call ends whose widget is unknown,
    // and one whose team is missing.
    for (parent, lists, unknown_ends, team_ends) in [
        (true, true, missing, missing),
        (true, false, missing, denied),
        (false, true, denied, denied),
    ] {
        let declared = |name: &str, widget: &str| {
            requirements(&[
                requirement(3, "update", Some(name), None, &[]),
                requirement(6, "enter", Some(widget), None, &[num(9, parent.into())]),
            ])
        };
        let all = declared("requests[].name", "requests[].widget");
        let methods = [
            ("MeetTeam", ".etag.v1.Team", declared("name", "widget")),
            ("BatchMeetTeams", LONG_RUNNING, all),
        ];
        let mut policy = held(&[(TEAM_TYPE, "update", false)]);
        let enter = |scope: &str| permit(nm(scope), vec![operation_selector("enter")]);
        policy.assign_subject("alice", enter(TEAM).when("owner").unwrap());
        policy.assign_subject("alice", enter("companies/A/teams/B2"));
        if lists {
            let list = Selector::operation(TEAM_TYPE, "list");
            policy.assign_subject("alice", permit(Name::root(), vec![list]));
        }
        let server = server(&methods, &messages, policy);
        for (lead, whole) in [
            (unknown(alias), unknown_ends),
            (found(alias, OTHER), "write"),
        ] {
            let leads = [lead];
            assert_eq!(end(&server, "MeetTeam", &body, &leads, &[]).1, whole);
            let (_, found) = end(&server, "MeetTeam", &body, &leads, &[TEAM]);
            assert_eq!(found, team_ends);
            let (_, found) = end(&server, "BatchMeetTeams", &twice, &leads, &[]);
            assert_eq!(found, whole.replace("write", "write write"));
        }
    }
}
