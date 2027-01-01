//! Public values on their own: copies, equality, and formatting into a writer
//! that can fail at any write.

use super::{PROFILES, name, response, scope, time};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::traits::IMPLS;
use crate::trace::val::{Val, con, text};
use authz::context::Profile;
use authz::{Name, Pattern};

fn list(choices: &mut Choices<'_>, mut item: impl FnMut(&mut Choices<'_>) -> Val) -> Val {
    Val::List(choices.list(3, |choices| item(choices)))
}

fn word(choices: &mut Choices<'_>) -> Val {
    text(choices.pick(&[
        "a",
        "",
        "get",
        "widgets.example/Widget",
        "a\n\"\\\t\u{0}\u{e9}\u{202e}",
    ]))
}

fn optional(choices: &mut Choices<'_>, item: fn(&mut Choices<'_>) -> Val) -> Val {
    if choices.rarely(2) {
        con("none", [])
    } else {
        con("some", [item(choices)])
    }
}

fn steps(choices: &mut Choices<'_>) -> Val {
    list(choices, |choices| Val::Num(choices.pick(&[0, 4, 51_001])))
}

fn some_name(choices: &mut Choices<'_>) -> Name {
    if choices.rarely(3) {
        let odd = [
            "a\u{e9}",
            "a\u{202e}b",
            "a\u{2028}",
            "x\u{1f600}",
            "a\\b",
            "\u{feff}a",
        ];
        Name::parse(choices.pick(&odd)).unwrap_or_else(|_| Name::root())
    } else {
        name(choices)
    }
}

/// A value of a type that has no invariant across its parts, or `None` for a
/// type whose values only a call makes.
fn value(choices: &mut Choices<'_>, path: &str) -> Option<Val> {
    let short = path.rsplit("::").next().unwrap_or(path);
    let plain: &[&str] = match short {
        "Visibility" => &["OwnResource", "Readable", "Hidden"],
        "Features" => &["Core", "FieldGuards"],
        "RefreshAction" => &["None", "RefreshDescriptors"],
        "Rejection" => &[
            "Malformed",
            "WrongService",
            "WrongProfile",
            "Expired",
            "StaleFloor",
        ],
        "Retention" => &["Single", "Multi"],
        "Unavailable" => &["Unimplemented", "Ceiling", "Effect"],
        "Verdict" => &[
            "Allow",
            "DenyPolicy",
            "DenyCeiling",
            "Conditional",
            "Unloaded",
            "Defer",
        ],
        "ContextError" => &[
            "Disabled",
            "InvalidQuery",
            "Fault",
            "InvalidSnapshot",
            "Unavailable",
            "MalformedWire",
            "TooLarge",
            "InvalidUtf8",
            "UnknownProfile",
            "InvalidContext",
        ],
        "Kind" => &["Allow", "Deny", "Conditional"],
        "Profile" => &["GrantShaped", "ScopedClaims"],
        "AccessClass" => &["Read", "Create", "Update", "Delete", "Admin", "Execute"],
        "MethodEffect" => &["ReadOnly", "Mutating", "Destructive", "Unknown"],
        "PartialSuccess" => &["Never", "Always", "RequestSelected"],
        "Standard" => &[
            "Get",
            "List",
            "Create",
            "Update",
            "Delete",
            "BatchGet",
            "BatchCreate",
            "BatchUpdate",
            "BatchDelete",
        ],
        "RegistrationError" => &[
            "TooLarge",
            "TooManyFields",
            "TooDeep",
            "MalformedDescriptor",
            "InvalidUtf8",
            "InvalidMetamodel",
            "UnsupportedProto2",
            "UnsupportedEdition",
            "InvalidFeature",
            "InvalidIdentifier",
            "DuplicateSymbol",
            "InvalidImport",
            "UnresolvedType",
            "InvalidField",
            "DuplicateOption",
            "MissingService",
            "InvalidServiceName",
            "InvalidResource",
            "InvalidPattern",
            "ConflictingPatterns",
            "ConflictingPlural",
            "MissingDeclaration",
            "AmbiguousDeclaration",
            "InvalidMethodShape",
            "InvalidReference",
            "InvalidExtension",
            "InvalidWildcard",
            "ConflictingPermission",
            "TooManyResources",
            "TooManyPatterns",
            "ConflictingResource",
        ],
        "Change" => &["Added", "Removed", "Edited"],
        "KeyPart" => &["ResourceType", "Class", "ExplicitGrantOnly", "Patterns"],
        "MethodPart" => &[
            "Disposition",
            "Signature",
            "Shape",
            "Permissions",
            "Targets",
            "Patterns",
            "Conditions",
            "Wildcards",
            "ItemFilter",
            "Batch",
            "Guards",
        ],
        "ResourcePart" => &["Plural", "Patterns"],
        "PatternError" => &["InvalidSegment", "RepeatedVariable", "TooLong"],
        "RegionError" => &["InvalidHole"],
        "NameError" => &[
            "TooLong",
            "TooManySegments",
            "InvalidUtf8",
            "InvalidSegment",
        ],
        "FenceError" => &["InvalidFloor", "Unavailable"],
        "ReplicaState" => &["Active", "FloorUnplaceable", "Retired"],
        "SourceError" => &["EmptyToken", "InvalidRevision", "InvalidEpoch"],
        "AlertKind" => &["PrivateRule", "NonUniqueResource", "BroaderThanCeiling"],
        "Decision" => &["Allow", "Deny"],
        "ErrorPolicy" => &["FailClosed", "SkipErrors"],
        "Fault" => &["Succeeded", "Failed"],
        "PolicyError" => &[
            "MissingHandler",
            "Capacity",
            "InvalidSubject",
            "InvalidRole",
            "InvalidScope",
            "InvalidResourceType",
            "InvalidOperation",
            "EmptySelection",
            "InvalidPredicate",
            "BroaderThanCeiling",
            "NotAdditive",
            "InvalidPrivacy",
        ],
        "Encoding" => &["Protobuf", "ProtoJson"],
        "GatewayError" => &[
            "UnknownMethod",
            "InvalidTemplate",
            "InvalidBodyMapping",
            "NoRoute",
            "InvalidMetadata",
            "InvalidQuery",
            "UnknownField",
            "ConflictingField",
            "MalformedBody",
            "TooLarge",
        ],
        "HttpMethod" => &["Get", "Post", "Put", "Patch", "Delete"],
        "Code" => &[
            "PermissionDenied",
            "InvalidArgument",
            "NotFound",
            "AlreadyExists",
            "Unimplemented",
            "Unavailable",
            "FailedPrecondition",
            "Aborted",
            "ServerFault",
        ],
        "Effect" if path.starts_with("policy") => &["Permit", "Forbid"],
        _ => &[],
    };
    if !plain.is_empty() {
        return Some(con(choices.pick(plain), []));
    }
    let part = |path: &str, choices: &mut Choices<'_>| value(choices, path);
    Some(match short {
        "ClientError" => match choices.below(3) {
            0 => con("Descriptors", [part("RegistrationError", choices)?]),
            _ => con(
                choices.pick(&[
                    "NoService",
                    "EmptySession",
                    "EmptyEtag",
                    "SingleRequiresRoot",
                    "EmptyAnchors",
                    "TooManyAnchors",
                    "DuplicateAnchor",
                    "InvalidAnchor",
                    "GenerationExhausted",
                ]),
                [],
            ),
        },
        "Receipt" => match choices.below(6) {
            0 => con("Ignored", []),
            5 => con("Unchanged", []),
            1 => con("Cleared", [part("Rejection", choices)?]),
            2 => con("Incomplete", [Val::Num(choices.below(3) as i128)]),
            3 => con("Rejected", [part("Rejection", choices)?]),
            _ => {
                let refresh = part("RefreshAction", choices)?;
                con("Accepted", [refresh, Val::Num(choices.below(3) as i128)])
            }
        },
        "Response" => {
            let anchors = choices.list(2, name);
            let profile = choices.pick(PROFILES);
            val(response(choices, "widgets.example", profile, &anchors))
        }
        "Context" | "Group" | "KeySet" | "Stamp" => {
            let anchors = [name(choices)];
            let reply = response(choices, "widgets.example", PROFILES[0], &anchors);
            match short {
                "Context" => val(reply.contexts.first()?),
                "Group" => val(reply.contexts.first()?.claims.first()?),
                "KeySet" => val(reply.key_sets.first()?),
                _ => val(&reply.stamp),
            }
        }
        "Scope" => val(scope(choices)),
        "Disposition" => match choices.below(4) {
            0 => con("HandlerPolicy", [word(choices)]),
            other => con(
                ["Requirements", "Unimplemented", "Undeclared"][other - 1],
                [],
            ),
        },
        "Target" => match choices.below(4) {
            0 => con("Root", []),
            other => con(
                ["Resource", "Parent", "ParentOf"][other - 1],
                [word(choices)],
            ),
        },
        "Place" => con("Place", [word(choices), steps(choices)]),
        "Diagnostic" => {
            let error = part("RegistrationError", choices)?;
            con("Diagnostic", [error, part("Place", choices)?])
        }
        "Idempotency" => match choices.below(4) {
            0 => con("Other", [Val::Num(3)]),
            other => con(["Unknown", "NoSideEffects", "Idempotent"][other - 1], []),
        },
        "Api" => con("Api", [optional(choices, word), list(choices, word)]),
        "ModuleRpc" => {
            let declared = con(choices.pick(&["true", "false"]), []);
            let level = part("Idempotency", choices)?;
            con(
                "ModuleRpc",
                [word(choices), declared, level, part("Place", choices)?],
            )
        }
        "Module" => {
            let made =
                |kind| move |choices: &mut Choices<'_>| value(choices, kind).expect("a value");
            let apis = list(choices, made("Api"));
            let orphans = list(choices, made("Place"));
            con("Module", [apis, orphans, list(choices, made("ModuleRpc"))])
        }
        "AuthzExtensions" => {
            let field = if choices.rarely(2) {
                con("none", [])
            } else {
                con("some", [Val::Num(51_003)])
            };
            con(
                "AuthzExtensions",
                [Val::Num(51_001), Val::Num(51_002), field],
            )
        }
        "Atom" => con(choices.pick(&["Literal", "Id"]), [word(choices)]),
        "Pattern" => {
            val(Pattern::parse(choices.pick(&["a", "a/{b}", "a/{b}/c/{d}", "a/{b}/c"])).ok()?)
        }
        "Region" => {
            let holes = choices.list(2, |choices| choices.pick(&["a/b", "a/b/c", "a/c"]));
            let holes = holes
                .iter()
                .map(|hole| val(Name::parse(hole).expect("a valid name")));
            con(
                "Region",
                [val(Name::parse("a").ok()?), Val::List(holes.collect())],
            )
        }
        "Revision" => {
            let authority = choices.pick(&["a", "b"]);
            let (epoch, counter) = (1 + choices.below(2), choices.below(2));
            con(
                "Revision",
                [
                    text(authority),
                    Val::Num(epoch as i128),
                    Val::Num(counter as i128),
                ],
            )
        }
        "SnapshotToken" => text(choices.pick(&["t1", "t2", "v1:a:1:0"])),
        "Timestamp" => val(time(choices)),
        "Name" => val(some_name(choices)),
        "Action" => match choices.below(2) {
            0 => con("Class", [part("AccessClass", choices)?]),
            _ => con("Operation", [word(choices)]),
        },
        "ResourceType" => match choices.below(2) {
            0 => con("Any", []),
            _ => con("Exact", [word(choices)]),
        },
        "Limit" => con(
            "Limit",
            [
                part("ResourceType", choices)?,
                part("AccessClass", choices)?,
            ],
        ),
        "Selector" => con(
            "Selector",
            [part("ResourceType", choices)?, part("Action", choices)?],
        ),
        "Ceiling" => match choices.below(2) {
            0 => con("Unrestricted", []),
            _ => {
                let limits = choices.list(2, |choices| {
                    value(choices, "Limit").unwrap_or_else(|| word(choices))
                });
                con("Restricted", [Val::List(limits)])
            }
        },
        "ScopedCeiling" => con(
            "ScopedCeiling",
            [val(name(choices)), part("Ceiling", choices)?],
        ),
        "Selection" => match choices.below(2) {
            0 => con("Roles", [list(choices, word)]),
            _ => con(
                "Selectors",
                [list(choices, |choices| {
                    value(choices, "Selector").expect("a value")
                })],
            ),
        },
        "Role" => {
            let name = word(choices);
            con(
                "Role",
                [
                    name,
                    list(choices, |choices| {
                        value(choices, "Selector").expect("a value")
                    }),
                ],
            )
        }
        "Recipient" => con(choices.pick(&["Subject", "Group"]), [word(choices)]),
        "Membership" => con("Membership", [word(choices), word(choices)]),
        "Boundary" => con("Boundary", [word(choices), part("Pattern", choices)?]),
        "VisibleParent" => con("VisibleParent", [word(choices), val(name(choices))]),
        "Address" => match choices.below(5) {
            0 => con("Unbound", []),
            1 => con("Unknown", []),
            2 => con("Concrete", [val(name(choices))]),
            3 => con("Wildcard", [part("Pattern", choices)?]),
            _ => {
                let patterns = choices.list(2, |choices| value(choices, "Pattern"));
                con(
                    "Missing",
                    [Val::List(patterns.into_iter().flatten().collect())],
                )
            }
        },
        // The enumeration of policies, which has the same name, is above.
        "Effect" => match choices.below(6) {
            0 => con("NoChange", []),
            1 => con("OpenStream", []),
            2 => con("ListRange", [part("Pattern", choices)?]),
            3 => con("Move", [val(name(choices)), val(name(choices))]),
            _ => con(
                choices.pick(&["Read", "List", "Write", "Delete"]),
                [val(name(choices))],
            ),
        },
        "QueryError" => con(
            "QueryError",
            [part("ContextError", choices)?, Val::List(Vec::new())],
        ),
        _ => return None,
    })
}

/// The constructors, each against the value that it should make.
fn construct(choices: &mut Choices<'_>, session: &mut Session) {
    let list = || Val::List(Vec::new());
    let any = |choices: &mut Choices<'_>, path: &str| value(choices, path).expect("a value");
    let (name, args, expected) = match choices.below(10) {
        9 => {
            let selection = any(choices, "Selection");
            let grant = con("policy::Grant::permit", [val(Name::root()), selection]);
            let predicate = choices.pick(&["", "owner"]);
            let made = session.call("policy::Grant::when", [grant, text(predicate)]);
            assert_eq!(made.args("Err").is_some(), predicate.is_empty());
            session.saw(format!("when/{}", made.outcome()));
            return;
        }
        0 => {
            let (resource, class) = (word(choices), any(choices, "AccessClass"));
            let selector = [
                con("Exact", [resource.clone()]),
                con("Class", [class.clone()]),
            ];
            (
                "policy::Selector::class",
                vec![resource, class],
                con("Selector", selector),
            )
        }
        1 => {
            let (resource, operation) = (word(choices), word(choices));
            let selector = [
                con("Exact", [resource.clone()]),
                con("Operation", [operation.clone()]),
            ];
            (
                "policy::Selector::operation",
                vec![resource, operation],
                con("Selector", selector),
            )
        }
        2 => {
            let role = any(choices, "Role");
            let args = role.args("Role").expect("a role").to_vec();
            ("policy::document::Role::new", args, role)
        }
        3 | 4 => {
            let name = choices.pick(&[
                "policy::document::Policy::new",
                "policy::document::Policy::Default::default",
            ]);
            (
                name,
                Vec::new(),
                con("Policy", (0..7).map(|_| list()).collect::<Vec<_>>()),
            )
        }
        5 => (
            "server::Handlers::none",
            Vec::new(),
            con("Handlers", (0..6).map(|_| list()).collect::<Vec<_>>()),
        ),
        6 => {
            let (one, two) = (choices.pick(PROFILES), choices.pick(PROFILES));
            let both = matches!((one, two), (Profile::ScopedClaims, Profile::ScopedClaims));
            let expected = if both {
                Profile::ScopedClaims
            } else {
                Profile::GrantShaped
            };
            (
                "context::Profile::negotiate",
                vec![val(one), val(two)],
                val(expected),
            )
        }
        _ => {
            let (name, code) = choices.pick(&[
                ("server::Status::invalid_argument", "InvalidArgument"),
                ("server::Status::not_found", "NotFound"),
                ("server::Status::already_exists", "AlreadyExists"),
                ("server::Status::failed_precondition", "FailedPrecondition"),
                ("server::Status::aborted", "Aborted"),
                ("server::Status::unimplemented", "Unimplemented"),
                ("server::Status::unavailable", "Unavailable"),
            ]);
            let made = session.call(name, [word(choices)]);
            assert!(
                made.to_string().contains(&format!("(Status {code} ")),
                "{name} makes {made}"
            );
            return;
        }
    };
    let made = session.call(name, args);
    assert_eq!(made, expected, "{name}");
}

/// A value to pass, and what the crate shows for it. A grant is an object, so
/// a call makes it.
fn subject(choices: &mut Choices<'_>, session: &mut Session, path: &str) -> Option<(Val, Val)> {
    let short = path.rsplit("::").next().unwrap_or(path);
    if !["Grant", "Assignment"].contains(&short) {
        return value(choices, path).map(|value| (value.clone(), value));
    }
    let make = choices.pick(&["policy::Grant::permit", "policy::Grant::forbid"]);
    let selection = value(choices, "policy::Selection")?;
    let shown = session.call(make, [val(name(choices)), selection]);
    let grant = Val::Slot(shown.slot().expect("a grant is an object"));
    if short == "Grant" {
        return Some((grant, shown));
    }
    let recipient = value(choices, "policy::document::Recipient")?;
    let whole = |grant| con("Assignment", [recipient.clone(), grant]);
    Some((whole(grant), whole(shown)))
}

pub fn run(choices: &mut Choices<'_>, session: &mut Session) {
    for _ in 0..24 {
        if choices.rarely(6) {
            construct(choices, session);
        }
        let (method, types) = choices.pick(IMPLS);
        let path = choices.pick(types);
        let Some((first, shown)) = subject(choices, session, path) else {
            continue;
        };
        let call = format!("{path}{method}");
        let args = match method {
            "::Clone::clone" => vec![first.clone()],
            // Two draws of one type are often equal, and one with itself is.
            "::PartialEq::eq" => {
                let second = if choices.rarely(4) {
                    first.clone()
                } else {
                    value(choices, path).unwrap_or_else(|| first.clone())
                };
                vec![first.clone(), second]
            }
            _ => vec![
                first.clone(),
                val(choices.list(3, |choices| !choices.rarely(3))),
            ],
        };
        let made = session.call(&call, args.clone());
        match method {
            "::Clone::clone" => {
                made.assert_same(&shown, format_args!("{path} has a copy that differs"));
            }
            "::PartialEq::eq" => {
                assert_eq!(made, val(args[0] == args[1]), "{path} compares wrongly");
            }
            // A writer's error ends the output and is the result.
            _ => {
                let answers = val(false);
                let Some([result, Val::List(writes)]) = made.args("pair") else {
                    panic!("formatting returned {made}")
                };
                let Val::List(replies) = &args[1] else {
                    continue;
                };
                let failed = replies
                    .iter()
                    .take(writes.len())
                    .position(|reply| *reply == answers);
                assert_eq!(
                    result.args("Err").is_some(),
                    failed.is_some(),
                    "{call} lost an error"
                );
                assert!(
                    failed.is_none_or(|at| at + 1 == writes.len()),
                    "{call} went on after an error"
                );
            }
        }
        if choices.is_empty() {
            return;
        }
    }
}
