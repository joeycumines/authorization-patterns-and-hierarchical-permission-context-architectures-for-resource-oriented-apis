//! Policies, handlers and callers for a service: mostly valid, and wrong in
//! one place at a time.

use super::api::{Api, spread};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::Name;
use authz::context::{Profile, Projection};
use authz::descriptor::AccessClass;
use authz::policy::{Action, Ceiling, ErrorPolicy, Limit, ResourceType, Selector};

pub const SUBJECTS: &[&str] = &["alice", "bob"];
const GROUPS: &[&str] = &["team", "staff"];
const ROLES: &[&str] = &["viewer", "editor", "missing"];
pub const PREDICATES: &[&str] = &["owner", "active", "unregistered"];
const CLASSES: &[AccessClass] = &[
    AccessClass::Read,
    AccessClass::Create,
    AccessClass::Update,
    AccessClass::Delete,
    AccessClass::Admin,
    AccessClass::Execute,
];

fn list(items: impl IntoIterator<Item = Val>) -> Val {
    Val::List(items.into_iter().collect())
}

/// A site that the service can grant at, which is a resource or the root.
pub fn site(choices: &mut Choices<'_>, api: &Api) -> Name {
    let site = match choices.below(8) {
        0..3 => "",
        3..5 => api.parent(choices),
        _ => api.name(choices),
    };
    Name::parse(site).unwrap_or_else(|_| Name::root())
}

fn resource_type(choices: &mut Choices<'_>, api: &Api) -> String {
    api.types[spread(choices, api.types.len())].clone()
}

pub fn selector(choices: &mut Choices<'_>, api: &Api) -> Selector {
    Selector {
        resource: if choices.rarely(2) {
            ResourceType::Any
        } else if choices.rarely(24) {
            ResourceType::Exact("other.example/Thing".into())
        } else {
            ResourceType::Exact(resource_type(choices, api))
        },
        action: if choices.rarely(3) {
            Action::Operation(if choices.rarely(16) {
                choices.pick(&["retired", "Bad", ""]).into()
            } else {
                choices.pick(&api.operations)
            })
        } else {
            Action::Class(choices.pick(CLASSES))
        },
    }
}

/// One selector or more, and seldom none.
pub fn selectors(choices: &mut Choices<'_>, api: &Api) -> Vec<Selector> {
    let count = if choices.rarely(24) {
        0
    } else {
        1 + choices.below(4)
    };
    (0..count).map(|_| selector(choices, api)).collect()
}

pub fn ceiling(choices: &mut Choices<'_>, api: &Api) -> Ceiling {
    if !choices.rarely(3) {
        return Ceiling::Unrestricted;
    }
    Ceiling::Restricted(choices.list(3, |choices| Limit {
        resource: if choices.rarely(3) {
            ResourceType::Any
        } else {
            ResourceType::Exact(if choices.rarely(16) {
                "bad type".into()
            } else {
                resource_type(choices, api)
            })
        },
        class: choices.pick(CLASSES),
    }))
}

fn scoped_ceilings(choices: &mut Choices<'_>, api: &Api) -> Vec<Val> {
    choices.list(2, |choices| {
        con(
            "ScopedCeiling",
            [val(site(choices, api)), val(ceiling(choices, api))],
        )
    })
}

/// A policy that Direct can project uses only plain permits.
#[derive(Clone, Copy, PartialEq)]
pub enum Style {
    Additive,
    Full,
}

pub fn grant(choices: &mut Choices<'_>, api: &Api, style: Style) -> Val {
    let site = val(site(choices, api));
    let selection = if choices.rarely(3) {
        con(
            "Roles",
            [list([text(if choices.rarely(12) {
                choices.pick(ROLES)
            } else {
                choices.pick(&ROLES[..2])
            })])],
        )
    } else {
        con("Selectors", [val(selectors(choices, api))])
    };
    let full = style == Style::Full || choices.rarely(24);
    let effect = if full && choices.rarely(4) {
        "policy::Grant::forbid"
    } else {
        "policy::Grant::permit"
    };
    let mut grant = con(effect, [site, selection]);
    if full && choices.rarely(3) {
        let predicate = if choices.rarely(12) {
            choices.pick(PREDICATES)
        } else {
            choices.pick(&PREDICATES[..2])
        };
        grant = con("policy::Grant::when", [grant, text(predicate)]);
    }
    if full && choices.rarely(5) {
        grant = con("policy::Grant::fallible", [grant]);
    }
    if full && choices.rarely(10) {
        grant = con("policy::Grant::private", [grant]);
    }
    if choices.rarely(8) {
        let ceiling = val(ceiling(choices, api));
        grant = con("policy::Grant::with_ceiling", [grant, ceiling]);
    }
    grant
}

/// A binding that permits everything everywhere, perhaps on a condition.
fn everything(subject: &str, predicate: Option<&str>) -> Val {
    let all = CLASSES.iter().map(|class| Selector {
        resource: ResourceType::Any,
        action: Action::Class(*class),
    });
    let selection = con("Selectors", [val(all.collect::<Vec<_>>())]);
    let mut grant = con("policy::Grant::permit", [val(Name::root()), selection]);
    if let Some(predicate) = predicate {
        grant = con("policy::Grant::when", [grant, text(predicate)]);
    }
    con("Assignment", [con("Subject", [text(subject)]), grant])
}

/// A document that holds only bindings.
fn plain(bindings: Vec<Val>) -> Val {
    let mut parts = vec![Val::List(Vec::new()); 7];
    parts[1] = Val::List(bindings);
    con("Policy", parts)
}

/// A whole policy document, as the call that builds it.
pub fn policy(choices: &mut Choices<'_>, api: &Api, style: Style) -> Val {
    // Most calls get past a broad policy, and so to what follows a decision.
    if choices.rarely(3) {
        let bindings = SUBJECTS.iter().map(|subject| {
            let predicate = choices.pick(&[None, Some(PREDICATES[0]), Some(PREDICATES[1])]);
            everything(subject, predicate.filter(|_| style == Style::Full))
        });
        let mut bindings: Vec<Val> = bindings.collect();
        if choices.rarely(3) {
            let recipient = con("Subject", [text(choices.pick(SUBJECTS))]);
            bindings.push(con("Assignment", [recipient, grant(choices, api, style)]));
        }
        return plain(bindings);
    }
    let roles = ROLES[..2].iter().map(|role| {
        let selectors = if choices.rarely(2) {
            vec![Selector {
                resource: ResourceType::Any,
                action: Action::Class(AccessClass::Read),
            }]
        } else {
            selectors(choices, api)
        };
        con("Role", [text(role), val(selectors)])
    });
    let roles = list(roles.collect::<Vec<_>>());
    let bindings = 1 + choices.below(5);
    let bindings = list(
        (0..bindings)
            .map(|_| {
                let recipient = if choices.rarely(4) {
                    con("Group", [text(choices.pick(GROUPS))])
                } else {
                    con("Subject", [text(choices.pick(SUBJECTS))])
                };
                con("Assignment", [recipient, grant(choices, api, style)])
            })
            .collect::<Vec<_>>(),
    );
    let memberships = list(choices.list(2, |choices| {
        con(
            "Membership",
            [text(choices.pick(GROUPS)), text(choices.pick(SUBJECTS))],
        )
    }));
    let boundaries = if style == Style::Full && choices.rarely(2) {
        choices.list(3, |choices| {
            con(
                "Boundary",
                [
                    text(&choices.pick(&api.keys)),
                    val(choices.pick(&api.levels)),
                ],
            )
        })
    } else {
        Vec::new()
    };
    let parents = if choices.rarely(4) {
        choices.list(2, |choices| {
            con(
                "VisibleParent",
                [text(choices.pick(SUBJECTS)), val(site(choices, api))],
            )
        })
    } else {
        Vec::new()
    };
    let ceilings = if choices.rarely(4) {
        scoped_ceilings(choices, api)
    } else {
        Vec::new()
    };
    let as_written = if choices.rarely(4) {
        choices.list(2, |choices| text(&choices.pick(&api.types)))
    } else {
        Vec::new()
    };
    con(
        "Policy",
        [
            roles,
            bindings,
            memberships,
            Val::List(boundaries),
            Val::List(parents),
            Val::List(ceilings),
            Val::List(as_written),
        ],
    )
}

/// Everything the service needs, seldom without one part.
pub fn handlers(choices: &mut Choices<'_>, api: &Api) -> Val {
    let predicates = PREDICATES[..2].iter().map(|name| String::from(*name));
    let parts = api.handlers.iter().cloned().chain([predicates.collect()]);
    let parts: Vec<Val> = parts
        .map(|names| {
            if choices.rarely(40) {
                Val::List(Vec::new())
            } else {
                list(names.iter().map(|name| text(name)))
            }
        })
        .collect();
    con("Handlers", parts)
}

pub fn projection(choices: &mut Choices<'_>, style: Style) -> Projection {
    match (style, choices.below(4)) {
        (Style::Additive, _) => Projection::Direct,
        (_, 0) => Projection::Declarations,
        (_, other) => Projection::Indexed {
            maximum: if other == 1 {
                Profile::GrantShaped
            } else {
                Profile::ScopedClaims
            },
            descendant_budget: if choices.rarely(4) {
                Some(choices.below(3))
            } else {
                None
            },
        },
    }
}

pub const ERRORS: &[ErrorPolicy] = &[ErrorPolicy::FailClosed, ErrorPolicy::SkipErrors];

/// The call that makes a caller, whose session is part of its context.
pub fn caller(choices: &mut Choices<'_>, api: &Api, style: Style) -> Val {
    let subject = choices.pick(SUBJECTS);
    let session = choices.pick(&["s1", "s2"]);
    let mut caller = con(
        "server::Caller::new",
        [con(
            "CallerIdentity",
            [text(subject), text(&format!("{subject}/{session}"))],
        )],
    );
    if choices.rarely(4) {
        let ceiling = val(ceiling(choices, api));
        caller = con("server::Caller::with_ceiling", [caller, ceiling]);
    }
    if choices.rarely(6) {
        let sites = scoped_ceilings(choices, api);
        caller = con(
            "server::Caller::with_scoped_ceilings",
            [caller, Val::List(sites)],
        );
    }
    if choices.rarely(4) {
        let kind = choices.pick(&["Supplement", "Replace"]);
        let grants = choices.list(2, |choices| grant(choices, api, style));
        caller = con(
            "server::Caller::with_grants",
            [caller, con(kind, [Val::List(grants)])],
        );
    }
    caller
}

/// A server with every handler it needs, unless its policy is refused.
pub fn server(
    choices: &mut Choices<'_>,
    session: &mut Session,
    api: &Api,
    style: Style,
) -> Option<usize> {
    let catalog = api.interpret(session)?;
    let args = [
        catalog,
        policy(choices, api, style),
        val(projection(choices, style)),
    ];
    if choices.rarely(8) {
        let args = [args[0].clone(), args[1].clone()];
        return session.call("server::Server::new", args).slot();
    }
    let store = session.call("store::Store::new", args).slot()?;
    let args = [
        Val::Slot(store),
        handlers(choices, api),
        val(choices.pick(ERRORS)),
    ];
    session.call("server::Server::register", args).slot()
}

/// Two callers, which can be one subject in two sessions.
pub fn callers(
    choices: &mut Choices<'_>,
    session: &mut Session,
    api: &Api,
    style: Style,
) -> Vec<usize> {
    let made = (0..2).filter_map(|_| match caller(choices, api, style) {
        Val::Con(name, args) => session.call(&name, args).slot(),
        _ => None,
    });
    made.collect()
}

/// A server that lets one caller do everything, so that a reply shows how a
/// request was read. Returns the call that makes its pin.
pub fn open_server(session: &mut Session, api: &Api) -> Option<Val> {
    let policy = plain(vec![everything("alice", None)]);
    let catalog = api.interpret(session)?;
    let args = [catalog, policy, val(Projection::Direct)];
    let store = session.call("store::Store::new", args).slot()?;
    let handlers = handlers(&mut Choices::new(&[]), api);
    let args = [Val::Slot(store), handlers, val(ErrorPolicy::FailClosed)];
    let server = session.call("server::Server::register", args).slot()?;
    let identity = con("CallerIdentity", [text("alice"), text("alice/s1")]);
    let caller = session.call("server::Caller::new", [identity]).slot()?;
    let args = [Val::Slot(server), Val::Slot(caller), text("r1")];
    Some(con("server::Server::pin", args))
}
