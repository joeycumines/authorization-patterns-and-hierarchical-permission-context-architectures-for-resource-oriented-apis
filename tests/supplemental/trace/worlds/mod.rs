//! Generators of traces. A world runs live against the crate, so a later
//! call can use what an earlier one returned.

pub mod api;
mod authoring;
mod catalog;
mod client;
mod context_wire;
mod declarations;
mod enforcement;
mod evolution;
mod fields;
mod freshness;
pub mod limits;
mod names;
mod patterns;
mod policy;
mod publication;
mod requests;
mod rollout;
mod schema;
mod values;

use super::Session;
use super::choices::Choices;
use super::val::{Val, con, text as string};
use authz::Name;
use authz::context::{Context, Group, KeySet, Kind, Profile, Response, Scope, Stamp};
use authz::freshness::Timestamp;

pub type World = fn(&mut Choices<'_>, &mut Session);

pub const WORLDS: &[(&str, World)] = &[
    ("authoring", authoring::run),
    ("catalog", catalog::run),
    ("client", client::run),
    ("context_wire", context_wire::run),
    ("declarations", declarations::run),
    ("encodings", enforcement::encodings_agree),
    ("enforcement", enforcement::run),
    ("evolution", evolution::run),
    ("fields", fields::run),
    ("freshness", freshness::run),
    ("gateway", requests::gateway),
    ("names", names::run),
    ("patterns", patterns::run),
    ("publication", publication::run),
    ("request_binary", requests::binary),
    ("request_json", requests::json),
    ("rollout", rollout::run),
    ("values", values::run),
];

/// The trace that a world makes of some input.
pub fn explore(world: World, input: &[u8]) -> Session {
    let mut session = Session::default();
    world(&mut Choices::new(input), &mut session);
    session
}

const NAMES: &[&str] = &[
    "",
    "companies/A/teams/B/widgets/w1",
    "companies/A/teams/B/widgets",
    "companies/A/teams/B",
    "companies/A/teams",
    "companies/A",
    "companies/A/teams/B2",
    "companies/A/teams/B/widgets/w2",
    "companies",
    "other/x",
];

fn name(choices: &mut Choices<'_>) -> Name {
    let path = choices.pick(NAMES);
    if path.is_empty() {
        Name::root()
    } else {
        Name::parse(path).expect("listed names are valid")
    }
}

fn text(choices: &mut Choices<'_>, usual: &[&str]) -> String {
    if choices.rarely(24) {
        String::from_utf8_lossy(choices.bytes(12)).into_owned()
    } else {
        choices.usually(usual).into()
    }
}

fn scope(choices: &mut Choices<'_>) -> Scope {
    match choices.below(4) {
        0 | 1 => Scope::Resource(name(choices)),
        2 => Scope::Collection(name(choices)),
        _ => Scope::Root,
    }
}

const PROFILES: &[Profile] = &[Profile::ScopedClaims, Profile::GrantShaped];
/// The one deadline that decides expiry, and its neighbours.
const TIMES: &[(i64, u32)] = &[
    (100, 0),
    (50, 0),
    (99, 999_999_999),
    (100, 1),
    (200, 0),
    (-62_135_596_800, 0),
    (253_402_300_799, 999_999_999),
];

fn time(choices: &mut Choices<'_>) -> Timestamp {
    let (seconds, nanos) = choices.pick(TIMES);
    Timestamp::new(seconds, nanos).expect("listed times are valid")
}

fn option(value: Option<&str>) -> Val {
    match value {
        Some(value) => con("some", [string(value)]),
        None => con("none", []),
    }
}

fn deadline(seconds: i64) -> Timestamp {
    Timestamp::new(seconds, 0).expect("a small time is valid")
}

/// The clock of a client: early, unless the deadline itself is at issue.
fn now(choices: &mut Choices<'_>) -> Timestamp {
    if choices.rarely(4) {
        time(choices)
    } else {
        deadline(50)
    }
}

const KEYS: &[&str] = &[
    "widgets.get",
    "widgets.list",
    "widgets.nope",
    "",
    "Widgets.get",
];

/// A reply for the widgets fixture. Most parts are usual, so that a wrong
/// one is reached often enough to matter alone.
fn response(
    choices: &mut Choices<'_>,
    service: &str,
    profile: Profile,
    anchors: &[Name],
) -> Response {
    let key_sets = 1 + choices.below(3);
    Response {
        stamp: Stamp {
            service: text(choices, &[service, "other.example", ""]),
            descriptor_etag: text(choices, &["e1", "e2", ""]),
            subject: text(choices, &["alice", "bob", ""]),
            token: if choices.rarely(20) {
                String::new()
            } else {
                choices.pick(&["t1", "t2", "t3"]).into()
            },
            expires: if choices.rarely(20) {
                time(choices)
            } else {
                choices.pick(&[deadline(100), deadline(200)])
            },
        },
        profile: if choices.rarely(20) {
            choices.pick(PROFILES)
        } else {
            profile
        },
        key_sets: (0..key_sets)
            .map(|index| KeySet {
                id: if choices.rarely(24) {
                    choices.pick(&[0, -1, 1, i32::MAX])
                } else {
                    index as i32 + 1
                },
                keys: match choices.below(6) {
                    0..3 => vec![KEYS[0].into()],
                    3 => vec![KEYS[0].into(), KEYS[1].into()],
                    // The last two are not keys, which refuses the whole reply.
                    _ if choices.rarely(6) => choices.list(3, |choices| choices.pick(KEYS).into()),
                    _ => vec![choices.pick(&KEYS[..3]).into()],
                },
            })
            .collect(),
        contexts: {
            let mut contexts: Vec<_> = anchors
                .iter()
                .map(|anchor| {
                    let anchor = if choices.rarely(20) {
                        name(choices)
                    } else {
                        anchor.clone()
                    };
                    context(choices, anchor)
                })
                .collect();
            if choices.rarely(20) {
                let anchor = name(choices);
                let mut extra = context(choices, anchor);
                if choices.rarely(2)
                    && let Some(first) = contexts.first()
                {
                    extra.requested_anchors.clone_from(&first.requested_anchors);
                }
                contexts.push(extra);
            }
            if choices.rarely(20) {
                contexts.pop();
            }
            contexts
        },
        discarded: if choices.rarely(24) {
            choices.below(3)
        } else {
            0
        },
    }
}

fn context(choices: &mut Choices<'_>, anchor: Name) -> Context {
    Context {
        requested_anchors: if choices.rarely(20) {
            choices.list(2, name)
        } else {
            vec![anchor.clone()]
        },
        claims: choices.list(3, |choices| Group {
            scope: if choices.rarely(3) {
                scope(choices)
            } else if anchor.is_root() {
                Scope::Root
            } else {
                Scope::Resource(anchor.clone())
            },
            key_set: if choices.rarely(8) {
                choices.pick(&[2, 3, 0])
            } else {
                1
            },
            kind: choices.pick(&[Kind::Allow, Kind::Allow, Kind::Deny, Kind::Conditional]),
            holes: if choices.rarely(3) {
                choices.list(2, scope)
            } else {
                Vec::new()
            },
        }),
        descendants_omitted: choices.rarely(4),
        anchor,
    }
}
