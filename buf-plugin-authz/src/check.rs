//! The rules. Each one says which declarations break it, and where.

use crate::image::{Api, Image, Location, service_of};
use authz::descriptor::{Idempotency, MethodEffect, ModuleRpc};

/// What `options` in buf.yaml sets for the plugin.
pub struct Options {
    /// The protobuf package that declares the authorization options.
    pub package: String,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            package: "authz.v1".to_owned(),
        }
    }
}

pub struct Rule {
    pub id: &'static str,
    /// Whether it compares two images. A lint rule looks at one.
    pub breaking: bool,
    pub purpose: &'static str,
    find: fn(&Image, &Image, &mut Vec<Finding>),
}

pub const VALID: &Rule = &Rule {
    id: "AUTHZ_VALID",
    breaking: false,
    purpose: "Checks that authorization declarations are complete and can be interpreted.",
    find: find_invalid,
};

pub const RULES: &[&Rule] = &[
    VALID,
    &Rule {
        id: "AUTHZ_STAYS_VALID",
        breaking: true,
        purpose: "Checks that authorization declarations can still be interpreted.",
        find: find_faults,
    },
    &Rule {
        id: "AUTHZ_RPC_NO_DELETE",
        breaking: true,
        purpose: "Checks that RPCs with an authorization declaration keep one and stay served.",
        find: find_removed,
    },
    &Rule {
        id: "AUTHZ_RPC_SAME_EFFECT",
        breaking: true,
        purpose: "Checks that RPCs keep their effect, such as READ_ONLY.",
        find: find_effects,
    },
    &Rule {
        id: "AUTHZ_RPC_SAME_IDEMPOTENCY_LEVEL",
        breaking: true,
        purpose: "Checks that RPCs keep their idempotency level, or gain one that their effect allows.",
        find: find_idempotency,
    },
];

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    /// Where it is now.
    pub now: Option<Location>,
    /// Where it was in the image that this one is compared with.
    pub before: Option<Location>,
    pub message: String,
}

/// What breaks one rule, in a fixed order.
pub fn run(rule: &Rule, now: &Image, before: &Image) -> Vec<Finding> {
    let mut found = Vec::new();
    (rule.find)(now, before, &mut found);
    found.sort();
    found.dedup();
    found
}

fn find_invalid(now: &Image, before: &Image, found: &mut Vec<Finding>) {
    find_faults(now, before, found);
    for place in &now.orphans {
        // 6 is `FileDescriptorProto.service`.
        let message = if place.path.first() == Some(&6) {
            "This authorization declaration has no effect, because its service has no service option for authorization."
        } else {
            "This field guard has no effect, because no service has a service option for authorization."
        };
        found.push(Finding {
            now: now.locate(place),
            before: None,
            message: message.to_owned(),
        });
    }
}

fn find_faults(now: &Image, _: &Image, found: &mut Vec<Finding>) {
    for fault in &now.faults {
        found.push(Finding {
            now: now.locate(&fault.place),
            before: None,
            message: format!("Cannot read authorization declarations: {}.", fault.error),
        });
    }
    for api in &now.apis {
        let Err(faults) = &api.catalog else { continue };
        for fault in faults {
            found.push(Finding {
                now: now
                    .locate(&fault.place)
                    .or_else(|| now.locate_service(&api.services[0])),
                before: None,
                message: format!("Invalid authorization declaration: {}.", fault.error),
            });
        }
    }
}

/// What became of an API.
fn successors<'a>(now: &'a Image, api: &Api) -> Vec<&'a Api> {
    let apis = now.apis.iter();
    apis.filter(|new| new.shares_a_service(api)).collect()
}

/// The RPC, if a service of the API has it, or else that service, or one that
/// is left of the API. An import has no better place.
fn locate_rpc(image: &Image, rpc: &str, api: &Api) -> Option<Location> {
    let own = api.services.iter().find(|name| *name == service_of(rpc));
    match image.rpc(rpc) {
        Some(known) if own.is_some() => image.locate(&known.place),
        _ => own
            .into_iter()
            .chain(&api.services)
            .find_map(|name| image.locate_service(name)),
    }
}

fn find_removed(now: &Image, before: &Image, found: &mut Vec<Finding>) {
    if !now.faults.is_empty() {
        return;
    }
    for api in &before.apis {
        let successors = successors(now, api);
        // What an API without an interpretation declares is not known.
        if successors.iter().any(|new| new.catalog.is_err()) {
            continue;
        }
        for method in api.checked() {
            let rpc = method.rpc();
            if successors.iter().any(|new| new.declared(rpc).is_some()) {
                continue;
            }
            let was = locate_rpc(before, rpc, api);
            let file = was.as_ref().map_or("", |was| was.file.as_str());
            let what = if !api.is_local(rpc) {
                "is no longer served by this API"
            } else if now.rpc(rpc).is_none() {
                "was deleted"
            } else {
                "no longer declares its authorization"
            };
            found.push(Finding {
                now: locate_rpc(now, rpc, api).or_else(|| now.locate_file(file)),
                before: was,
                message: format!("RPC \"{rpc}\" {what}."),
            });
        }
    }
}

fn find_effects(now: &Image, before: &Image, found: &mut Vec<Finding>) {
    for api in &before.apis {
        for old in api.checked() {
            let rpc = old.rpc();
            for successor in successors(now, api) {
                let Some(new) = successor.declared(rpc) else {
                    continue;
                };
                if new.effect() == old.effect() {
                    continue;
                }
                let (from, to) = (effect(old.effect()), effect(new.effect()));
                found.push(Finding {
                    now: locate_rpc(now, rpc, successor),
                    before: locate_rpc(before, rpc, api),
                    message: format!("RPC \"{rpc}\" changed its effect from {from} to {to}."),
                });
            }
        }
    }
}

pub fn effect(effect: MethodEffect) -> &'static str {
    match effect {
        MethodEffect::ReadOnly => "READ_ONLY",
        MethodEffect::Mutating => "MUTATING",
        MethodEffect::Destructive => "DESTRUCTIVE",
        MethodEffect::Unknown => "UNKNOWN",
    }
}

fn level(level: Idempotency) -> String {
    match level {
        Idempotency::Unknown => "IDEMPOTENCY_UNKNOWN".to_owned(),
        Idempotency::NoSideEffects => "NO_SIDE_EFFECTS".to_owned(),
        Idempotency::Idempotent => "IDEMPOTENT".to_owned(),
        Idempotency::Other(number) => number.to_string(),
    }
}

/// Another API can import the RPC. What that says counts only if the RPC has no
/// declaration of its own.
fn effect_of(image: &Image, rpc: &str) -> Option<MethodEffect> {
    let owners = image.apis.iter().filter(|api| api.is_local(rpc));
    let mut declared = owners
        .chain(&image.apis)
        .filter_map(|api| api.declared(rpc));
    declared.next().map(|method| method.effect())
}

/// Whether a released RPC can go from one level to another. It can promise
/// more, as long as its effect was known all along and allows the promise.
/// Without a declaration there is nothing to judge that by.
fn allows(before: Idempotency, after: Idempotency, effects: [Option<MethodEffect>; 2]) -> bool {
    if before == after {
        return true;
    }
    let (Some(old), Some(new)) = (effects[0], effects[1]) else {
        return false;
    };
    match (before, after) {
        (Idempotency::Unknown, Idempotency::Idempotent) => old == new,
        (Idempotency::Unknown | Idempotency::Idempotent, Idempotency::NoSideEffects) => {
            old == MethodEffect::ReadOnly && new == MethodEffect::ReadOnly
        }
        _ => false,
    }
}

fn find_idempotency(now: &Image, before: &Image, found: &mut Vec<Finding>) {
    for old in &before.rpcs {
        let Some(new) = now.rpc(&old.rpc) else {
            continue;
        };
        let effects = [effect_of(before, &old.rpc), effect_of(now, &old.rpc)];
        if allows(old.idempotency, new.idempotency, effects) {
            continue;
        }
        let option = |image: &Image, rpc: &ModuleRpc| {
            let mut place = rpc.place.clone();
            // The service and the RPC.
            place.path.truncate(4);
            if rpc.idempotency != Idempotency::Unknown {
                // `MethodDescriptorProto.options.idempotency_level`.
                place.path.extend([4, 34]);
            }
            image.locate(&place)
        };
        let (from, to) = (level(old.idempotency), level(new.idempotency));
        found.push(Finding {
            now: option(now, new),
            before: option(before, old),
            message: format!(
                "RPC \"{}\" changed its idempotency level from {from} to {to}.",
                old.rpc
            ),
        });
    }
}
