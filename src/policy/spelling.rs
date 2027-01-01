//! Spells what a session adds to the stored policy (§3.8). No two sessions
//! share a spelling: a list follows its length, and so does every text.

use super::{Action, Ceiling, Effect, Grant, ResourceType, ScopedCeiling, Selection, Selector};
use crate::descriptor::AccessClass;
use crate::freshness::push_number;
use alloc::string::String;

fn count(out: &mut String, number: usize) {
    push_number(out, number as u64);
    out.push_str(":");
}

pub(crate) fn text(out: &mut String, text: &str) {
    count(out, text.len());
    out.push_str(text);
}

fn flag(out: &mut String, flag: bool) {
    out.push_str(if flag { "+" } else { "-" });
}

fn class(out: &mut String, class: AccessClass) {
    out.push_str(match class {
        AccessClass::Read => "r",
        AccessClass::Create => "c",
        AccessClass::Update => "u",
        AccessClass::Delete => "d",
        AccessClass::Admin => "a",
        AccessClass::Execute => "x",
    });
}

fn resource(out: &mut String, resource: &ResourceType) {
    match resource {
        ResourceType::Any => out.push_str("*"),
        ResourceType::Exact(name) => text(out, name),
    }
}

pub(crate) fn ceiling(out: &mut String, ceiling: &Ceiling) {
    match ceiling {
        Ceiling::Unrestricted => flag(out, false),
        Ceiling::Restricted(limits) => {
            flag(out, true);
            count(out, limits.len());
            for limit in limits.iter() {
                resource(out, &limit.resource);
                class(out, limit.class);
            }
        }
    }
}

pub(crate) fn sites(out: &mut String, sites: &[ScopedCeiling]) {
    count(out, sites.len());
    for site in sites {
        text(out, site.scope.as_str());
        ceiling(out, &site.ceiling);
    }
}

fn selector(out: &mut String, selector: &Selector) {
    resource(out, &selector.resource);
    match &selector.action {
        Action::Class(named) => {
            flag(out, false);
            class(out, *named);
        }
        Action::Operation(name) => {
            flag(out, true);
            text(out, name);
        }
    }
}

fn selection(out: &mut String, selection: &Selection) {
    match selection {
        Selection::Roles(roles) => {
            flag(out, false);
            count(out, roles.len());
            for role in roles.iter() {
                text(out, role);
            }
        }
        Selection::Selectors(selectors) => {
            flag(out, true);
            count(out, selectors.len());
            for listed in selectors.iter() {
                selector(out, listed);
            }
        }
    }
}

fn grant(out: &mut String, grant: &Grant) {
    text(out, grant.scope.as_str());
    selection(out, &grant.selection);
    flag(out, grant.effect == Effect::Forbid);
    ceiling(out, &grant.ceiling);
    flag(out, grant.predicate.is_some());
    if let Some(predicate) = &grant.predicate {
        text(out, predicate);
    }
    flag(out, grant.may_error);
    flag(out, grant.private);
}

pub(crate) fn grants(out: &mut String, grants: &[Grant]) {
    count(out, grants.len());
    for listed in grants {
        grant(out, listed);
    }
}
