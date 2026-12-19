//! Shared symbolic-alias resolution for enforcement, projection and advice
//! (§3.4). Unknown and hidden resolutions are distinct from malformed ones.

use crate::descriptor::Catalog;
use crate::{Name, Text};

/// One recognized indirect prefix. `resolved: None` means the alias did not
/// resolve (for example a floating alias whose row is absent); projection
/// omits such an anchor. A resolved non-resource canonical name is malformed
/// and fails closed.
pub struct Alias {
    pub supplied: Name,
    pub resolved: Option<Name>,
    pub own_resource: bool,
    pub readable_now: bool,
}

/// A supplied name after its indirect prefixes are resolved.
pub(crate) struct Resolution {
    pub segments: Vec<Text>,
    /// At least one prefix was indirect.
    pub indirect: bool,
    /// The caller may see every resource a prefix resolved to.
    pub visible: bool,
    /// The segment whose prefix resolved to nothing.
    pub missing: Option<usize>,
}

fn names_segments(name: &Name, segments: &[Text]) -> bool {
    let own = name.segments();
    if own.len() != segments.len() {
        return false;
    }
    let mut i = 0;
    while i < own.len() {
        if own[i] != segments[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn find<'a>(aliases: &'a [Alias], written: &[Text], canonical: &[Text]) -> Option<&'a Alias> {
    for alias in aliases {
        if names_segments(&alias.supplied, written) || names_segments(&alias.supplied, canonical) {
            return Some(alias);
        }
    }
    None
}

fn copy_segments(segments: &[Text]) -> Vec<Text> {
    let mut copy = Vec::new();
    for segment in segments {
        copy.push(segment.clone());
    }
    copy
}

fn step(aliases: &[Alias], written: &[Text], state: &mut Resolution) {
    let Some(found) = find(aliases, written, &state.segments) else {
        return;
    };
    state.indirect = true;
    if !found.own_resource && !found.readable_now {
        state.visible = false;
    }
    match &found.resolved {
        Some(target) => state.segments = copy_segments(target.segments()),
        None => state.missing = Some(0),
    }
}

/// Resolve indirect prefixes from the outside in (§3.4). A prefix may be
/// listed as the caller wrote it or under its resolved parent. Segments after
/// one that resolves to nothing stay as written.
pub(crate) fn resolve(aliases: &[Alias], supplied: &[Text]) -> Resolution {
    let mut state = Resolution {
        segments: Vec::new(),
        indirect: false,
        visible: true,
        missing: None,
    };
    let mut written = Vec::new();
    let mut i = 0;
    while i < supplied.len() {
        written.push(supplied[i].clone());
        state.segments.push(supplied[i].clone());
        if state.missing.is_none() {
            step(aliases, &written, &mut state);
            if state.missing.is_some() {
                state.missing = Some(state.segments.len() - 1);
            }
        }
        i += 1;
    }
    state
}

/// Rebuild the spelling of a name or wildcard from its segments.
pub(crate) fn join(segments: &[Text]) -> Text {
    let mut joined = Text::from("");
    let mut i = 0;
    while i < segments.len() {
        joined = if i == 0 {
            segments[i].clone()
        } else {
            joined.join("/", &segments[i])
        };
        i += 1;
    }
    joined
}

pub(crate) fn valid_canonical(catalog: &Catalog, name: &Name) -> bool {
    name.is_root() || catalog.is_resource(name)
}

pub(crate) fn valid_for_catalog(catalog: &Catalog, aliases: &[Alias]) -> bool {
    let mut i = 0;
    while i < aliases.len() {
        if let Some(resolved) = &aliases[i].resolved {
            if !valid_canonical(catalog, resolved) {
                return false;
            }
        }
        i += 1;
    }
    true
}
