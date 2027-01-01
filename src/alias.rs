//! Shared symbolic-alias resolution for enforcement, projection and advice
//! (§3.4). Unknown and hidden resolutions are distinct from malformed ones.

use crate::Name;
use crate::descriptor::Catalog;
use alloc::string::String;
use alloc::vec::Vec;

/// What the server knows at the policy snapshot about one alias prefix.
/// Only the first two cases permit disclosure of the resolved anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    OwnResource,
    Readable,
    Hidden,
}

/// Trusted server observation. A missing prefix has no visibility evidence.
/// Resolve every prefix in the same transaction as the protected operation.
/// List every indirect prefix of a name, also one below a prefix that is
/// missing. Give that one as the caller wrote it, as missing too. Otherwise
/// a refusal can show which prefix was found.
///
/// Prefixes are resolved from the outside in. An entry applies to a prefix
/// that is `supplied` as the caller wrote it, or as it reads once the
/// prefixes above it are resolved. A target is canonical: no entry is applied
/// to it. Entries that apply to no name in the request have no effect.
///
/// A list with one `supplied` prefix twice, an empty one, or a target that is
/// not a resource of the catalog is a server fault. Two entries can still
/// apply to one prefix, one in each spelling. The first in the list counts,
/// so give both the same outcome.
#[derive(Clone)]
pub enum Alias {
    Resolved {
        supplied: Name,
        target: Name,
        visibility: Visibility,
    },
    Missing {
        supplied: Name,
    },
}

/// Client knowledge for this offer only. Never reuse a floating alias
/// after its target may have moved. Each supplied prefix must occur only
/// once, and a resolved target must be a resource, not a collection or the
/// service root. This type cannot attest visibility, so no server takes it:
/// ```compile_fail,E0308
/// use authz::{client::AliasHint, request::Call, server::Pin};
/// fn decide(pin: &Pin<'_>, call: Call<'_>, hints: &[AliasHint]) {
///     let _ = pin.authorize_with_aliases(call, hints);
/// }
/// ```
pub enum AliasHint {
    /// Known canonical target in the current session.
    Resolved { supplied: Name, target: Name },
    /// Only the final ID can vary. Check every sibling in this collection.
    InPlace(Name),
    /// The target may change collection, parent or depth.
    Unknown(Name),
}

#[derive(Clone, Copy)]
pub(crate) enum Aliases<'a> {
    Verified(&'a [Alias]),
    Advisory(&'a [AliasHint]),
}

impl<'a> Aliases<'a> {
    pub(crate) fn is_empty(self) -> bool {
        match self {
            Self::Verified(entries) => entries.is_empty(),
            Self::Advisory(entries) => entries.is_empty(),
        }
    }

    fn entry(self, index: usize) -> (&'a Name, Option<&'a Name>) {
        match self {
            Self::Verified(entries) => match &entries[index] {
                Alias::Resolved {
                    supplied, target, ..
                } => (supplied, Some(target)),
                Alias::Missing { supplied } => (supplied, None),
            },
            Self::Advisory(hints) => match &hints[index] {
                AliasHint::Resolved { supplied, target } => (supplied, Some(target)),
                AliasHint::InPlace(name) | AliasHint::Unknown(name) => (name, None),
            },
        }
    }

    fn repeated(self, at: usize, supplied: &Name) -> bool {
        let mut i = 0;
        while i < at {
            if self.entry(i).0 == supplied {
                return true;
            }
            i += 1;
        }
        false
    }

    // Validate prefixes before substitution. An invalid target such as
    // the root can otherwise disappear into a perfectly valid child name.
    pub(crate) fn valid_for_catalog(self, catalog: &Catalog) -> bool {
        let count = match self {
            Self::Verified(entries) => entries.len(),
            Self::Advisory(hints) => hints.len(),
        };
        let mut i = 0;
        while i < count {
            let (supplied, target) = self.entry(i);
            if supplied.is_root() || self.repeated(i, supplied) {
                return false;
            }
            if let Some(resource) = target {
                if !catalog.is_resource(resource) {
                    return false;
                }
            }
            i += 1;
        }
        true
    }
}

/// A supplied name after its indirect prefixes are resolved.
pub(crate) struct Resolution {
    pub segments: Vec<String>,
    /// At least one prefix was indirect.
    pub indirect: bool,
    /// The caller may see every resource a prefix resolved to.
    pub visible: bool,
    /// A lookup miss, or an open ID in an advisory range.
    pub missing: Vec<usize>,
    /// No defensible range, even for the derived parent.
    pub unknown: bool,
    /// The name as the caller may know it. A prefix that found nothing, or
    /// whose target the caller may not see, stays as written.
    pub known: Vec<String>,
    /// Where `known` has such a prefix. Its ID could be any.
    pub open: Vec<usize>,
}

fn names_segments(name: &Name, segments: &[String]) -> bool {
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

fn matches(supplied: &Name, written: &[String], canonical: &[String]) -> bool {
    names_segments(supplied, written) || names_segments(supplied, canonical)
}

fn verified(aliases: &[Alias], written: &[String], state: &mut Resolution) {
    for entry in aliases {
        let supplied = match entry {
            Alias::Resolved { supplied, .. } | Alias::Missing { supplied } => supplied,
        };
        if matches(supplied, written, &state.segments) {
            state.indirect = true;
            follow(entry, state);
            return;
        }
    }
}

/// Replace the prefix read so far with what it resolved to.
fn follow(entry: &Alias, state: &mut Resolution) {
    let last = state.known.len() - 1;
    match entry {
        Alias::Resolved {
            target, visibility, ..
        } => {
            let hidden = *visibility == Visibility::Hidden;
            if hidden || !state.open.is_empty() {
                state.open.push(last);
            } else {
                state.known = target.segments().to_vec();
            }
            if state.missing.is_empty() {
                state.visible = state.visible && !hidden;
                state.segments = target.segments().to_vec();
            }
        }
        Alias::Missing { .. } => {
            state.open.push(last);
            if state.missing.is_empty() {
                state.missing.push(last);
            }
        }
    }
}

fn advisory(hints: &[AliasHint], written: &[String], state: &mut Resolution) {
    for hint in hints {
        match hint {
            AliasHint::Resolved { supplied, target }
                if matches(supplied, written, &state.segments) =>
            {
                state.segments = target.segments().to_vec();
                state.missing = Vec::new();
            }
            AliasHint::InPlace(name) if matches(name, written, &state.segments) => {
                state.missing.push(state.segments.len() - 1);
            }
            AliasHint::Unknown(name) if matches(name, written, &state.segments) => {
                state.unknown = true
            }
            _ => continue,
        }
        state.indirect = true;
        return;
    }
}

/// Resolve indirect prefixes from the outside in (§3.4). A prefix may be
/// listed as the caller wrote it or under its resolved parent. Segments after
/// one that resolves to nothing stay as written.
pub(crate) fn resolve(aliases: Aliases<'_>, supplied: &[String]) -> Resolution {
    let mut state = Resolution {
        segments: Vec::new(),
        indirect: false,
        visible: true,
        missing: Vec::new(),
        unknown: false,
        known: Vec::new(),
        open: Vec::new(),
    };
    let mut written = Vec::new();
    let mut i = 0;
    while i < supplied.len() {
        written.push(supplied[i].clone());
        state.segments.push(supplied[i].clone());
        state.known.push(supplied[i].clone());
        match aliases {
            Aliases::Verified(entries) => verified(entries, &written, &mut state),
            Aliases::Advisory(hints) => advisory(hints, &written, &mut state),
        }
        i += 1;
    }
    state
}

/// Rebuild the spelling of a name or wildcard from its segments.
pub(crate) fn join(segments: &[String]) -> String {
    let mut joined = String::new();
    let mut first = true;
    for segment in segments {
        if !first {
            joined.push_str("/");
        }
        joined.push_str(segment);
        first = false;
    }
    joined
}

pub(crate) fn valid_canonical(catalog: &Catalog, name: &Name) -> bool {
    name.is_root() || catalog.is_resource(name)
}
