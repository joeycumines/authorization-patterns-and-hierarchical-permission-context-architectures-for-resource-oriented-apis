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
/// service root. This type cannot attest visibility.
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
        match entry {
            Alias::Resolved {
                supplied,
                target,
                visibility,
            } if matches(supplied, written, &state.segments) => {
                state.indirect = true;
                if *visibility == Visibility::Hidden {
                    state.visible = false;
                }
                state.segments = target.segments().to_vec();
                return;
            }
            Alias::Missing { supplied } if matches(supplied, written, &state.segments) => {
                state.indirect = true;
                state.missing.push(state.segments.len() - 1);
                return;
            }
            _ => {}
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
    };
    let mut written = Vec::new();
    let mut i = 0;
    while i < supplied.len() {
        written.push(supplied[i].clone());
        state.segments.push(supplied[i].clone());
        match aliases {
            Aliases::Verified(entries) if state.missing.is_empty() => {
                verified(entries, &written, &mut state)
            }
            Aliases::Advisory(hints) if !state.unknown => advisory(hints, &written, &mut state),
            _ => {}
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
