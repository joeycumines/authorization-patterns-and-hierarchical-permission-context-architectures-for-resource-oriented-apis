//! Name geometry shared by registration, projection, lookup and client advice.

use crate::Name;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

pub(crate) fn in_domain(patterns: &[Pattern], name: &Name) -> bool {
    for pattern in patterns {
        if pattern.matches(name) {
            return true;
        }
    }
    false
}

/// A single segment of a resource pattern or a partially bound request.
#[derive(Clone)]
pub enum Atom {
    /// A collection, singleton, or fixed segment of a request.
    Literal(String),
    /// An ID variable, without its surrounding braces.
    Id(String),
}

/// A descriptor pattern, or its restriction to a request's fixed segments.
/// A variable's spelling is retained for the wildcard declaration check.
#[derive(Clone)]
pub struct Pattern {
    pub(crate) atoms: Vec<Atom>,
}

/// Why a descriptor pattern cannot be used as a resource domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PatternError {
    /// A collection literal or whole-segment `{id}` is missing or malformed.
    InvalidSegment,
    /// A variable is used at two different depths.
    RepeatedVariable,
    /// No possible resource fits the name length or depth limit.
    TooLong,
}

impl fmt::Display for PatternError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidSegment => "expected alternating literals and {id} segments",
            Self::RepeatedVariable => "duplicate pattern variable",
            Self::TooLong => "pattern exceeds the resource name limits",
        })
    }
}

impl core::error::Error for PatternError {}

fn token(segment: &str) -> bool {
    if !crate::name::valid_segment(segment.as_bytes()) {
        return false;
    }
    for &b in segment.as_bytes() {
        if matches!(b, b'{' | b'}' | b'*') {
            return false;
        }
    }
    true
}

fn variable(segment: &str) -> Result<&str, PatternError> {
    let bytes = segment.as_bytes();
    if bytes.len() < 3 || bytes[0] != b'{' || bytes[bytes.len() - 1] != b'}' {
        return Err(PatternError::InvalidSegment);
    }
    let (_, rest) = segment.split_at(1);
    let (name, _) = rest.split_at(rest.len() - 1);
    if token(name) {
        Ok(name)
    } else {
        Err(PatternError::InvalidSegment)
    }
}

impl core::str::FromStr for Pattern {
    type Err = PatternError;

    fn from_str(s: &str) -> Result<Self, PatternError> {
        Self::parse(s)
    }
}

impl Pattern {
    /// Parse an AIP resource pattern, including a trailing singleton literal.
    ///
    /// ```
    /// use authz::{Name, Pattern};
    /// let settings = Pattern::parse("teams/{team}/settings")?;
    /// assert!(settings.matches(&Name::parse("teams/blue/settings")?));
    /// assert!(Pattern::parse("teams/blue/settings").is_err());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn parse(pattern: &str) -> Result<Self, PatternError> {
        let mut result = Self { atoms: Vec::new() };
        let mut size = 0;
        for segment in crate::name::parts(pattern).iter() {
            let index = result.atoms.len();
            if index == 256 {
                return Err(PatternError::TooLong);
            }
            if index != 0 {
                size += 1;
            }
            let atom = if index % 2 == 0 {
                if !token(segment) {
                    return Err(PatternError::InvalidSegment);
                }
                size += segment.len();
                Atom::Literal(segment.clone())
            } else {
                let name = variable(segment)?;
                if result.declares(name) {
                    return Err(PatternError::RepeatedVariable);
                }
                // Count the shortest ID, not the length of its placeholder.
                size += 1;
                Atom::Id(String::from(name))
            };
            if size > 65_536 {
                return Err(PatternError::TooLong);
            }
            result.atoms.push(atom);
        }
        Ok(result)
    }

    /// The segments in order. A root binding has no segments.
    pub fn atoms(&self) -> &[Atom] {
        &self.atoms
    }

    pub(crate) fn declares(&self, variable: &str) -> bool {
        for atom in self.atoms.iter() {
            if let Atom::Id(id) = atom
                && id == variable
            {
                return true;
            }
        }
        false
    }

    /// An ordinary child adds a collection and its ID, a singleton only a
    /// literal. Depth still decides when a request has fixed some of the IDs.
    pub(crate) fn parent(&self) -> Self {
        let mut atoms = self.atoms.clone();
        let singleton = atoms.len() % 2 == 1;
        atoms.pop();
        if !singleton {
            atoms.pop();
        }
        Self { atoms }
    }

    /// The pattern that only this name matches.
    pub(crate) fn exactly(name: &Name) -> Self {
        let mut atoms = Vec::new();
        for segment in name.segments() {
            atoms.push(Atom::Literal(segment.clone()));
        }
        Self { atoms }
    }

    /// How many leading segments are the same in every matching name.
    pub(crate) fn fixed(&self) -> usize {
        let mut i = 0;
        while i < self.atoms.len() {
            if let Atom::Id(_) = self.atoms[i] {
                return i;
            }
            i += 1;
        }
        i
    }

    /// Every matching name is at or below `scope`. An open ID in
    /// the prefix cannot be covered by one concrete grant site.
    pub(crate) fn covered_by(&self, scope: &Name) -> bool {
        if !self.reaches(scope) {
            return false;
        }
        let mut i = 0;
        while i < scope.segments().len() {
            if let Atom::Id(_) = self.atoms[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Can this pattern name anything at or below `scope`?
    pub fn reaches(&self, scope: &Name) -> bool {
        if self.atoms.len() < scope.segments().len() {
            return false;
        }
        let mut i = 0;
        for segment in scope.segments() {
            if let Atom::Literal(value) = &self.atoms[i] {
                if *segment != *value {
                    return false;
                }
            }
            i += 1;
        }
        true
    }

    /// Whether `name` belongs to this domain, not just one of its prefixes.
    pub fn matches(&self, name: &Name) -> bool {
        self.atoms.len() == name.segments().len() && self.reaches(name)
    }

    /// Identifiers are independent. Two variables with different names
    /// still accept the same identifiers.
    pub fn overlaps(&self, other: &Pattern) -> bool {
        if self.atoms.len() != other.atoms.len() {
            return false;
        }
        let mut i = 0;
        for atom in self.atoms.iter() {
            if let (Atom::Literal(a), Atom::Literal(b)) = (atom, &other.atoms[i]) {
                if *a != *b {
                    return false;
                }
            }
            i += 1;
        }
        true
    }
}

pub(crate) fn parents(patterns: &[Pattern]) -> Vec<Pattern> {
    let mut out = Vec::new();
    for pattern in patterns {
        let parent = pattern.parent();
        if !overlaps_any(&out, &parent) {
            out.push(parent);
        }
    }
    out
}

pub(crate) fn overlaps_any(patterns: &[Pattern], candidate: &Pattern) -> bool {
    for pattern in patterns {
        if pattern.overlaps(candidate) {
            return true;
        }
    }
    false
}

/// Scope minus holes. A client never turns the absence of a claim into DENY.
#[derive(Clone)]
pub struct Region {
    pub(crate) scope: Name,
    pub(crate) holes: Vec<Name>,
}

impl Region {
    /// Form a region. Reject holes that are not strict descendants rather
    /// than silently discarding an exclusion.
    pub fn new(scope: Name, holes: Vec<Name>) -> Result<Self, RegionError> {
        for hole in holes.iter() {
            if !scope.covers(hole) || scope == *hole {
                return Err(RegionError::InvalidHole);
            }
        }
        Ok(Self { scope, holes })
    }

    /// The root of this region.
    pub fn scope(&self) -> &Name {
        &self.scope
    }

    /// Excluded subtrees.
    pub fn holes(&self) -> &[Name] {
        &self.holes
    }

    /// Does the name fall inside the region and outside every hole?
    pub fn covers(&self, name: &Name) -> bool {
        if !self.scope.covers(name) {
            return false;
        }
        for hole in self.holes.iter() {
            if hole.covers(name) {
                return false;
            }
        }
        true
    }

    /// Under a fixed prefix, a finite set of holes cannot exhaust an open
    /// identifier. Only a hole ending before the next variable can do so.
    pub fn intersects(&self, pattern: &Pattern) -> bool {
        if !pattern.reaches(&self.scope) {
            return false;
        }
        let mut fixed = self.scope.segments().len();
        while fixed < pattern.atoms.len() {
            if let Atom::Id(_) = pattern.atoms[fixed] {
                break;
            }
            fixed += 1;
        }
        for hole in self.holes.iter() {
            if hole.segments().len() <= fixed
                && (hole.covers(&self.scope) || self.scope.covers(hole))
                && pattern.reaches(hole)
            {
                return false;
            }
        }
        true
    }
}

/// A region that cannot express the requested exclusions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum RegionError {
    /// A hole must name a strict descendant of the scope.
    InvalidHole,
}

impl fmt::Display for RegionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("region holes must be strict descendants of the scope")
    }
}

impl core::error::Error for RegionError {}
