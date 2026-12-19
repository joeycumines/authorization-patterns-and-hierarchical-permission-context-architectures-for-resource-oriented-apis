//! Name geometry shared by registration, projection, lookup and client advice.

use crate::{Name, Text};

#[derive(Clone)]
pub enum Atom {
    Literal(Text),
    Id(Text),
}

/// A descriptor pattern, or its restriction to a request's fixed segments.
/// A variable's spelling is retained for the wildcard declaration check.
#[derive(Clone)]
pub struct Pattern {
    pub atoms: Vec<Atom>,
}

impl Pattern {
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

/// Scope minus holes. A client never turns the absence of a claim into DENY.
#[derive(Clone)]
pub struct Region {
    pub scope: Name,
    pub holes: Vec<Name>,
}

impl Region {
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
