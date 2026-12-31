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

    /// The pattern as a descriptor writes it. That of the service root is empty.
    pub(crate) fn spelling(&self) -> String {
        let mut text = String::new();
        let mut i = 0;
        while i < self.atoms.len() {
            if i > 0 {
                text.push_str("/");
            }
            match &self.atoms[i] {
                Atom::Literal(segment) => text.push_str(segment),
                Atom::Id(variable) => {
                    text.push_str("{");
                    text.push_str(variable);
                    text.push_str("}");
                }
            }
            i += 1;
        }
        text
    }

    /// The segments in order. A root binding has no segments.
    pub fn atoms(&self) -> &[Atom] {
        &self.atoms
    }

    /// Whether two patterns are written alike, down to their variables.
    pub(crate) fn is_same(&self, other: &Pattern) -> bool {
        if self.atoms.len() != other.atoms.len() {
            return false;
        }
        let mut i = 0;
        while i < self.atoms.len() {
            let same = match (&self.atoms[i], &other.atoms[i]) {
                (Atom::Literal(a), Atom::Literal(b)) => a == b,
                (Atom::Id(a), Atom::Id(b)) => a == b,
                _ => false,
            };
            if !same {
                return false;
            }
            i += 1;
        }
        true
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

    /// Whether `scope` is structurally compatible with this pattern's prefix.
    /// This checks segment positions only; it does not require a legal
    /// completion within the name bounds.
    pub(crate) fn prefix_compatible(&self, scope: &Name) -> bool {
        if scope.segments().len() > self.atoms.len() {
            return false;
        }
        let mut i = 0;
        while i < scope.segments().len() {
            if let Atom::Literal(value) = &self.atoms[i] {
                if *value != scope.segments()[i] {
                    return false;
                }
            }
            i += 1;
        }
        true
    }

    /// Can this pattern name anything at or below `scope` within the name
    /// byte and segment limits?
    pub fn reaches(&self, scope: &Name) -> bool {
        if self.atoms.len() > 256 || scope.segments().len() > 256 {
            return false;
        }
        if !self.prefix_compatible(scope) {
            return false;
        }
        let length = spelled_length(scope);
        if length > 65_536 {
            return false;
        }
        let mut remaining = 65_536 - length;
        let mut i = scope.segments().len();
        while i < self.atoms.len() {
            if i != 0 {
                if remaining == 0 {
                    return false;
                }
                remaining -= 1;
            }
            let need = match &self.atoms[i] {
                Atom::Literal(value) => value.len(),
                Atom::Id(_) => 1,
            };
            if need > remaining {
                return false;
            }
            remaining -= need;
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

pub(crate) fn same_patterns(left: &[Pattern], right: &[Pattern]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if !left[i].is_same(&right[i]) {
            return false;
        }
        i += 1;
    }
    true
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

    /// Does the region contain at least one legal name in the pattern's
    /// binding domain? Holes may exhaust even an open ID when the name
    /// byte budget leaves only finitely many admissible completions.
    pub fn intersects(&self, pattern: &Pattern) -> bool {
        let scope_depth = self.scope.segments().len();
        let depth = pattern.atoms.len();
        let (possible, budget, ids) = completion_budget(pattern, &self.scope);
        if !possible {
            return false;
        }
        let mut nodes: Vec<RegionNode> = Vec::new();
        nodes.push(RegionNode {
            depth: 0,
            children: Vec::new(),
            terminal: false,
        });
        let mut h = 0;
        while h < self.holes.len() {
            let hole = &self.holes[h];
            h += 1;
            let hole_depth = hole.segments().len();
            if hole_depth <= scope_depth {
                if common_prefix(&self.scope, hole, hole_depth) {
                    return false;
                }
            } else if hole_depth <= depth
                && common_prefix(&self.scope, hole, scope_depth)
                && hole_pattern_compatible(pattern, hole, scope_depth, hole_depth)
            {
                let fixed_ids = hole_id_count(pattern, scope_depth, hole_depth);
                if fixed_ids == 0 {
                    return false;
                }
                if hole_cost(pattern, hole, scope_depth, hole_depth, budget) <= budget {
                    insert_hole_prefix(&mut nodes, pattern, hole, scope_depth, hole_depth);
                }
            }
        }
        if ids == 0 {
            return true;
        }
        completion_cost(&nodes, budget, ids) <= budget
    }
}

fn common_prefix(left: &Name, right: &Name, length: usize) -> bool {
    let mut i = 0;
    while i < length {
        let a = &left.segments()[i];
        let b = &right.segments()[i];
        if a != b {
            return false;
        }
        i += 1;
    }
    true
}

/// Bytes of the segment spelling, capped just above the name byte limit.
/// Reading the segments rather than the stored path keeps the geometry
/// consistent with segment matching even when a value was not canonicalized.
fn spelled_length(scope: &Name) -> usize {
    let segments = scope.segments();
    let mut length = 0usize;
    let mut i = 0;
    while i < segments.len() {
        if i != 0 {
            if length >= 65_536 {
                return 65_537;
            }
            length += 1;
        }
        let part = segments[i].len();
        if part > 65_536 - length {
            return 65_537;
        }
        length += part;
        i += 1;
    }
    length
}

fn completion_budget(pattern: &Pattern, scope: &Name) -> (bool, usize, usize) {
    if !pattern.reaches(scope) {
        return (false, 0, 0);
    }
    let length = spelled_length(scope);
    if length > 65_536 {
        return (false, 0, 0);
    }
    let mut remaining = 65_536 - length;
    let mut ids = 0usize;
    let mut i = scope.segments().len();
    while i < pattern.atoms.len() {
        if i != 0 {
            if remaining == 0 {
                return (false, 0, 0);
            }
            remaining -= 1;
        }
        match &pattern.atoms[i] {
            Atom::Literal(value) => {
                if value.len() > remaining {
                    return (false, 0, 0);
                }
                remaining -= value.len();
            }
            Atom::Id(_) => {
                if remaining == 0 {
                    return (false, 0, 0);
                }
                remaining -= 1;
                ids += 1;
            }
        }
        i += 1;
    }
    (true, remaining, ids)
}

fn hole_pattern_compatible(pattern: &Pattern, hole: &Name, from: usize, to: usize) -> bool {
    let mut i = from;
    while i < to {
        let hole_segment = &hole.segments()[i];
        match &pattern.atoms[i] {
            Atom::Literal(value) => {
                if value != hole_segment {
                    return false;
                }
            }
            Atom::Id(_) => {
                if hole_segment.is_empty() {
                    return false;
                }
            }
        }
        i += 1;
    }
    true
}

fn hole_id_count(pattern: &Pattern, from: usize, to: usize) -> usize {
    let mut count = 0usize;
    let mut i = from;
    while i < to {
        if let Atom::Id(_) = &pattern.atoms[i] {
            count += 1;
        }
        i += 1;
    }
    count
}

fn hole_cost(pattern: &Pattern, hole: &Name, from: usize, to: usize, budget: usize) -> usize {
    let mut cost = 0usize;
    let mut i = from;
    while i < to {
        if let Atom::Id(_) = &pattern.atoms[i] {
            let length = hole.segments()[i].len();
            if length == 0 {
                return budget + 1;
            }
            let extra = length - 1;
            if extra > budget - cost {
                return budget + 1;
            }
            cost += extra;
        }
        i += 1;
    }
    cost
}

fn ensure_child(nodes: &mut Vec<RegionNode>, parent: usize, label: &String) -> usize {
    let mut child = 0;
    while child < nodes[parent].children.len() {
        let existing = &nodes[parent].children[child];
        if existing.label == *label {
            return existing.child;
        }
        child += 1;
    }
    let next = nodes.len();
    let next_depth = nodes[parent].depth + 1;
    nodes.push(RegionNode {
        depth: next_depth,
        children: Vec::new(),
        terminal: false,
    });
    nodes[parent].children.push(RegionEdge {
        label: label.clone(),
        length: label.len(),
        child: next,
    });
    next
}

fn insert_hole_prefix(
    nodes: &mut Vec<RegionNode>,
    pattern: &Pattern,
    hole: &Name,
    from: usize,
    to: usize,
) {
    let mut node = 0usize;
    let mut i = from;
    while i < to {
        if nodes[node].terminal {
            return;
        }
        if let Atom::Id(_) = &pattern.atoms[i] {
            let label = &hole.segments()[i];
            node = ensure_child(nodes, node, label);
        }
        i += 1;
    }
    nodes[node].terminal = true;
}

fn node_best(
    nodes: &[RegionNode],
    index: usize,
    dp: &[usize],
    budget: usize,
    ids: usize,
    inf: usize,
) -> usize {
    if nodes[index].terminal {
        return inf;
    }
    if nodes[index].depth >= ids {
        return 0;
    }
    let children = &nodes[index].children;
    let mut best = escape_cost(children, budget, inf);
    let mut e = 0;
    while e < children.len() {
        let length = children[e].length;
        if length != 0 {
            let edge_cost = length - 1;
            if edge_cost <= budget && edge_cost < best {
                let child = children[e].child;
                let tail = dp[child];
                if tail <= budget - edge_cost {
                    let total = edge_cost + tail;
                    if total < best {
                        best = total;
                    }
                }
            }
        }
        e += 1;
    }
    best
}

fn completion_cost(nodes: &[RegionNode], budget: usize, ids: usize) -> usize {
    let inf = budget + 1;
    let mut dp: Vec<usize> = Vec::new();
    let mut k = 0;
    while k < nodes.len() {
        dp.push(inf);
        k += 1;
    }
    let mut index = nodes.len();
    while index > 0 {
        index -= 1;
        dp[index] = node_best(nodes, index, &dp, budget, ids, inf);
    }
    dp[0]
}

struct RegionEdge {
    label: String,
    length: usize,
    child: usize,
}

struct RegionNode {
    depth: usize,
    children: Vec<RegionEdge>,
    terminal: bool,
}

fn escape_cost(children: &[RegionEdge], budget: usize, inf: usize) -> usize {
    let cap = children.len() + 3;
    let max_length = budget + 1;
    if max_length >= 1 {
        let mut used = 0usize;
        let mut i = 0;
        while i < children.len() {
            if children[i].length == 1 {
                used += 1;
            }
            i += 1;
        }
        if used < 123 {
            return 0;
        }
    }
    if max_length >= 2 {
        let mut used = 0usize;
        let mut i = 0;
        while i < children.len() {
            if children[i].length == 2 {
                used += 1;
            }
            i += 1;
        }
        if used < 17_544 {
            return 1;
        }
    }
    let mut wm3 = 0usize;
    let mut wm2 = 1usize;
    let mut wm1 = 125usize;
    let mut w0 = 17_545usize;
    let mut length = 3usize;
    while length <= max_length {
        let mut next = 0usize;
        if w0 != 0 && next < cap {
            if w0 > cap / 125 {
                next = cap;
            } else {
                let product = w0 * 125;
                if product > cap - next {
                    next = cap;
                } else {
                    next += product;
                }
            }
        }
        if wm1 != 0 && next < cap {
            if wm1 > cap / 1920 {
                next = cap;
            } else {
                let product = wm1 * 1920;
                if product > cap - next {
                    next = cap;
                } else {
                    next += product;
                }
            }
        }
        if wm2 != 0 && next < cap {
            if wm2 > cap / 61_440 {
                next = cap;
            } else {
                let product = wm2 * 61_440;
                if product > cap - next {
                    next = cap;
                } else {
                    next += product;
                }
            }
        }
        if wm3 != 0 && next < cap {
            if wm3 > cap / 1_048_576 {
                next = cap;
            } else {
                let product = wm3 * 1_048_576;
                if product > cap - next {
                    next = cap;
                } else {
                    next += product;
                }
            }
        }
        wm3 = wm2;
        wm2 = wm1;
        wm1 = w0;
        w0 = next;
        let mut used = 0usize;
        let mut i = 0;
        while i < children.len() {
            if children[i].length == length {
                used += 1;
            }
            i += 1;
        }
        if used < next {
            return length - 1;
        }
        length += 1;
    }
    inf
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
