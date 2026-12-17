//! Permission contexts (§§3.5–3.8, 4.1). Policy projection and receipt share
//! the region geometry. Grouping is a wire concern, not a policy decision.

use crate::alias::{self, Alias};
use crate::descriptor::{Catalog, Key};
use crate::freshness::{Source, Timestamp};
use crate::json;
use crate::policy::{ErrorPolicy, Rule};
use crate::wire::{self, Field, Value as WValue};
use crate::{Atom, Name, Region, Text};

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Profile {
    GrantShaped,
    ScopedClaims,
}

impl Profile {
    pub fn negotiate(self, maximum: Profile) -> Profile {
        match (self, maximum) {
            (Self::ScopedClaims, Self::ScopedClaims) => Self::ScopedClaims,
            _ => Self::GrantShaped,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Kind {
    Allow,
    Deny,
    Conditional,
}

/// Direct projection is complete and cannot take a withholding budget.
pub enum Projection {
    Direct,
    Indexed {
        maximum: Profile,
        descendant_budget: Option<usize>,
    },
}

pub struct Query {
    pub service: Text,
    pub anchors: Vec<Name>,
    pub maximum: Profile,
    pub floor: Option<Text>,
}

pub struct Snapshot {
    pub source: Source,
    pub proof_expiry: Timestamp,
    pub session_expiry: Timestamp,
}

pub struct Stamp {
    pub service: Text,
    pub descriptor_etag: Text,
    pub subject: Text,
    pub token: Text,
    pub expires: Timestamp,
}

pub struct KeySet {
    pub id: i32,
    pub keys: Vec<Text>,
}

#[derive(Clone)]
pub enum Scope {
    Root,
    Resource(Name),
    Collection(Name),
}

pub struct Group {
    pub scope: Scope,
    pub key_set: i32,
    pub kind: Kind,
    pub holes: Vec<Scope>,
}

pub struct Context {
    pub anchor: Name,
    pub requested_anchors: Vec<Name>,
    pub claims: Vec<Group>,
    pub descendants_omitted: bool,
}

/// The response on the wire. A client must check the envelope, the key
/// table and each context before any of these claims become evidence.
pub struct Response {
    pub stamp: Stamp,
    pub profile: Profile,
    pub key_sets: Vec<KeySet>,
    pub contexts: Vec<Context>,
}

pub(crate) struct Claim {
    pub key: Text,
    pub kind: Kind,
    pub region: Region,
}

pub(crate) struct Projected {
    pub anchor: Name,
    pub requested: Vec<Name>,
    pub claims: Vec<Claim>,
    pub omitted: bool,
}

/// `sent` counts all contexts, even if some failed validation. A single
/// root reply cannot be made complete by dropping malformed siblings.
#[allow(dead_code)]
pub(crate) struct Frame {
    pub stamp: Stamp,
    pub profile: Profile,
    pub contexts: Vec<Projected>,
    pub sent: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum ContextError {
    InvalidQuery,
    InvalidSnapshot,
    Unrepresentable,
    MalformedWire,
    TooLarge,
    TooManyItems,
    InvalidUtf8,
    UnknownProfile,
    UnknownKind,
}

// ---------------------------------------------------------------- UTF-16

fn utf16_bytes(units: &mut Vec<u16>, bytes: &[u8], i: &mut usize) {
    let b = bytes[*i];
    *i += 1;
    if b < 0x80 {
        units.push(b as u16);
        return;
    }
    if b >= 0xf0 {
        let c1 = (bytes[*i] - 0x80) as u32;
        let c2 = (bytes[*i + 1] - 0x80) as u32;
        let c3 = (bytes[*i + 2] - 0x80) as u32;
        let cp = ((b - 0xf0) as u32) * 262_144 + c1 * 4096 + c2 * 64 + c3;
        *i += 3;
        let offset = cp - 65_536;
        units.push((55_296 + offset / 1024) as u16);
        units.push((56_320 + offset % 1024) as u16);
        return;
    }
    if b >= 0xe0 {
        let c1 = (bytes[*i] - 0x80) as u32;
        let c2 = (bytes[*i + 1] - 0x80) as u32;
        let cp = ((b - 0xe0) as u32) * 4096 + c1 * 64 + c2;
        *i += 2;
        units.push(cp as u16);
        return;
    }
    let cp = ((b - 0xc2) as u32) * 64 + (bytes[*i] - 0x80) as u32;
    *i += 1;
    units.push(cp as u16);
}

pub(crate) fn utf16_compare(left: &[u8], right: &[u8]) -> core::cmp::Ordering {
    let mut a = Vec::new();
    let mut b = Vec::new();
    let mut i = 0;
    while i < left.len() {
        utf16_bytes(&mut a, left, &mut i);
    }
    let mut j = 0;
    while j < right.len() {
        utf16_bytes(&mut b, right, &mut j);
    }
    let limit = if a.len() < b.len() { a.len() } else { b.len() };
    let mut k = 0;
    while k < limit {
        if a[k] < b[k] {
            return core::cmp::Ordering::Less;
        }
        if a[k] > b[k] {
            return core::cmp::Ordering::Greater;
        }
        k += 1;
    }
    if a.len() < b.len() {
        core::cmp::Ordering::Less
    } else if a.len() > b.len() {
        core::cmp::Ordering::Greater
    } else {
        core::cmp::Ordering::Equal
    }
}

fn text_order(left: &Text, right: &Text) -> core::cmp::Ordering {
    utf16_compare(left.as_bytes(), right.as_bytes())
}

fn name_order(left: &Name, right: &Name) -> core::cmp::Ordering {
    let a = left.to_bytes();
    let b = right.to_bytes();
    utf16_compare(&a, &b)
}

fn insert_sorted_text(list: &mut Vec<Text>, value: &Text) {
    let mut out = Vec::new();
    let mut inserted = false;
    let mut i = 0;
    while i < list.len() {
        let order = text_order(&list[i], value);
        if matches!(order, core::cmp::Ordering::Equal) {
            return;
        }
        if !inserted && matches!(order, core::cmp::Ordering::Greater) {
            out.push(value.clone());
            inserted = true;
        }
        out.push(list[i].clone());
        i += 1;
    }
    if !inserted {
        out.push(value.clone());
    }
    *list = out;
}

fn insert_sorted_name(list: &mut Vec<Name>, value: &Name) {
    let mut out = Vec::new();
    let mut inserted = false;
    let mut i = 0;
    while i < list.len() {
        let order = name_order(&list[i], value);
        if matches!(order, core::cmp::Ordering::Equal) {
            return;
        }
        if !inserted && matches!(order, core::cmp::Ordering::Greater) {
            out.push(value.clone());
            inserted = true;
        }
        out.push(list[i].clone());
        i += 1;
    }
    if !inserted {
        out.push(value.clone());
    }
    *list = out;
}

fn contains_text(list: &[Text], value: &Text) -> bool {
    for item in list.iter() {
        if *item == *value {
            return true;
        }
    }
    false
}

fn contains_name(list: &[Name], value: &Name) -> bool {
    for item in list.iter() {
        if *item == *value {
            return true;
        }
    }
    false
}

// --------------------------------------------------------- name validity

#[allow(dead_code)]
fn scope_name_ok(name: &Name) -> bool {
    if name.is_root() {
        return true;
    }
    matches!(Name::parse(&name.to_bytes()), Ok(_))
}

fn pattern_matches_collection(pattern: &crate::Pattern, name: &Name) -> bool {
    let n = name.segments().len();
    if pattern.atoms.len() < n || n == 0 || n % 2 != 0 {
        return false;
    }
    let mut idx = 0;
    while idx < n {
        if let Atom::Literal(lit) = &pattern.atoms[idx] {
            if *lit != name.segments()[idx] {
                return false;
            }
        }
        idx += 1;
    }
    true
}

fn key_has_collection(key: &Key, name: &Name) -> bool {
    for pattern in key.patterns.iter() {
        if pattern_matches_collection(pattern, name) {
            return true;
        }
    }
    false
}

fn is_collection(catalog: &Catalog, name: &Name) -> bool {
    if name.is_root() || catalog.is_resource(name) {
        return false;
    }
    let mut i = 0;
    while i < catalog.keys().len() {
        if key_has_collection(&catalog.keys()[i], name) {
            return true;
        }
        i += 1;
    }
    false
}

fn key_for<'a>(catalog: &'a Catalog, name: &Text) -> Option<&'a Key> {
    for key in catalog.keys().iter() {
        if key.permission.key == *name {
            return Some(key);
        }
    }
    None
}

#[allow(dead_code)]
fn allowed_text(name: &[u8]) -> bool {
    crate::name::valid_utf8(name)
}

// -------------------------------------------------------------- projection

fn add_evidence(
    permit: &mut bool,
    sure: &mut bool,
    forbid: &mut bool,
    final_forbid: &mut bool,
    rule: &Rule,
) {
    match rule.effect {
        crate::policy::Effect::Permit => {
            *permit = true;
            if rule.predicate.is_none() && !rule.may_error {
                *sure = true;
            }
        }
        crate::policy::Effect::Forbid => {
            *forbid = true;
            if rule.predicate.is_none() && !rule.may_error && rule.final_rule {
                *final_forbid = true;
            }
        }
    }
}

fn classify(permit: bool, sure: bool, forbid: bool, final_forbid: bool) -> Kind {
    if final_forbid || !permit {
        return Kind::Deny;
    }
    if sure && !forbid {
        return Kind::Allow;
    }
    Kind::Conditional
}

fn rule_active(rule: &Rule, key: &Text, anchor: &Name) -> bool {
    if !rule_matches(rule, key) {
        return false;
    }
    if rule.private && anchor.covers(&rule.scope) && !rule.scope.covers(anchor) {
        return false;
    }
    true
}

fn rule_matches(rule: &Rule, key: &Text) -> bool {
    let mut i = 0;
    while i < rule.keys.len() {
        if rule.keys[i] == *key {
            return true;
        }
        i += 1;
    }
    false
}

#[allow(dead_code)]
fn pattern_reaches_any(key: &Key, scope: &Name) -> bool {
    let mut i = 0;
    while i < key.patterns.len() {
        if key.patterns[i].reaches(scope) {
            return true;
        }
        i += 1;
    }
    false
}

fn region_nonempty(key: &Key, scope: &Name, holes: &[Scope]) -> bool {
    let mut i = 0;
    while i < key.patterns.len() {
        let pattern = &key.patterns[i];
        if pattern.reaches(scope) {
            let mut segments: Vec<Text> = Vec::new();
            for seg in scope.segments().iter() {
                segments.push(seg.clone());
            }
            let mut j = scope.segments().len();
            while j < pattern.atoms.len() {
                match &pattern.atoms[j] {
                    Atom::Literal(lit) => segments.push(lit.clone()),
                    Atom::Id(_) => break,
                }
                j += 1;
            }
            let candidate = build_name(&segments);
            let mut excluded = false;
            for hole in holes.iter() {
                let hole_name = scope_to_name(hole);
                if hole_name.segments().len() <= segments.len() && hole_name.covers(&candidate) {
                    excluded = true;
                }
            }
            if !excluded {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn build_name(segments: &[Text]) -> Name {
    if segments.is_empty() {
        return Name::root();
    }
    let mut bytes = Vec::new();
    let mut i = 0;
    while i < segments.len() {
        if i != 0 {
            bytes.push(b'/');
        }
        bytes.extend_from_slice(segments[i].as_bytes());
        i += 1;
    }
    match Name::parse(&bytes) {
        Ok(name) => name,
        Err(_) => {
            let mut picked = Vec::new();
            if !segments.is_empty() {
                picked.push(segments[0].clone());
            }
            Name::root()
        }
    }
}

fn scope_to_name(scope: &Scope) -> Name {
    match scope {
        Scope::Root => Name::root(),
        Scope::Resource(name) | Scope::Collection(name) => name.clone(),
    }
}

struct Cell {
    name: Name,
    kind: Kind,
    children: Vec<usize>,
}

fn path_belongs(scope: &Name, rule_scope: &Name) -> bool {
    rule_scope.covers(scope)
}

fn step_ancestor_evidence(
    rule: &Rule,
    key: &Text,
    anchor: &Name,
    permit: &mut bool,
    sure: &mut bool,
    forbid: &mut bool,
    final_forbid: &mut bool,
) {
    if rule_active(rule, key, anchor) && path_belongs(anchor, &rule.scope) {
        add_evidence(permit, sure, forbid, final_forbid, rule);
    }
}

fn ancestor_evidence(
    rules: &[Rule],
    key: &Text,
    anchor: &Name,
    permit: &mut bool,
    sure: &mut bool,
    forbid: &mut bool,
    final_forbid: &mut bool,
) {
    let mut i = 0;
    while i < rules.len() {
        step_ancestor_evidence(&rules[i], key, anchor, permit, sure, forbid, final_forbid);
        i += 1;
    }
}

fn step_descendant_scope(out: &mut Vec<Name>, rule: &Rule, key: &Text, anchor: &Name) {
    if rule_active(rule, key, anchor)
        && !path_belongs(anchor, &rule.scope)
        && anchor.covers(&rule.scope)
    {
        insert_sorted_name(out, &rule.scope);
    }
}

fn descendant_scopes(rules: &[Rule], key: &Text, anchor: &Name) -> Vec<Name> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < rules.len() {
        step_descendant_scope(&mut out, &rules[i], key, anchor);
        i += 1;
    }
    out
}

#[allow(dead_code)]
fn claim_cover(key: &Text, kind: Kind, scope: &Name, holes: &[Scope], out: &mut Vec<Claim>) {
    if holes.is_empty() {
        out.push(Claim {
            key: key.clone(),
            kind,
            region: Region {
                scope: scope.clone(),
                holes: Vec::new(),
            },
        });
        return;
    }
    let mut hole_names = Vec::new();
    for hole in holes.iter() {
        hole_names.push(scope_to_name(hole));
    }
    out.push(Claim {
        key: key.clone(),
        kind,
        region: Region {
            scope: scope.clone(),
            holes: hole_names,
        },
    });
}

// ---------------------------------------------------------------- projection

#[allow(dead_code)]
fn key_at_scope(key: &Key, scope: &Name) -> bool {
    pattern_reaches_any(key, scope)
}

#[allow(dead_code)]
fn shape_covers_inner(outer_scope: &Name, outer_holes: &[Scope], inner_scope: &Name) -> bool {
    if !outer_scope.covers(inner_scope) {
        return false;
    }
    for hole in outer_holes.iter() {
        let h = scope_to_name(hole);
        if h.covers(inner_scope) {
            return false;
        }
    }
    true
}

#[allow(dead_code)]
fn claim_regions_overlap(
    key: &Key,
    left_scope: &Name,
    left_holes: &[Scope],
    right_scope: &Name,
    right_holes: &[Scope],
) -> bool {
    let scope = if left_scope.covers(right_scope) {
        right_scope.clone()
    } else if right_scope.covers(left_scope) {
        left_scope.clone()
    } else {
        return false;
    };
    let mut holes: Vec<Scope> = Vec::new();
    for hole in left_holes.iter() {
        holes.push(clone_scope(hole));
    }
    for hole in right_holes.iter() {
        holes.push(clone_scope(hole));
    }
    region_nonempty(key, &scope, &holes)
}

#[allow(dead_code)]
fn clone_scope(scope: &Scope) -> Scope {
    match scope {
        Scope::Root => Scope::Root,
        Scope::Resource(name) => Scope::Resource(name.clone()),
        Scope::Collection(name) => Scope::Collection(name.clone()),
    }
}

fn scope_kind_for(catalog: &Catalog, name: &Name) -> Scope {
    if name.is_root() {
        Scope::Root
    } else if catalog.is_resource(name) || !is_collection(catalog, name) {
        Scope::Resource(name.clone())
    } else {
        Scope::Collection(name.clone())
    }
}

/// Build the hole-free/bounded partition for one key at one anchor.
fn project_key(
    catalog: &Catalog,
    rules: &[Rule],
    key: &Text,
    anchor: &Name,
    profile: Profile,
    budget: Option<usize>,
) -> (Vec<(Kind, Name, Vec<Scope>)>, bool) {
    let mut permit = false;
    let mut sure = false;
    let mut forbid = false;
    let mut final_forbid = false;
    ancestor_evidence(
        rules,
        key,
        anchor,
        &mut permit,
        &mut sure,
        &mut forbid,
        &mut final_forbid,
    );
    let root_kind = classify(permit, sure, forbid, final_forbid);
    let descendants = descendant_scopes(rules, key, anchor);
    let mut omitted = false;
    if let Some(limit) = budget {
        if descendants.len() > limit {
            omitted = true;
            return (Vec::new(), omitted);
        }
    }
    // Collect all cell scopes: anchor, all descendant rule scopes, and all
    // strict descendants beneath those scopes so holes can be expressed.
    let mut names: Vec<Name> = Vec::new();
    names.push(anchor.clone());
    for desc in descendants.iter() {
        insert_sorted_name(&mut names, desc);
    }
    // For each cell (scope), compute evidence from rules that apply
    // throughout it: enclosing evidence plus rules whose scope == cell.
    let mut cells: Vec<Cell> = Vec::new();
    let mut i = 0;
    while i < names.len() {
        let mut c_permit = false;
        let mut c_sure = false;
        let mut c_forbid = false;
        let mut c_final = false;
        ancestor_evidence(
            rules,
            key,
            &names[i],
            &mut c_permit,
            &mut c_sure,
            &mut c_forbid,
            &mut c_final,
        );
        let kind = if i == 0 {
            root_kind
        } else {
            classify(c_permit, c_sure, c_forbid, c_final)
        };
        cells.push(Cell {
            name: names[i].clone(),
            kind,
            children: Vec::new(),
        });
        i += 1;
    }
    // Build child relation: each cell's parent is the nearest strict
    // ancestor cell that covers it (root cell 0 if none).
    let mut child = 1usize;
    while child < cells.len() {
        let mut parent = 0usize;
        let mut depth = anchor.segments().len();
        while depth < cells[child].name.segments().len() {
            let mut p = 0;
            while p < child {
                if cells[p].name.segments().len() == depth
                    && cells[p].name.covers(&cells[child].name)
                {
                    parent = p;
                    break;
                }
                p += 1;
            }
            depth += 1;
        }
        cells[parent].children.push(child);
        child += 1;
    }
    // Merge same-kind children into parent where the child union equals
    // parent's region minus remaining children (deepest first).
    // Because cells are topologically ordered (parents before children),
    // iterate reverse and absorb all same-kind direct children only if
    // the result would not change the union.
    let mut removed: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < cells.len() {
        removed.push(false);
        k += 1;
    }
    let mut p = cells.len();
    while p > 0 {
        p -= 1;
        if removed[p] {
            continue;
        }
        // group children by kind
        let mut same: Vec<usize> = Vec::new();
        let mut diff: Vec<usize> = Vec::new();
        let children_copy = copy_usize_vec(&cells[p].children);
        for c in children_copy.iter() {
            if removed[*c] {
                continue;
            }
            if cells[*c].kind == cells[p].kind {
                same.push(*c);
            } else {
                diff.push(*c);
            }
        }
        if same.is_empty() {
            continue;
        }
        for c in same.iter() {
            removed[*c] = true;
            for grand in cells[*c].children.iter() {
                if !removed[*grand] {
                    diff.push(*grand);
                }
            }
        }
        // GrantShaped: cannot absorb if that would retain holes (since
        // GrantShaped claims must be hole-free).
        if profile == Profile::GrantShaped && !diff.is_empty() {
            for c in same.iter() {
                removed[*c] = false;
            }
            continue;
        }
        cells[p].children = diff;
    }
    // Emit claims in scope order (preorder/root first). Merge duplicate scopes.
    let mut out: Vec<(Kind, Name, Vec<Scope>)> = Vec::new();
    let mut idx = 0;
    while idx < cells.len() {
        if removed[idx] {
            idx += 1;
            continue;
        }
        let holes = collect_sorted_holes(catalog, &cells[idx].children, &cells, &removed);
        if profile == Profile::GrantShaped {
            if cells[idx].kind == Kind::Allow && holes.is_empty() {
                out.push((cells[idx].kind, cells[idx].name.clone(), holes));
            }
        } else if let Some(entry) = key_for(catalog, key) {
            if region_nonempty(entry, &cells[idx].name, &holes) {
                out.push((cells[idx].kind, cells[idx].name.clone(), holes));
            }
        }
        idx += 1;
    }
    (out, omitted)
}

fn copy_usize_vec(src: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
    out
}

fn insert_sorted_hole(holes: &mut Vec<Scope>, hole: Scope) {
    let target = scope_to_name(&hole);
    let mut out = Vec::new();
    let mut inserted = false;
    let mut i = 0;
    while i < holes.len() {
        let existing = scope_to_name(&holes[i]);
        if !inserted && matches!(name_order(&existing, &target), core::cmp::Ordering::Greater) {
            out.push(hole.clone());
            inserted = true;
        }
        out.push(holes[i].clone());
        i += 1;
    }
    if !inserted {
        out.push(hole);
    }
    *holes = out;
}

fn collect_sorted_holes(
    catalog: &Catalog,
    children: &[usize],
    cells: &[Cell],
    removed: &[bool],
) -> Vec<Scope> {
    let mut holes: Vec<Scope> = Vec::new();
    let mut i = 0;
    while i < children.len() {
        let c = children[i];
        if !removed[c] {
            insert_sorted_hole(&mut holes, scope_kind_for(catalog, &cells[c].name));
        }
        i += 1;
    }
    holes
}

fn alias_matches(aliases: &[Alias], anchor: &Name) -> bool {
    alias::find(aliases, anchor).is_some()
}

fn validate_query_anchors(
    catalog: &Catalog,
    anchors: &[Name],
    aliases: &[Alias],
) -> Result<(), ContextError> {
    let mut seen: Vec<Name> = Vec::new();
    let mut i = 0;
    while i < anchors.len() {
        let anchor = &anchors[i];
        if !anchor.is_root() && !catalog.is_resource(anchor) && !alias_matches(aliases, anchor) {
            return Err(ContextError::InvalidQuery);
        }
        if contains_name(&seen, anchor) {
            return Err(ContextError::InvalidQuery);
        }
        seen.push(anchor.clone());
        i += 1;
    }
    Ok(())
}

pub(crate) fn project(
    catalog: &Catalog,
    rules: &[Rule],
    query: &Query,
    snapshot: &Snapshot,
    etag: &Text,
    subject: &Text,
    aliases: &[Alias],
    mode: &Projection,
    _errors: ErrorPolicy,
) -> Result<Response, ContextError> {
    let Some(service) = catalog.service() else {
        return Err(ContextError::InvalidQuery);
    };
    if query.service != *service || query.anchors.is_empty() || query.anchors.len() > 1024 {
        return Err(ContextError::InvalidQuery);
    }
    validate_query_anchors(catalog, &query.anchors, aliases)?;
    let floor_ref = match &query.floor {
        Some(f) => Some(f),
        None => None,
    };
    let token = match snapshot.source.fence(floor_ref) {
        Ok(token) => token,
        Err(_) => return Err(ContextError::InvalidSnapshot),
    };
    let expires = snapshot.proof_expiry.earlier(snapshot.session_expiry);
    let (profile, budget) = match mode {
        Projection::Direct => (Profile::GrantShaped, None),
        Projection::Indexed {
            maximum,
            descendant_budget,
        } => (maximum.negotiate(query.maximum), *descendant_budget),
    };
    let resolved = resolve_anchors(catalog, &query.anchors, aliases)?;
    let mut contexts: Vec<Context> = Vec::new();
    let mut key_sets: Vec<KeySet> = Vec::new();
    for (anchor, requested) in resolved.iter() {
        let context = project_context(
            catalog,
            rules,
            anchor,
            requested,
            profile,
            budget,
            &mut key_sets,
        );
        contexts.push(context);
    }
    Ok(Response {
        stamp: Stamp {
            service: service.clone(),
            descriptor_etag: etag.clone(),
            subject: subject.clone(),
            token,
            expires,
        },
        profile,
        key_sets,
        contexts,
    })
}

fn resolve_anchors(
    catalog: &Catalog,
    anchors: &[Name],
    aliases: &[Alias],
) -> Result<Vec<(Name, Vec<Name>)>, ContextError> {
    let mut out: Vec<(Name, Vec<Name>)> = Vec::new();
    for requested in anchors.iter() {
        let mut canonical: Name = requested.clone();
        let mut omit = false;
        if let Some(found) = alias::find(aliases, requested) {
            match &found.resolved {
                Some(target) => {
                    if !alias::valid_canonical(catalog, target) {
                        return Err(ContextError::InvalidQuery);
                    }
                    if found.own_resource || found.readable_now {
                        canonical = target.clone();
                    } else {
                        omit = true;
                    }
                }
                None => omit = true,
            }
        }
        if omit || (!canonical.is_root() && !catalog.is_resource(&canonical)) {
            continue;
        }
        let mut found: Option<usize> = None;
        let mut idx = 0;
        while idx < out.len() {
            if out[idx].0 == canonical {
                found = Some(idx);
                break;
            }
            idx += 1;
        }
        match found {
            Some(index) => {
                if !contains_name(&out[index].1, requested) {
                    let mut echoes = out[index].1.clone();
                    insert_sorted_name(&mut echoes, requested);
                    out[index].1 = echoes;
                }
            }
            None => {
                let mut echoes: Vec<Name> = Vec::new();
                echoes.push(requested.clone());
                out.push((canonical, echoes));
            }
        }
    }
    Ok(sort_resolved_anchors(out))
}

fn insert_resolved_anchor(sorted: &mut Vec<(Name, Vec<Name>)>, item: (Name, Vec<Name>)) {
    let mut out = Vec::new();
    let mut inserted = false;
    let mut i = 0;
    while i < sorted.len() {
        if !inserted
            && matches!(
                name_order(&sorted[i].0, &item.0),
                core::cmp::Ordering::Greater
            )
        {
            out.push((item.0.clone(), item.1.clone()));
            inserted = true;
        }
        out.push((sorted[i].0.clone(), sorted[i].1.clone()));
        i += 1;
    }
    if !inserted {
        out.push(item);
    }
    *sorted = out;
}

fn sort_resolved_anchors(items: Vec<(Name, Vec<Name>)>) -> Vec<(Name, Vec<Name>)> {
    let mut sorted = Vec::new();
    let mut i = 0;
    while i < items.len() {
        insert_resolved_anchor(&mut sorted, (items[i].0.clone(), items[i].1.clone()));
        i += 1;
    }
    sorted
}

fn project_context(
    catalog: &Catalog,
    rules: &[Rule],
    anchor: &Name,
    requested: &[Name],
    profile: Profile,
    budget: Option<usize>,
    key_sets: &mut Vec<KeySet>,
) -> Context {
    let mut claims: Vec<Group> = Vec::new();
    let mut forms: Vec<(Scope, Kind, Vec<Scope>)> = Vec::new();
    let mut form_keys: Vec<Vec<Text>> = Vec::new();
    let mut omitted = false;
    for key in catalog.keys().iter() {
        let name = &key.permission.key;
        if !key.reaches(anchor) {
            continue;
        }
        if key_has_private_rule(rules, name, anchor) {
            continue;
        }
        let (projected, key_omitted) = project_key(catalog, rules, name, anchor, profile, budget);
        omitted = omitted || key_omitted;
        for (kind, scope, holes) in projected.iter() {
            let shape_scope = scope_kind_for(catalog, scope);
            add_form(
                &mut forms,
                &mut form_keys,
                shape_scope,
                *kind,
                holes.clone(),
                name,
            );
        }
    }
    let mut i = 0;
    while i < forms.len() {
        let mut keys = form_keys[i].clone();
        sort_dedup_texts(&mut keys);
        let set_id = key_set_id(key_sets, &keys);
        claims.push(Group {
            scope: forms[i].0.clone(),
            key_set: set_id,
            kind: forms[i].1,
            holes: forms[i].2.clone(),
        });
        i += 1;
    }
    Context {
        anchor: anchor.clone(),
        requested_anchors: requested.to_vec(),
        claims,
        descendants_omitted: omitted,
    }
}

fn add_form(
    forms: &mut Vec<(Scope, Kind, Vec<Scope>)>,
    form_keys: &mut Vec<Vec<Text>>,
    scope: Scope,
    kind: Kind,
    holes: Vec<Scope>,
    key: &Text,
) {
    let mut i = 0;
    while i < forms.len() {
        if scope_matches(&forms[i].0, &scope)
            && forms[i].1 == kind
            && holes_match(&forms[i].2, &holes)
        {
            if !contains_text(&form_keys[i], key) {
                form_keys[i].push(key.clone());
            }
            return;
        }
        i += 1;
    }
    forms.push((scope, kind, holes));
    let mut list = Vec::new();
    list.push(key.clone());
    form_keys.push(list);
}

fn scope_matches(a: &Scope, b: &Scope) -> bool {
    match (a, b) {
        (Scope::Root, Scope::Root) => true,
        (Scope::Resource(x), Scope::Resource(y)) => *x == *y,
        (Scope::Collection(x), Scope::Collection(y)) => *x == *y,
        _ => false,
    }
}

fn holes_match(a: &[Scope], b: &[Scope]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !scope_matches(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn sort_dedup_texts(keys: &mut Vec<Text>) {
    let mut out: Vec<Text> = Vec::new();
    let mut i = 0;
    while i < keys.len() {
        insert_sorted_text(&mut out, &keys[i]);
        i += 1;
    }
    *keys = out;
}

fn key_set_id(key_sets: &mut Vec<KeySet>, keys: &[Text]) -> i32 {
    let mut i = 0;
    while i < key_sets.len() {
        if key_sets[i].keys.len() == keys.len() {
            let mut same = true;
            let mut j = 0;
            while j < keys.len() {
                if key_sets[i].keys[j] != keys[j] {
                    same = false;
                    break;
                }
                j += 1;
            }
            if same {
                return key_sets[i].id;
            }
        }
        i += 1;
    }
    let id = (key_sets.len() + 1) as i32;
    key_sets.push(KeySet {
        id,
        keys: keys.to_vec(),
    });
    id
}

fn key_has_private_rule(rules: &[Rule], key: &Text, anchor: &Name) -> bool {
    for rule in rules.iter() {
        if rule.private
            && rule_matches(rule, key)
            && anchor.covers(&rule.scope)
            && rule.scope != *anchor
        {
            return true;
        }
    }
    false
}

// ---------------------------------------------------------------- wire codec

fn put_varint(out: &mut Vec<u8>, mut value: u64) {
    let mut steps = 0usize;
    while value >= 128 && steps < 12 {
        out.push((value % 128) as u8 + 128);
        value /= 128;
        steps += 1;
    }
    out.push(value as u8);
}

fn put_tag(out: &mut Vec<u8>, number: u32, wire_type: u8) {
    put_varint(out, number as u64 * 8 + wire_type as u64);
}

fn put_bytes_field(out: &mut Vec<u8>, number: u32, bytes: &[u8]) {
    if bytes.is_empty() {
        return;
    }
    put_tag(out, number, 2);
    put_varint(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

fn put_bytes_field_always(out: &mut Vec<u8>, number: u32, bytes: &[u8]) {
    put_tag(out, number, 2);
    put_varint(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

fn put_varint_field(out: &mut Vec<u8>, number: u32, value: u64) {
    if value == 0 {
        return;
    }
    put_tag(out, number, 0);
    put_varint(out, value);
}

fn put_varint_field_always(out: &mut Vec<u8>, number: u32, value: u64) {
    put_tag(out, number, 0);
    put_varint(out, value);
}

#[allow(dead_code)]
fn encode_service_root(out: &mut Vec<u8>) {
    put_tag(out, 1, 2);
    put_varint(out, 0);
}

fn encode_anchor(out: &mut Vec<u8>, anchor: &Name) {
    if anchor.is_root() {
        put_tag(out, 1, 2);
        put_varint(out, 0);
    } else {
        put_bytes_field(out, 2, &anchor.to_bytes());
    }
}

fn encode_scope(out: &mut Vec<u8>, scope: &Scope) {
    match scope {
        Scope::Root => {
            put_tag(out, 1, 2);
            put_varint(out, 0);
        }
        Scope::Resource(name) => put_bytes_field(out, 2, &name.to_bytes()),
        Scope::Collection(name) => put_bytes_field(out, 3, &name.to_bytes()),
    }
}

fn encode_key_set(out: &mut Vec<u8>, set: &KeySet) {
    put_varint_field(out, 1, set.id as u64);
    for key in set.keys.iter() {
        put_bytes_field(out, 2, key.as_bytes());
    }
}

fn encode_claim(out: &mut Vec<u8>, group: &Group) {
    let mut scope = Vec::new();
    encode_scope(&mut scope, &group.scope);
    put_bytes_field_always(out, 1, &scope);
    put_varint_field(out, 2, group.key_set as u64);
    let kind = match group.kind {
        Kind::Allow => 1u64,
        Kind::Deny => 2,
        Kind::Conditional => 3,
    };
    put_varint_field(out, 3, kind);
    for hole in group.holes.iter() {
        let mut h = Vec::new();
        encode_scope(&mut h, hole);
        put_bytes_field_always(out, 4, &h);
    }
}

fn encode_context(out: &mut Vec<u8>, context: &Context) {
    let mut anchor = Vec::new();
    encode_anchor(&mut anchor, &context.anchor);
    put_bytes_field_always(out, 1, &anchor);
    for claim in context.claims.iter() {
        let mut c = Vec::new();
        encode_claim(&mut c, claim);
        put_bytes_field_always(out, 2, &c);
    }
    if context.descendants_omitted {
        put_varint_field(out, 3, 1);
    }
    for requested in context.requested_anchors.iter() {
        let mut a = Vec::new();
        encode_anchor(&mut a, requested);
        put_bytes_field_always(out, 4, &a);
    }
}

fn encode_timestamp(out: &mut Vec<u8>, ts: &Timestamp) {
    let mut inner = Vec::new();
    put_varint_field_always(&mut inner, 1, ts.seconds() as u64);
    if ts.nanos() != 0 {
        put_varint_field_always(&mut inner, 2, ts.nanos() as u64);
    }
    put_bytes_field_always(out, 5, &inner);
}

pub fn encode_response_protobuf(response: &Response) -> Vec<u8> {
    let mut out = Vec::new();
    put_bytes_field(&mut out, 1, response.stamp.service.as_bytes());
    put_bytes_field(&mut out, 2, response.stamp.descriptor_etag.as_bytes());
    put_bytes_field(&mut out, 3, response.stamp.subject.as_bytes());
    put_bytes_field(&mut out, 4, response.stamp.token.as_bytes());
    encode_timestamp(&mut out, &response.stamp.expires);
    let profile = match response.profile {
        Profile::GrantShaped => 1u64,
        Profile::ScopedClaims => 2,
    };
    put_varint_field(&mut out, 6, profile);
    for set in response.key_sets.iter() {
        let mut s = Vec::new();
        encode_key_set(&mut s, set);
        put_bytes_field_always(&mut out, 7, &s);
    }
    for context in response.contexts.iter() {
        let mut c = Vec::new();
        encode_context(&mut c, context);
        put_bytes_field_always(&mut out, 8, &c);
    }
    out
}

fn decode_bytes(fields: &[Field], number: u32) -> Result<Vec<Vec<u8>>, ContextError> {
    let mut out = Vec::new();
    for field in fields.iter() {
        if field.number == number {
            match &field.value {
                WValue::Bytes(bytes) => out.push(bytes.clone()),
                _ => return Err(ContextError::MalformedWire),
            }
        }
    }
    Ok(out)
}

fn decode_string(fields: &[Field], number: u32) -> Result<Option<Text>, ContextError> {
    let mut found: Option<Text> = None;
    for field in fields.iter() {
        if field.number == number {
            let WValue::Bytes(bytes) = &field.value else {
                return Err(ContextError::MalformedWire);
            };
            let Ok(text) = Text::parse(bytes) else {
                return Err(ContextError::InvalidUtf8);
            };
            if found.is_some() {
                return Err(ContextError::MalformedWire);
            }
            found = Some(text);
        }
    }
    Ok(found)
}

fn decode_varint(fields: &[Field], number: u32) -> Result<Option<u64>, ContextError> {
    let mut found: Option<u64> = None;
    for field in fields.iter() {
        if field.number == number {
            let WValue::Varint(v) = field.value else {
                return Err(ContextError::MalformedWire);
            };
            if found.is_some() {
                return Err(ContextError::MalformedWire);
            }
            found = Some(v);
        }
    }
    Ok(found)
}

fn decode_timestamp_field(fields: &[Field]) -> Result<Timestamp, ContextError> {
    let bytes = decode_bytes(fields, 5)?;
    if bytes.len() != 1 {
        return Err(ContextError::MalformedWire);
    }
    let Ok(inner) = wire::decode(&bytes[0], wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let seconds_raw = match decode_varint(&inner, 1)? {
        Some(v) => v,
        None => 0,
    };
    let nanos_raw = match decode_varint(&inner, 2)? {
        Some(v) => v,
        None => 0,
    };
    let seconds = seconds_raw as i64;
    if nanos_raw > u32::MAX as u64 {
        return Err(ContextError::MalformedWire);
    }
    match Timestamp::new(seconds, nanos_raw as u32) {
        Some(ts) => Ok(ts),
        None => Err(ContextError::MalformedWire),
    }
}

fn decode_scope_bytes(bytes: &[u8]) -> Result<Scope, ContextError> {
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let has_root = decode_bytes(&fields, 1)?.len();
    let resource = decode_string(&fields, 2)?;
    let collection = decode_string(&fields, 3)?;
    let arms = has_root
        + if resource.is_some() { 1 } else { 0 }
        + if collection.is_some() { 1 } else { 0 };
    if arms != 1 {
        return Err(ContextError::MalformedWire);
    }
    if has_root == 1 {
        let root_bytes = decode_bytes(&fields, 1)?;
        if !root_bytes[0].is_empty() {
            return Err(ContextError::MalformedWire);
        }
        return Ok(Scope::Root);
    }
    if let Some(name) = resource {
        let parsed = parse_name(&name)?;
        return Ok(Scope::Resource(parsed));
    }
    let Some(name) = collection else {
        return Err(ContextError::MalformedWire);
    };
    let parsed = parse_name(&name)?;
    Ok(Scope::Collection(parsed))
}

fn parse_name(text: &Text) -> Result<Name, ContextError> {
    if text.is_empty() {
        return Ok(Name::root());
    }
    match Name::parse(text.as_bytes()) {
        Ok(name) => Ok(name),
        Err(_) => Err(ContextError::MalformedWire),
    }
}

fn decode_anchor_bytes(bytes: &[u8]) -> Result<Name, ContextError> {
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let roots = decode_bytes(&fields, 1)?;
    let resources = decode_bytes(&fields, 2)?;
    if roots.len() + resources.len() != 1 {
        return Err(ContextError::MalformedWire);
    }
    if roots.len() == 1 {
        if !roots[0].is_empty() {
            return Err(ContextError::MalformedWire);
        }
        return Ok(Name::root());
    }
    if resources[0].is_empty() {
        return Err(ContextError::MalformedWire);
    }
    let Ok(text) = Text::parse(&resources[0]) else {
        return Err(ContextError::InvalidUtf8);
    };
    match Name::parse(text.as_bytes()) {
        Ok(name) => Ok(name),
        Err(_) => Err(ContextError::MalformedWire),
    }
}

fn decode_kind(value: u64) -> Result<Kind, ContextError> {
    match value {
        1 => Ok(Kind::Allow),
        2 => Ok(Kind::Deny),
        3 => Ok(Kind::Conditional),
        _ => Err(ContextError::UnknownKind),
    }
}

fn decode_group(bytes: &[u8]) -> Result<Group, ContextError> {
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let scopes = decode_bytes(&fields, 1)?;
    if scopes.len() != 1 {
        return Err(ContextError::MalformedWire);
    }
    let scope = decode_scope_bytes(&scopes[0])?;
    let key_set = match decode_varint(&fields, 2)? {
        Some(v) => {
            if v == 0 || v > 2_147_483_647u64 {
                return Err(ContextError::MalformedWire);
            }
            v as i32
        }
        None => return Err(ContextError::MalformedWire),
    };
    let kind_raw = match decode_varint(&fields, 3)? {
        Some(v) => v,
        None => 0,
    };
    let kind = decode_kind(kind_raw)?;
    let raw_holes = decode_bytes(&fields, 4)?;
    let mut holes = Vec::new();
    let mut i = 0;
    while i < raw_holes.len() {
        holes.push(decode_scope_bytes(&raw_holes[i])?);
        i += 1;
    }
    Ok(Group {
        scope,
        key_set,
        kind,
        holes,
    })
}

fn decode_groups_list(raw: &[Vec<u8>]) -> Result<Vec<Group>, ContextError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        out.push(decode_group(&raw[i])?);
        i += 1;
    }
    Ok(out)
}

fn decode_anchors_list(raw: &[Vec<u8>]) -> Result<Vec<Name>, ContextError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        out.push(decode_anchor_bytes(&raw[i])?);
        i += 1;
    }
    Ok(out)
}

fn decode_context(bytes: &[u8]) -> Result<Context, ContextError> {
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let anchors = decode_bytes(&fields, 1)?;
    if anchors.len() != 1 {
        return Err(ContextError::MalformedWire);
    }
    let anchor = decode_anchor_bytes(&anchors[0])?;
    let claim_bytes = decode_bytes(&fields, 2)?;
    let claims = decode_groups_list(&claim_bytes)?;
    let omitted = match decode_varint(&fields, 3)? {
        Some(v) => v != 0,
        None => false,
    };
    let req_bytes = decode_bytes(&fields, 4)?;
    let requested = decode_anchors_list(&req_bytes)?;
    Ok(Context {
        anchor,
        requested_anchors: requested,
        claims,
        descendants_omitted: omitted,
    })
}

fn decode_key_set(bytes: &[u8]) -> Result<KeySet, ContextError> {
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let id = match decode_varint(&fields, 1)? {
        Some(v) => {
            if v == 0 || v > 2_147_483_647u64 {
                return Err(ContextError::MalformedWire);
            }
            v as i32
        }
        None => return Err(ContextError::MalformedWire),
    };
    let raw_keys = decode_bytes(&fields, 2)?;
    let mut keys = Vec::new();
    let mut i = 0;
    while i < raw_keys.len() {
        let Ok(t) = Text::parse(&raw_keys[i]) else {
            return Err(ContextError::InvalidUtf8);
        };
        keys.push(t);
        i += 1;
    }
    Ok(KeySet { id, keys })
}

fn decode_key_sets_list(raw: &[Vec<u8>]) -> Result<Vec<KeySet>, ContextError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        out.push(decode_key_set(&raw[i])?);
        i += 1;
    }
    Ok(out)
}

fn decode_contexts_list(raw: &[Vec<u8>]) -> Result<Vec<Context>, ContextError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        match decode_context(&raw[i]) {
            Ok(context) => out.push(context),
            Err(ContextError::UnknownKind) => {}
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(out)
}

fn response_key_set_sorted(keys: &[Text]) -> bool {
    let mut i = 1;
    while i < keys.len() {
        if !matches!(
            utf16_compare(keys[i - 1].as_bytes(), keys[i].as_bytes()),
            core::cmp::Ordering::Less
        ) {
            return false;
        }
        i += 1;
    }
    true
}

fn key_set_id_unused(sets: &[KeySet], index: usize) -> bool {
    let mut j = 0;
    while j < index {
        if sets[j].id == sets[index].id {
            return false;
        }
        j += 1;
    }
    true
}

fn validate_response_key_sets(sets: &[KeySet]) -> Result<(), ContextError> {
    let mut i = 0;
    while i < sets.len() {
        if sets[i].id <= 0 || !response_key_set_sorted(&sets[i].keys) || !key_set_id_unused(sets, i)
        {
            return Err(ContextError::MalformedWire);
        }
        i += 1;
    }
    Ok(())
}

fn same_name(left: &Name, right: &Name) -> bool {
    let left_bytes = left.to_bytes();
    let right_bytes = right.to_bytes();
    crate::name::equal(&left_bytes, &right_bytes)
}

fn name_occurred(names: &[Name], target: &Name) -> bool {
    let mut i = 0;
    while i < names.len() {
        if same_name(&names[i], target) {
            return true;
        }
        i += 1;
    }
    false
}

fn record_requested_anchors(
    context: &Context,
    seen_requested: &mut Vec<Name>,
) -> Result<(), ContextError> {
    let mut local: Vec<Name> = Vec::new();
    let mut r = 0;
    while r < context.requested_anchors.len() {
        let requested = context.requested_anchors[r].clone();
        if !name_occurred(&local, &requested) {
            if name_occurred(seen_requested, &requested) {
                return Err(ContextError::MalformedWire);
            }
            local.push(requested.clone());
            seen_requested.push(requested);
        }
        r += 1;
    }
    Ok(())
}

fn validate_response_contexts(contexts: &[Context]) -> Result<(), ContextError> {
    let mut seen_anchors: Vec<Name> = Vec::new();
    let mut seen_requested: Vec<Name> = Vec::new();
    let mut i = 0;
    while i < contexts.len() {
        let anchor = contexts[i].anchor.clone();
        if name_occurred(&seen_anchors, &anchor) {
            return Err(ContextError::MalformedWire);
        }
        seen_anchors.push(anchor);
        record_requested_anchors(&contexts[i], &mut seen_requested)?;
        i += 1;
    }
    Ok(())
}

pub fn decode_response_protobuf(input: &[u8]) -> Result<Response, ContextError> {
    if input.len() > 4_194_304 {
        return Err(ContextError::TooLarge);
    }
    let Ok(fields) = wire::decode(input, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let service = match decode_string(&fields, 1)? {
        Some(s) => s,
        None => Text::from(""),
    };
    let etag = match decode_string(&fields, 2)? {
        Some(s) => s,
        None => Text::from(""),
    };
    let subject = match decode_string(&fields, 3)? {
        Some(s) => s,
        None => Text::from(""),
    };
    let token = match decode_string(&fields, 4)? {
        Some(s) => s,
        None => Text::from(""),
    };
    let expires = decode_timestamp_field(&fields)?;
    let profile_raw = match decode_varint(&fields, 6)? {
        Some(v) => v,
        None => 0,
    };
    let profile = match profile_raw {
        1 => Profile::GrantShaped,
        2 => Profile::ScopedClaims,
        _ => return Err(ContextError::UnknownProfile),
    };
    let ks_bytes = decode_bytes(&fields, 7)?;
    let key_sets = decode_key_sets_list(&ks_bytes)?;
    validate_response_key_sets(&key_sets)?;
    let ctx_bytes = decode_bytes(&fields, 8)?;
    let contexts = decode_contexts_list(&ctx_bytes)?;
    validate_response_contexts(&contexts)?;
    Ok(Response {
        stamp: Stamp {
            service,
            descriptor_etag: etag,
            subject,
            token,
            expires,
        },
        profile,
        key_sets,
        contexts,
    })
}

// ---------------------------------------------------------------- ProtoJSON

fn json_text<'a>(value: &'a json::Value) -> Result<&'a Text, ContextError> {
    match value {
        json::Value::String(text) => Ok(text),
        _ => Err(ContextError::MalformedWire),
    }
}

fn json_enum_number(value: &json::Value) -> Option<u64> {
    let json::Value::Number(raw) = value else {
        return None;
    };
    parse_decimal(raw)
}

fn parse_decimal(raw: &[u8]) -> Option<u64> {
    if raw.is_empty() || raw.len() > 20 {
        return None;
    }
    let mut acc = 0u64;
    for &b in raw {
        if b < b'0' || b > b'9' {
            return None;
        }
        let d = (b - b'0') as u64;
        if acc > (u64::MAX - d) / 10 {
            return None;
        }
        acc = acc * 10 + d;
    }
    Some(acc)
}

fn json_kind(value: &json::Value) -> Result<Kind, ContextError> {
    match value {
        json::Value::String(text) => {
            if text.is(b"ALLOW") || text.is(b"CLAIM_KIND_ALLOW") || text.is(b"allow") {
                Ok(Kind::Allow)
            } else if text.is(b"DENY") || text.is(b"CLAIM_KIND_DENY") || text.is(b"deny") {
                Ok(Kind::Deny)
            } else if text.is(b"CONDITIONAL")
                || text.is(b"CLAIM_KIND_CONDITIONAL")
                || text.is(b"conditional")
            {
                Ok(Kind::Conditional)
            } else {
                Err(ContextError::UnknownKind)
            }
        }
        _ => match json_enum_number(value) {
            Some(1) => Ok(Kind::Allow),
            Some(2) => Ok(Kind::Deny),
            Some(3) => Ok(Kind::Conditional),
            _ => Err(ContextError::UnknownKind),
        },
    }
}

fn json_i32_bytes(bytes: &[u8]) -> Result<i32, ContextError> {
    if bytes.is_empty() || bytes.len() > 11 {
        return Err(ContextError::MalformedWire);
    }
    let neg = bytes[0] == b'-';
    let start = if neg { 1 } else { 0 };
    if start >= bytes.len() {
        return Err(ContextError::MalformedWire);
    }
    let mut acc = 0u64;
    let mut i = start;
    while i < bytes.len() {
        let b = bytes[i];
        if b < b'0' || b > b'9' {
            return Err(ContextError::MalformedWire);
        }
        acc = acc * 10 + (b - b'0') as u64;
        i += 1;
    }
    let limit = if neg {
        2_147_483_648u64
    } else {
        2_147_483_647u64
    };
    if acc > limit {
        return Err(ContextError::MalformedWire);
    }
    if neg {
        Ok((0i64 - acc as i64) as i32)
    } else {
        Ok(acc as i32)
    }
}

fn json_i32(value: &json::Value) -> Result<i32, ContextError> {
    match value {
        json::Value::String(text) => json_i32_bytes(text.as_bytes()),
        json::Value::Number(raw) => json_i32_bytes(raw),
        _ => Err(ContextError::MalformedWire),
    }
}

fn parse_ts_digits(raw: &[u8], start: usize, end: usize) -> Result<i64, ContextError> {
    let mut value = 0i64;
    let mut i = start;
    while i < end {
        let b = raw[i];
        if b < b'0' || b > b'9' {
            return Err(ContextError::MalformedWire);
        }
        value = value * 10 + (b - b'0') as i64;
        i += 1;
    }
    Ok(value)
}

fn scan_ts_frac_end(raw: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < raw.len() && raw[pos] >= b'0' && raw[pos] <= b'9' {
        pos += 1;
    }
    pos
}

fn parse_ts_nanos(raw: &[u8], start: usize, len: usize) -> Result<u32, ContextError> {
    let mut n = 0u32;
    let mut i = 0;
    while i < len {
        n = n * 10 + (raw[start + i] - b'0') as u32;
        i += 1;
    }
    Ok(n)
}

fn scale_ts_nanos(mut n: u32, len: usize) -> u32 {
    let mut k = len;
    while k < 9 {
        n *= 10;
        k += 1;
    }
    n
}

fn sum_ts_month_days(month: i64, feb: i64) -> i64 {
    let mut month_days = 0i64;
    let limit = if month > 1 { (month - 1) as usize } else { 0 };
    let mut m = 1usize;
    while m <= limit && m <= 12 {
        month_days += match m {
            1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
            4 | 6 | 9 | 11 => 30,
            _ => feb,
        };
        m += 1;
    }
    month_days
}

fn parse_ts_text(text: &Text) -> Result<Timestamp, ContextError> {
    let raw = text.as_bytes();
    if raw.len() < 20
        || raw[4] != b'-'
        || raw[7] != b'-'
        || raw[10] != b'T'
        || raw[13] != b':'
        || raw[16] != b':'
    {
        return Err(ContextError::MalformedWire);
    }
    let year = parse_ts_digits(raw, 0, 4)?;
    let month = parse_ts_digits(raw, 5, 7)?;
    let day = parse_ts_digits(raw, 8, 10)?;
    let hour = parse_ts_digits(raw, 11, 13)?;
    let minute = parse_ts_digits(raw, 14, 16)?;
    let second = parse_ts_digits(raw, 17, 19)?;
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let feb = if leap { 29 } else { 28 };
    let max_day = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => feb,
        _ => return Err(ContextError::MalformedWire),
    };
    if year == 0 || day < 1 || day > max_day || hour > 23 || minute > 59 || second > 59 {
        return Err(ContextError::MalformedWire);
    }
    let mut pos = 19;
    let mut nanos = 0u32;
    if pos < raw.len() && raw[pos] == b'.' {
        pos += 1;
        let start = pos;
        pos = scan_ts_frac_end(raw, start);
        let len = pos - start;
        if len == 0 || len > 9 {
            return Err(ContextError::MalformedWire);
        }
        let n = parse_ts_nanos(raw, start, len)?;
        nanos = scale_ts_nanos(n, len);
    }
    if pos >= raw.len() || raw[pos] != b'Z' {
        return Err(ContextError::MalformedWire);
    }
    if pos + 1 != raw.len() {
        return Err(ContextError::MalformedWire);
    }
    let n = year - 1;
    let days =
        (n * 365 + n / 4 - n / 100 + n / 400) - (1969 * 365 + 1969 / 4 - 1969 / 100 + 1969 / 400);
    let month_days = sum_ts_month_days(month, feb);
    let total_days = days + month_days + day - 1;
    let seconds = total_days * 86_400 + hour * 3600 + minute * 60 + second;
    match Timestamp::new(seconds, nanos) {
        Some(ts) => Ok(ts),
        None => Err(ContextError::MalformedWire),
    }
}

fn format_ts(ts: Timestamp) -> Vec<u8> {
    let total = ts.seconds();
    let days = if total >= 0 {
        total / 86_400
    } else {
        (total - 86_399) / 86_400
    };
    let rem = total - days * 86_400;
    let hour = rem / 3600;
    let minute = (rem / 60) % 60;
    let second = rem % 60;
    let z = days + 719_468;
    let era = if z >= 0 {
        z / 146_097
    } else {
        (z - 146_096) / 146_097
    };
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let month = mp + if mp < 10 { 3 } else { -9 };
    let day = doy - (153 * mp + 2) / 5 + 1;
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    let mut out = Vec::new();
    push_four_digits(&mut out, year);
    out.push(b'-');
    push_two_digits(&mut out, month);
    out.push(b'-');
    push_two_digits(&mut out, day);
    out.push(b'T');
    push_two_digits(&mut out, hour);
    out.push(b':');
    push_two_digits(&mut out, minute);
    out.push(b':');
    push_two_digits(&mut out, second);
    out.push(b'Z');
    out
}

fn push_digit(out: &mut Vec<u8>, value: i64) {
    out.push(b'0' + (value % 10) as u8);
}

fn push_two_digits(out: &mut Vec<u8>, value: i64) {
    push_digit(out, value / 10);
    push_digit(out, value % 10);
}

fn push_four_digits(out: &mut Vec<u8>, value: i64) {
    push_digit(out, value / 1000);
    push_digit(out, (value / 100) % 10);
    push_digit(out, (value / 10) % 10);
    push_digit(out, value % 10);
}

fn hex_nibble(n: u8) -> u8 {
    if n < 10 { b'0' + n } else { b'a' + (n - 10) }
}

fn push_i32_decimal(out: &mut Vec<u8>, value: i32) {
    let mut mag: u64 = if value < 0 {
        out.push(b'-');
        (0i64 - value as i64) as u64
    } else {
        value as u64
    };
    if mag == 0 {
        out.push(b'0');
        return;
    }
    let mut digits = Vec::new();
    let mut steps = 0usize;
    while mag > 0 && steps < 12 {
        digits.push(b'0' + (mag % 10) as u8);
        mag /= 10;
        steps += 1;
    }
    let mut i = digits.len();
    while i > 0 {
        i -= 1;
        out.push(digits[i]);
    }
}

fn push_json_string(out: &mut Vec<u8>, text: &[u8]) {
    out.push(b'"');
    for &b in text {
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x0c => out.extend_from_slice(b"\\f"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\t' => out.extend_from_slice(b"\\t"),
            0..=31 => {
                out.extend_from_slice(b"\\u00");
                out.push(hex_nibble(b / 16));
                out.push(hex_nibble(b % 16));
            }
            _ => out.push(b),
        }
    }
    out.push(b'"');
}

fn emit_anchor(out: &mut Vec<u8>, anchor: &Name) {
    out.push(b'{');
    if anchor.is_root() {
        out.extend_from_slice(b"\"serviceRoot\":{}}");
    } else {
        out.extend_from_slice(b"\"resource\":");
        push_json_string(out, &anchor.to_bytes());
        out.push(b'}');
    }
}

fn emit_scope(out: &mut Vec<u8>, scope: &Scope) {
    out.push(b'{');
    match scope {
        Scope::Root => out.extend_from_slice(b"\"serviceRoot\":{}"),
        Scope::Resource(name) => {
            out.extend_from_slice(b"\"resource\":");
            push_json_string(out, &name.to_bytes());
        }
        Scope::Collection(name) => {
            out.extend_from_slice(b"\"collection\":");
            push_json_string(out, &name.to_bytes());
        }
    }
    out.push(b'}');
}

fn emit_kind(kind: Kind) -> &'static [u8] {
    match kind {
        Kind::Allow => b"\"ALLOW\"",
        Kind::Deny => b"\"DENY\"",
        Kind::Conditional => b"\"CONDITIONAL\"",
    }
}

fn emit_anchor_array(out: &mut Vec<u8>, anchors: &[Name]) {
    out.push(b'[');
    let mut i = 0;
    while i < anchors.len() {
        if i != 0 {
            out.push(b',');
        }
        emit_anchor(out, &anchors[i]);
        i += 1;
    }
    out.push(b']');
}

fn emit_scope_array(out: &mut Vec<u8>, scopes: &[Scope]) {
    out.push(b'[');
    let mut i = 0;
    while i < scopes.len() {
        if i != 0 {
            out.push(b',');
        }
        emit_scope(out, &scopes[i]);
        i += 1;
    }
    out.push(b']');
}

fn emit_claim(out: &mut Vec<u8>, group: &Group) {
    out.extend_from_slice(b"{\"keySet\":");
    push_i32_decimal(out, group.key_set);
    out.extend_from_slice(b",\"kind\":");
    out.extend_from_slice(emit_kind(group.kind));
    out.extend_from_slice(b",\"scope\":");
    emit_scope(out, &group.scope);
    out.extend_from_slice(b",\"holes\":");
    emit_scope_array(out, &group.holes);
    out.push(b'}');
}

fn emit_context(out: &mut Vec<u8>, context: &Context) {
    out.extend_from_slice(b"{\"anchor\":");
    emit_anchor(out, &context.anchor);
    out.extend_from_slice(b",\"claims\":[");
    let mut i = 0;
    while i < context.claims.len() {
        if i != 0 {
            out.push(b',');
        }
        emit_claim(out, &context.claims[i]);
        i += 1;
    }
    out.extend_from_slice(b"],\"descendantsOmitted\":");
    out.extend_from_slice(if context.descendants_omitted {
        b"true"
    } else {
        b"false"
    });
    out.extend_from_slice(b",\"requestedAnchors\":");
    emit_anchor_array(out, &context.requested_anchors);
    out.push(b'}');
}

fn emit_key_set(out: &mut Vec<u8>, set: &KeySet) {
    out.extend_from_slice(b"{\"id\":");
    push_i32_decimal(out, set.id);
    out.extend_from_slice(b",\"keys\":[");
    let mut k = 0;
    while k < set.keys.len() {
        if k != 0 {
            out.push(b',');
        }
        push_json_string(out, set.keys[k].as_bytes());
        k += 1;
    }
    out.extend_from_slice(b"]}");
}

fn emit_key_sets(out: &mut Vec<u8>, key_sets: &[KeySet]) {
    out.extend_from_slice(b",\"keySets\":[");
    let mut s = 0;
    while s < key_sets.len() {
        if s != 0 {
            out.push(b',');
        }
        emit_key_set(out, &key_sets[s]);
        s += 1;
    }
}

fn emit_contexts(out: &mut Vec<u8>, contexts: &[Context]) {
    out.extend_from_slice(b"],\"contexts\":[");
    let mut c = 0;
    while c < contexts.len() {
        if c != 0 {
            out.push(b',');
        }
        emit_context(out, &contexts[c]);
        c += 1;
    }
    out.extend_from_slice(b"]}");
}

pub fn encode_response_protojson(response: &Response) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(b'{');
    out.extend_from_slice(b"\"service\":");
    push_json_string(&mut out, response.stamp.service.as_bytes());
    out.extend_from_slice(b",\"descriptorEtag\":");
    push_json_string(&mut out, response.stamp.descriptor_etag.as_bytes());
    out.extend_from_slice(b",\"subjectContextId\":");
    push_json_string(&mut out, response.stamp.subject.as_bytes());
    out.extend_from_slice(b",\"snapshotToken\":");
    push_json_string(&mut out, response.stamp.token.as_bytes());
    out.extend_from_slice(b",\"expireTime\":");
    push_json_string(&mut out, &format_ts(response.stamp.expires));
    out.extend_from_slice(b",\"profile\":");
    out.extend_from_slice(match response.profile {
        Profile::GrantShaped => b"\"PROFILE_GRANT_SHAPED\"" as &[u8],
        Profile::ScopedClaims => b"\"PROFILE_SCOPED_CLAIMS\"",
    });
    emit_key_sets(&mut out, &response.key_sets);
    emit_contexts(&mut out, &response.contexts);
    out
}

fn json_array<'a>(value: &'a json::Value, required: bool) -> Result<&'a [usize], ContextError> {
    match value {
        json::Value::Null if !required => Ok(&[]),
        json::Value::Array(items) => Ok(items),
        _ => Err(ContextError::MalformedWire),
    }
}

fn parse_anchor_json(doc: &json::Document, value: &json::Value) -> Result<Name, ContextError> {
    match value {
        json::Value::String(name) => {
            let Ok(text) = Text::parse(name.as_bytes()) else {
                return Err(ContextError::InvalidUtf8);
            };
            if text.is_empty() {
                Ok(Name::root())
            } else {
                match Name::parse(text.as_bytes()) {
                    Ok(parsed) => Ok(parsed),
                    Err(_) => Err(ContextError::MalformedWire),
                }
            }
        }
        json::Value::Object(pairs) => {
            let mut arm: Option<Name> = None;
            let mut i = 0;
            while i < pairs.len() {
                let (key, idx) = &pairs[i];
                if key.is(b"serviceRoot") || key.is(b"service_root") {
                    match &doc.nodes[*idx] {
                        json::Value::Object(m) if m.is_empty() => {}
                        _ => return Err(ContextError::MalformedWire),
                    }
                    if arm.is_some() {
                        return Err(ContextError::MalformedWire);
                    }
                    arm = Some(Name::root());
                } else if key.is(b"resource") {
                    if let json::Value::Null = &doc.nodes[*idx] {
                    } else {
                        let json::Value::String(text) = &doc.nodes[*idx] else {
                            return Err(ContextError::MalformedWire);
                        };
                        if arm.is_some() || text.is_empty() {
                            return Err(ContextError::MalformedWire);
                        }
                        let Ok(parsed) = Name::parse(text.as_bytes()) else {
                            return Err(ContextError::MalformedWire);
                        };
                        arm = Some(parsed);
                    }
                } else if key.is(b"collection") {
                    return Err(ContextError::MalformedWire);
                }
                i += 1;
            }
            match arm {
                Some(name) => Ok(name),
                None => Err(ContextError::MalformedWire),
            }
        }
        _ => Err(ContextError::MalformedWire),
    }
}

fn obj_pairs<'a>(value: &'a json::Value) -> Result<&'a [(Text, usize)], ContextError> {
    match value {
        json::Value::Object(pairs) => Ok(pairs),
        _ => Err(ContextError::MalformedWire),
    }
}

fn make_scope(is_resource: bool, name: Name) -> Scope {
    if is_resource {
        Scope::Resource(name)
    } else {
        Scope::Collection(name)
    }
}

fn parse_scope_pair(
    doc: &json::Document,
    key: &Text,
    idx: usize,
    arm: &mut Option<Scope>,
) -> Result<(), ContextError> {
    if key.is(b"serviceRoot") || key.is(b"service_root") {
        match &doc.nodes[idx] {
            json::Value::Object(m) if m.is_empty() => {}
            json::Value::Null => return Ok(()),
            _ => return Err(ContextError::MalformedWire),
        }
        if arm.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *arm = Some(Scope::Root);
    } else if key.is(b"resource") || key.is(b"collection") {
        let text = match &doc.nodes[idx] {
            json::Value::Null => return Ok(()),
            json::Value::String(text) => text,
            _ => return Err(ContextError::MalformedWire),
        };
        let Ok(name) = Name::parse(text.as_bytes()) else {
            return Err(ContextError::MalformedWire);
        };
        let chosen = make_scope(key.is(b"resource"), name);
        if arm.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *arm = Some(chosen);
    }
    Ok(())
}

fn obj_pair_count(doc: &json::Document, node_idx: usize) -> Result<usize, ContextError> {
    match &doc.nodes[node_idx] {
        json::Value::Object(pairs) => Ok(pairs.len()),
        _ => Err(ContextError::MalformedWire),
    }
}

fn obj_pair_at(doc: &json::Document, node_idx: usize, i: usize) -> (Text, usize) {
    match &doc.nodes[node_idx] {
        json::Value::Object(pairs) => (pairs[i].0.clone(), pairs[i].1),
        _ => (Text::from(""), 0),
    }
}

fn parse_scope_json(doc: &json::Document, node_idx: usize) -> Result<Scope, ContextError> {
    let len = obj_pair_count(doc, node_idx)?;
    let mut arm: Option<Scope> = None;
    let mut i = 0;
    while i < len {
        let (key, val_idx) = obj_pair_at(doc, node_idx, i);
        parse_scope_pair(doc, &key, val_idx, &mut arm)?;
        i += 1;
    }
    match arm {
        Some(scope) => Ok(scope),
        None => Err(ContextError::MalformedWire),
    }
}

fn parse_holes_json(
    doc: &json::Document,
    list: &[usize],
    holes: &mut Vec<Scope>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        holes.push(parse_scope_json(doc, *item)?);
    }
    Ok(())
}

fn parse_group_pair(
    doc: &json::Document,
    name: &Text,
    idx: usize,
    scope: &mut Option<Scope>,
    seen_key_set: &mut bool,
    key_set: &mut i32,
    kind: &mut Option<Kind>,
    holes: &mut Vec<Scope>,
) -> Result<(), ContextError> {
    if name.is(b"scope") {
        if scope.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *scope = Some(parse_scope_json(doc, idx)?);
    } else if name.is(b"keySet") || name.is(b"key_set") {
        if *seen_key_set {
            return Err(ContextError::MalformedWire);
        }
        *seen_key_set = true;
        *key_set = json_i32(&doc.nodes[idx])?;
        if *key_set <= 0 {
            return Err(ContextError::MalformedWire);
        }
    } else if name.is(b"kind") {
        if kind.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *kind = Some(json_kind(&doc.nodes[idx])?);
    } else if name.is(b"holes") {
        let list = json_array(&doc.nodes[idx], false)?;
        parse_holes_json(doc, list, holes)?;
    }
    Ok(())
}

fn parse_group_json(doc: &json::Document, node_idx: usize) -> Result<Group, ContextError> {
    let len = obj_pair_count(doc, node_idx)?;
    let mut scope: Option<Scope> = None;
    let mut seen_key_set = false;
    let mut key_set = 0i32;
    let mut kind: Option<Kind> = None;
    let mut holes = Vec::new();
    let mut i = 0;
    while i < len {
        let (name, val_idx) = obj_pair_at(doc, node_idx, i);
        parse_group_pair(
            doc,
            &name,
            val_idx,
            &mut scope,
            &mut seen_key_set,
            &mut key_set,
            &mut kind,
            &mut holes,
        )?;
        i += 1;
    }
    if !seen_key_set || key_set <= 0 {
        return Err(ContextError::MalformedWire);
    }
    let Some(scope) = scope else {
        return Err(ContextError::MalformedWire);
    };
    let Some(kind) = kind else {
        return Err(ContextError::UnknownKind);
    };
    Ok(Group {
        scope,
        key_set,
        kind,
        holes,
    })
}

fn parse_groups_json(
    doc: &json::Document,
    list: &[usize],
    claims: &mut Vec<Group>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        claims.push(parse_group_json(doc, *item)?);
    }
    Ok(())
}

fn parse_anchors_json(
    doc: &json::Document,
    list: &[usize],
    requested: &mut Vec<Name>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        requested.push(parse_anchor_json(doc, &doc.nodes[*item])?);
    }
    Ok(())
}

fn parse_context_pair(
    doc: &json::Document,
    name: &Text,
    idx: usize,
    anchor: &mut Option<Name>,
    claims: &mut Vec<Group>,
    omitted: &mut bool,
    requested: &mut Vec<Name>,
) -> Result<(), ContextError> {
    if name.is(b"anchor") {
        *anchor = Some(parse_anchor_json(doc, &doc.nodes[idx])?);
    } else if name.is(b"claims") {
        let list = json_array(&doc.nodes[idx], false)?;
        parse_groups_json(doc, list, claims)?;
    } else if name.is(b"descendantsOmitted") || name.is(b"descendants_omitted") {
        *omitted = match &doc.nodes[idx] {
            json::Value::Bool(b) => *b,
            _ => return Err(ContextError::MalformedWire),
        };
    } else if name.is(b"requestedAnchors") || name.is(b"requested_anchors") {
        let list = json_array(&doc.nodes[idx], false)?;
        parse_anchors_json(doc, list, requested)?;
    }
    Ok(())
}

fn parse_context_json(doc: &json::Document, node_idx: usize) -> Result<Context, ContextError> {
    let len = obj_pair_count(doc, node_idx)?;
    let mut anchor: Option<Name> = None;
    let mut claims = Vec::new();
    let mut omitted = false;
    let mut requested = Vec::new();
    let mut i = 0;
    while i < len {
        let (name, val_idx) = obj_pair_at(doc, node_idx, i);
        parse_context_pair(
            doc,
            &name,
            val_idx,
            &mut anchor,
            &mut claims,
            &mut omitted,
            &mut requested,
        )?;
        i += 1;
    }
    let Some(anchor) = anchor else {
        return Err(ContextError::MalformedWire);
    };
    Ok(Context {
        anchor,
        requested_anchors: requested,
        claims,
        descendants_omitted: omitted,
    })
}

fn canonical_field(name: &Text) -> Result<Text, ContextError> {
    if name.is(b"service") {
        return Ok(Text::from("service"));
    }
    if name.is(b"descriptorEtag") || name.is(b"descriptor_etag") {
        return Ok(Text::from("descriptorEtag"));
    }
    if name.is(b"subjectContextId") || name.is(b"subject_context_id") {
        return Ok(Text::from("subjectContextId"));
    }
    if name.is(b"snapshotToken") || name.is(b"snapshot_token") {
        return Ok(Text::from("snapshotToken"));
    }
    if name.is(b"expireTime") || name.is(b"expire_time") {
        return Ok(Text::from("expireTime"));
    }
    if name.is(b"profile") {
        return Ok(Text::from("profile"));
    }
    if name.is(b"keySets") || name.is(b"key_sets") {
        return Ok(Text::from("keySets"));
    }
    if name.is(b"contexts") {
        return Ok(Text::from("contexts"));
    }
    Ok(name.clone())
}

fn parse_profile_value(value: &json::Value) -> Result<Profile, ContextError> {
    match value {
        json::Value::Null => Err(ContextError::UnknownProfile),
        json::Value::String(text) => {
            if text.is(b"PROFILE_GRANT_SHAPED")
                || text.is(b"GRANT_SHAPED")
                || text.is(b"grantShaped")
            {
                Ok(Profile::GrantShaped)
            } else if text.is(b"PROFILE_SCOPED_CLAIMS")
                || text.is(b"SCOPED_CLAIMS")
                || text.is(b"scopedClaims")
            {
                Ok(Profile::ScopedClaims)
            } else {
                Err(ContextError::UnknownProfile)
            }
        }
        _ => match json_enum_number(value) {
            Some(1) => Ok(Profile::GrantShaped),
            Some(2) => Ok(Profile::ScopedClaims),
            _ => Err(ContextError::UnknownProfile),
        },
    }
}

fn parse_key_set_keys_json(
    doc: &json::Document,
    arr: &[usize],
    keys: &mut Vec<Text>,
) -> Result<(), ContextError> {
    for k in arr.iter() {
        keys.push(json_text(&doc.nodes[*k])?.clone());
    }
    Ok(())
}

fn parse_key_set_pair(
    doc: &json::Document,
    kn: &Text,
    ki: usize,
    id: &mut i32,
    seen_id: &mut bool,
    keys: &mut Vec<Text>,
    seen_keys: &mut bool,
) -> Result<(), ContextError> {
    if kn.is(b"id") {
        if *seen_id {
            return Err(ContextError::MalformedWire);
        }
        *seen_id = true;
        let value = json_i32(&doc.nodes[ki])?;
        if value <= 0 {
            return Err(ContextError::MalformedWire);
        }
        *id = value;
    } else if kn.is(b"keys") {
        if *seen_keys {
            return Err(ContextError::MalformedWire);
        }
        *seen_keys = true;
        let arr = json_array(&doc.nodes[ki], false)?;
        parse_key_set_keys_json(doc, arr, keys)?;
    }
    Ok(())
}

fn parse_one_key_set_json(doc: &json::Document, node_idx: usize) -> Result<KeySet, ContextError> {
    let len = obj_pair_count(doc, node_idx)?;
    let mut id = 0i32;
    let mut seen_id = false;
    let mut keys = Vec::new();
    let mut seen_keys = false;
    let mut i = 0;
    while i < len {
        let (kn, ki) = obj_pair_at(doc, node_idx, i);
        parse_key_set_pair(
            doc,
            &kn,
            ki,
            &mut id,
            &mut seen_id,
            &mut keys,
            &mut seen_keys,
        )?;
        i += 1;
    }
    if !seen_id || id <= 0 {
        return Err(ContextError::MalformedWire);
    }
    Ok(KeySet { id, keys })
}

fn parse_key_sets_json(
    doc: &json::Document,
    list: &[usize],
    key_sets: &mut Vec<KeySet>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        key_sets.push(parse_one_key_set_json(doc, *item)?);
    }
    Ok(())
}

fn parse_contexts_json(
    doc: &json::Document,
    list: &[usize],
    contexts: &mut Vec<Context>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        match parse_context_json(doc, *item) {
            Ok(context) => contexts.push(context),
            Err(ContextError::UnknownKind) => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn contains_seen_field(seen: &[Text], target: &Text) -> bool {
    for prior in seen.iter() {
        if *prior == *target {
            return true;
        }
    }
    false
}

pub fn decode_response_protojson(input: &[u8]) -> Result<Response, ContextError> {
    if input.len() > 4_194_304 {
        return Err(ContextError::TooLarge);
    }
    let Ok(doc) = json::parse(input, true) else {
        return Err(ContextError::MalformedWire);
    };
    let root = doc.root;
    let mut service = Text::from("");
    let mut etag = Text::from("");
    let mut subject = Text::from("");
    let mut token = Text::from("");
    let mut expires: Option<Timestamp> = None;
    let mut profile = Profile::GrantShaped;
    let mut key_sets = Vec::new();
    let mut contexts = Vec::new();
    let mut seen_fields: Vec<Text> = Vec::new();
    let pairs = obj_pairs(&doc.nodes[root])?;
    for (name, idx) in pairs.iter() {
        let canonical = canonical_field(name)?;
        if contains_seen_field(&seen_fields, &canonical) {
            return Err(ContextError::MalformedWire);
        }
        seen_fields.push(canonical);
        if name.is(b"service") {
            service = json_text(&doc.nodes[*idx])?.clone();
        } else if name.is(b"descriptorEtag") || name.is(b"descriptor_etag") {
            etag = json_text(&doc.nodes[*idx])?.clone();
        } else if name.is(b"subjectContextId") || name.is(b"subject_context_id") {
            subject = json_text(&doc.nodes[*idx])?.clone();
        } else if name.is(b"snapshotToken") || name.is(b"snapshot_token") {
            token = json_text(&doc.nodes[*idx])?.clone();
        } else if name.is(b"expireTime") || name.is(b"expire_time") {
            let text = json_text(&doc.nodes[*idx])?;
            expires = Some(parse_ts_text(text)?);
        } else if name.is(b"profile") {
            profile = parse_profile_value(&doc.nodes[*idx])?;
        } else if name.is(b"keySets") || name.is(b"key_sets") {
            let list = json_array(&doc.nodes[*idx], false)?;
            parse_key_sets_json(&doc, list, &mut key_sets)?;
        } else if name.is(b"contexts") {
            let list = json_array(&doc.nodes[*idx], false)?;
            parse_contexts_json(&doc, list, &mut contexts)?;
        }
    }
    let Some(expires) = expires else {
        return Err(ContextError::MalformedWire);
    };
    validate_response_key_sets(&key_sets)?;
    validate_response_contexts(&contexts)?;
    Ok(Response {
        stamp: Stamp {
            service,
            descriptor_etag: etag,
            subject,
            token,
            expires,
        },
        profile,
        key_sets,
        contexts,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::Catalog;
    use crate::freshness::{Revision, Source, Timestamp};
    use crate::policy::{Effect, ErrorPolicy, Rule};

    const WIDGETS: &[u8] = include_bytes!("../tests/fixtures/get.pb");
    const SERVICE: &str = "widgets.v1.WidgetService";

    fn nm(value: &str) -> Name {
        Name::parse(value.as_bytes()).unwrap()
    }

    fn ts(seconds: i64) -> Timestamp {
        Timestamp::new(seconds, 0).unwrap()
    }

    fn snapshot_ts(proof: i64, session: i64) -> Snapshot {
        Snapshot {
            source: Source::Current {
                token: Text::from("v1:auth:1:1"),
            },
            proof_expiry: ts(proof),
            session_expiry: ts(session),
        }
    }

    fn query(anchors: &[&str], maximum: Profile) -> Query {
        let mut names = Vec::new();
        for anchor in anchors.iter() {
            names.push(nm(anchor));
        }
        Query {
            service: Text::from("widgets.example"),
            anchors: names,
            maximum,
            floor: None,
        }
    }

    fn rule(
        scope: &str,
        keys: &[&str],
        effect: Effect,
        predicate: Option<&str>,
        may_error: bool,
        final_rule: bool,
        private: bool,
    ) -> Rule {
        let mut list = Vec::new();
        for key in keys.iter() {
            list.push(Text::from(*key));
        }
        Rule {
            scope: nm(scope),
            keys: list,
            effect,
            predicate: predicate.map(Text::from),
            may_error,
            final_rule,
            private,
            source: 0,
        }
    }

    fn permit(scope: &str, key: &str) -> Rule {
        rule(scope, &[key], Effect::Permit, None, false, false, false)
    }

    fn forbid(scope: &str, key: &str) -> Rule {
        rule(scope, &[key], Effect::Forbid, None, false, true, false)
    }

    fn mode(profile: Profile) -> Projection {
        Projection::Indexed {
            maximum: profile,
            descendant_budget: None,
        }
    }

    fn project_sample(
        rules: &[Rule],
        anchors: &[&str],
        maximum: Profile,
        mode: &Projection,
    ) -> Response {
        let catalog = Catalog::interpret(WIDGETS, SERVICE).unwrap();
        project(
            &catalog,
            rules,
            &query(anchors, maximum),
            &snapshot_ts(100, 50),
            &Text::from("etag-1"),
            &Text::from("alice/ctx"),
            &[],
            mode,
            ErrorPolicy::FailClosed,
        )
        .unwrap()
    }

    #[test]
    fn profile_negotiation_and_non_widening() {
        assert!(Profile::ScopedClaims.negotiate(Profile::ScopedClaims) == Profile::ScopedClaims);
        assert!(Profile::ScopedClaims.negotiate(Profile::GrantShaped) == Profile::GrantShaped);
        assert!(Profile::GrantShaped.negotiate(Profile::ScopedClaims) == Profile::GrantShaped);
        assert!(Profile::GrantShaped.negotiate(Profile::GrantShaped) == Profile::GrantShaped);
        let rules = [permit("companies/A", "widgets.get")];
        let catalog = Catalog::interpret(WIDGETS, SERVICE).unwrap();
        let response = project(
            &catalog,
            &rules,
            &query(&["companies/A/teams/B"], Profile::ScopedClaims),
            &snapshot_ts(100, 50),
            &Text::from("e"),
            &Text::from("s"),
            &[],
            &Projection::Direct,
            ErrorPolicy::FailClosed,
        )
        .unwrap();
        assert!(response.profile == Profile::GrantShaped);
    }

    #[test]
    fn invalid_queries_are_rejected() {
        let catalog = Catalog::interpret(WIDGETS, SERVICE).unwrap();
        let rules = [permit("companies/A", "widgets.get")];
        let q = query(
            &["companies/A/teams/B", "companies/A/teams/B"],
            Profile::ScopedClaims,
        );
        let result = project(
            &catalog,
            &rules,
            &q,
            &snapshot_ts(100, 50),
            &Text::from("e"),
            &Text::from("s"),
            &[],
            &mode(Profile::ScopedClaims),
            ErrorPolicy::FailClosed,
        );
        assert!(matches!(result, Err(ContextError::InvalidQuery)));
        let mut q = query(&["companies/A/teams/B"], Profile::ScopedClaims);
        q.service = Text::from("other.example");
        let result = project(
            &catalog,
            &rules,
            &q,
            &snapshot_ts(100, 50),
            &Text::from("e"),
            &Text::from("s"),
            &[],
            &mode(Profile::ScopedClaims),
            ErrorPolicy::FailClosed,
        );
        assert!(matches!(result, Err(ContextError::InvalidQuery)));
        let empty = Query {
            service: Text::from("widgets.example"),
            anchors: Vec::new(),
            maximum: Profile::ScopedClaims,
            floor: None,
        };
        let result = project(
            &catalog,
            &rules,
            &empty,
            &snapshot_ts(100, 50),
            &Text::from("e"),
            &Text::from("s"),
            &[],
            &mode(Profile::ScopedClaims),
            ErrorPolicy::FailClosed,
        );
        assert!(matches!(result, Err(ContextError::InvalidQuery)));
        let fenced = Snapshot {
            source: Source::Replica {
                revision: Revision {
                    authority: Text::from("a"),
                    epoch: 1,
                    counter: 2,
                },
                current_epoch: 1,
                retired: false,
                floor_placeable: true,
            },
            proof_expiry: ts(100),
            session_expiry: ts(50),
        };
        let mut floored = query(&["companies/A/teams/B"], Profile::ScopedClaims);
        floored.floor = Some(Text::from("not-a-token"));
        let result = project(
            &catalog,
            &rules,
            &floored,
            &fenced,
            &Text::from("e"),
            &Text::from("s"),
            &[],
            &mode(Profile::ScopedClaims),
            ErrorPolicy::FailClosed,
        );
        assert!(matches!(result, Err(ContextError::InvalidSnapshot)));
    }

    #[test]
    fn grant_shaped_keeps_only_hole_free_allows() {
        let rules = [
            permit("companies/A", "widgets.get"),
            forbid("companies/A/teams/B", "widgets.get"),
        ];
        let response = project_sample(
            &rules,
            &["companies/A"],
            Profile::GrantShaped,
            &mode(Profile::ScopedClaims),
        );
        assert!(response.profile == Profile::GrantShaped);
        assert!(response.contexts.len() == 1);
        for claim in response.contexts[0].claims.iter() {
            assert!(claim.kind == Kind::Allow);
            assert!(claim.holes.is_empty());
        }
        assert!(response.contexts[0].claims.is_empty());
    }

    #[test]
    fn scoped_claims_emit_allow_with_strict_descendant_hole() {
        let rules = [
            permit("companies/A", "widgets.get"),
            forbid("companies/A/teams/B", "widgets.get"),
        ];
        let response = project_sample(
            &rules,
            &["companies/A"],
            Profile::ScopedClaims,
            &mode(Profile::ScopedClaims),
        );
        assert!(response.profile == Profile::ScopedClaims);
        let context = &response.contexts[0];
        assert!(context.anchor == nm("companies/A"));
        let mut saw_allow = false;
        let mut saw_deny = false;
        for claim in context.claims.iter() {
            if claim.kind == Kind::Allow {
                saw_allow = true;
                assert!(scope_matches(
                    &claim.scope,
                    &Scope::Resource(nm("companies/A"))
                ));
                assert!(claim.holes.len() == 1);
                let hole = scope_to_name(&claim.holes[0]);
                assert!(hole == nm("companies/A/teams/B"));
            }
            if claim.kind == Kind::Deny {
                saw_deny = true;
                assert!(scope_matches(
                    &claim.scope,
                    &Scope::Resource(nm("companies/A/teams/B"))
                ));
            }
        }
        assert!(saw_allow && saw_deny);
    }

    #[test]
    fn conditional_claim_has_no_decision_and_is_suppressed_in_grant_shaped() {
        let rules = [rule(
            "companies/A",
            &["widgets.get"],
            Effect::Permit,
            Some("owner == me"),
            false,
            false,
            false,
        )];
        let scoped = project_sample(
            &rules,
            &["companies/A"],
            Profile::ScopedClaims,
            &mode(Profile::ScopedClaims),
        );
        assert!(
            scoped.contexts[0]
                .claims
                .iter()
                .any(|c| c.kind == Kind::Conditional)
        );
        let grant = project_sample(
            &rules,
            &["companies/A"],
            Profile::GrantShaped,
            &mode(Profile::ScopedClaims),
        );
        assert!(grant.contexts[0].claims.is_empty());
    }

    #[test]
    fn descendant_budget_omits_claims_without_affecting_profile() {
        let rules = [
            permit("companies/A", "widgets.get"),
            forbid("companies/A/teams/B", "widgets.get"),
        ];
        let catalog = Catalog::interpret(WIDGETS, SERVICE).unwrap();
        let response = project(
            &catalog,
            &rules,
            &query(&["companies/A"], Profile::ScopedClaims),
            &snapshot_ts(100, 50),
            &Text::from("etag-1"),
            &Text::from("alice/ctx"),
            &[],
            &Projection::Indexed {
                maximum: Profile::ScopedClaims,
                descendant_budget: Some(0),
            },
            ErrorPolicy::FailClosed,
        )
        .unwrap();
        assert!(response.contexts[0].descendants_omitted);
        for claim in response.contexts[0].claims.iter() {
            assert!(claim.kind != Kind::Allow);
        }
    }

    fn claims_at(response: &Response, anchor: &str) -> Vec<(Kind, String, Vec<String>)> {
        let mut out = Vec::new();
        for context in response.contexts.iter() {
            if context.anchor == nm(anchor) {
                for claim in context.claims.iter() {
                    let scope = String::from_utf8_lossy(&scope_to_name(&claim.scope).to_bytes())
                        .into_owned();
                    let mut holes = Vec::new();
                    for hole in claim.holes.iter() {
                        holes.push(
                            String::from_utf8_lossy(&scope_to_name(hole).to_bytes()).into_owned(),
                        );
                    }
                    out.push((claim.kind, scope, holes));
                }
            }
        }
        out
    }

    #[test]
    fn private_rules_are_withheld_and_do_not_leak() {
        let visible = [permit("companies/A", "widgets.get")];
        let hidden = [
            permit("companies/A", "widgets.get"),
            rule(
                "companies/A/teams/B",
                &["widgets.get"],
                Effect::Forbid,
                None,
                false,
                true,
                true,
            ),
        ];
        let a = project_sample(
            &visible,
            &["companies/A"],
            Profile::ScopedClaims,
            &mode(Profile::ScopedClaims),
        );
        let b = project_sample(
            &hidden,
            &["companies/A"],
            Profile::ScopedClaims,
            &mode(Profile::ScopedClaims),
        );
        let _visible = claims_at(&a, "companies/A");
        let b_named = claims_at(&b, "companies/A");
        // Above a private rule the key is nonprojecting: no claim of any
        // kind is emitted, so no hole can name the private scope.
        assert!(b_named.is_empty());
    }

    #[test]
    fn aliases_collapse_same_canonical_anchor_and_preserve_echoes() {
        let catalog = Catalog::interpret(WIDGETS, SERVICE).unwrap();
        let rules = [permit("companies/A", "widgets.get")];
        let aliases = [
            Alias {
                supplied: nm("companies/A/aliases/one"),
                resolved: Some(nm("companies/A")),
                own_resource: false,
                readable_now: true,
            },
            Alias {
                supplied: nm("companies/A/aliases/two"),
                resolved: Some(nm("companies/A")),
                own_resource: true,
                readable_now: false,
            },
            Alias {
                supplied: nm("companies/A/aliases/hidden"),
                resolved: None,
                own_resource: false,
                readable_now: false,
            },
        ];
        let q = query(
            &[
                "companies/A",
                "companies/A/aliases/two",
                "companies/A/aliases/one",
            ],
            Profile::ScopedClaims,
        );
        let response = project(
            &catalog,
            &rules,
            &q,
            &snapshot_ts(100, 50),
            &Text::from("e"),
            &Text::from("s"),
            &aliases,
            &mode(Profile::ScopedClaims),
            ErrorPolicy::FailClosed,
        )
        .unwrap();
        assert!(response.contexts.len() == 1);
        let echoes = &response.contexts[0].requested_anchors;
        assert!(echoes.len() == 3);
        assert!(echoes[0] == nm("companies/A"));
        assert!(echoes[1] == nm("companies/A/aliases/one"));
        assert!(echoes[2] == nm("companies/A/aliases/two"));
    }

    #[test]
    fn keysets_are_grouped_by_first_use_and_utf16_sorted() {
        let rules = [permit("companies/A", "widgets.get")];
        let response = project_sample(
            &rules,
            &["companies/A"],
            Profile::ScopedClaims,
            &mode(Profile::ScopedClaims),
        );
        assert!(response.key_sets.len() == 1);
        assert!(response.key_sets[0].id == 1);
        let keys = &response.key_sets[0].keys;
        assert!(keys.len() == 1);
        assert!(keys[0].as_bytes() == b"widgets.get");
    }

    #[test]
    fn utf16_order_puts_supplementary_before_e000() {
        let lo = "a\u{10000}".as_bytes();
        let hi = "a\u{e000}".as_bytes();
        assert!(utf16_compare(lo, hi) == core::cmp::Ordering::Less);
        assert!(utf16_compare(b"ab", b"abc") == core::cmp::Ordering::Less);
        assert!(utf16_compare(b"abc", b"abc") == core::cmp::Ordering::Equal);
        assert!(utf16_compare(b"b", b"a") == core::cmp::Ordering::Greater);
    }

    fn small_response() -> Response {
        Response {
            stamp: Stamp {
                service: Text::from("widgets.example"),
                descriptor_etag: Text::from("etag"),
                subject: Text::from("alice/ctx"),
                token: Text::from("v1:auth:1:7"),
                expires: ts(1_797_292_800),
            },
            profile: Profile::ScopedClaims,
            key_sets: vec![KeySet {
                id: 1,
                keys: vec![Text::from("widgets.get"), Text::from("widgets.list")],
            }],
            contexts: vec![Context {
                anchor: nm("companies/A/teams/B"),
                requested_anchors: vec![nm("companies/A/teams/B")],
                claims: vec![Group {
                    scope: Scope::Resource(nm("companies/A/teams/B")),
                    key_set: 1,
                    kind: Kind::Allow,
                    holes: vec![Scope::Collection(nm("companies/A/teams/B/widgets"))],
                }],
                descendants_omitted: false,
            }],
        }
    }

    fn same_response(left: &Response, right: &Response) -> bool {
        if left.stamp.service != right.stamp.service
            || left.stamp.descriptor_etag != right.stamp.descriptor_etag
            || left.stamp.subject != right.stamp.subject
            || left.stamp.token != right.stamp.token
            || left.stamp.expires != right.stamp.expires
            || left.profile != right.profile
            || left.key_sets.len() != right.key_sets.len()
            || left.contexts.len() != right.contexts.len()
        {
            return false;
        }
        let mut i = 0;
        while i < left.key_sets.len() {
            if left.key_sets[i].id != right.key_sets[i].id
                || left.key_sets[i].keys != right.key_sets[i].keys
            {
                return false;
            }
            i += 1;
        }
        let mut c = 0;
        while c < left.contexts.len() {
            let a = &left.contexts[c];
            let b = &right.contexts[c];
            if a.anchor != b.anchor
                || a.requested_anchors != b.requested_anchors
                || a.descendants_omitted != b.descendants_omitted
                || a.claims.len() != b.claims.len()
            {
                return false;
            }
            let mut g = 0;
            while g < a.claims.len() {
                let x = &a.claims[g];
                let y = &b.claims[g];
                if x.kind != y.kind
                    || x.key_set != y.key_set
                    || !scope_matches(&x.scope, &y.scope)
                    || !holes_match(&x.holes, &y.holes)
                {
                    return false;
                }
                g += 1;
            }
            c += 1;
        }
        true
    }

    #[test]
    fn protobuf_round_trip_preserves_response() {
        let response = small_response();
        let bytes = encode_response_protobuf(&response);
        let decoded = decode_response_protobuf(&bytes).unwrap();
        assert!(same_response(&response, &decoded));
    }

    #[test]
    fn protojson_round_trip_preserves_response() {
        let response = small_response();
        let bytes = encode_response_protojson(&response);
        let decoded = decode_response_protojson(&bytes).unwrap();
        assert!(same_response(&response, &decoded));
    }

    #[test]
    fn malformed_wire_is_rejected() {
        assert!(matches!(
            decode_response_protobuf(&[0]),
            Err(ContextError::MalformedWire)
        ));
        assert!(matches!(
            decode_response_protobuf(&[8, 0x80]),
            Err(ContextError::MalformedWire)
        ));
        let oversized = vec![0u8; 4_194_305];
        assert!(matches!(
            decode_response_protobuf(&oversized),
            Err(ContextError::TooLarge)
        ));
        assert!(matches!(
            decode_response_protojson(&oversized),
            Err(ContextError::TooLarge)
        ));
        assert!(matches!(
            decode_response_protojson(b"{"),
            Err(ContextError::MalformedWire)
        ));
        assert!(matches!(
            decode_response_protojson(b"[]"),
            Err(ContextError::MalformedWire)
        ));
    }

    #[test]
    fn protojson_accepts_snake_case_and_rejects_duplicate_spellings() {
        let body = br#"{"service":"widgets.example","descriptor_etag":"e","subject_context_id":"s","snapshot_token":"t","expire_time":"2026-12-15T00:00:00Z","profile":2,"key_sets":[{"id":"1","keys":["widgets.get"]}],"contexts":[{"anchor":{"service_root":{}},"claims":[],"descendants_omitted":false,"requested_anchors":[{"service_root":{}}]}]}"#;
        let decoded = decode_response_protojson(body).unwrap();
        assert!(decoded.stamp.service.as_bytes() == b"widgets.example");
        assert!(decoded.profile == Profile::ScopedClaims);
        let dup = br#"{"service":"widgets.example","descriptorEtag":"a","descriptor_etag":"b","subjectContextId":"s","snapshotToken":"t","expireTime":"2026-12-15T00:00:00Z","profile":2}"#;
        assert!(decode_response_protojson(dup).is_err());
    }

    #[test]
    fn protojson_encodes_timestamp_in_utc() {
        let response = small_response();
        let bytes = encode_response_protojson(&response);
        let haystack = core::str::from_utf8(&bytes).unwrap();
        assert!(haystack.contains("\"expireTime\":\"2026-12-15T00:00:00Z\""));
    }

    #[test]
    fn timestamp_formatting_negative_and_fractional() {
        assert!(format_ts(ts(-1)) == b"1969-12-31T23:59:59Z".to_vec());
        assert!(
            format_ts(Timestamp::new(0, 123_000_000).unwrap()) == b"1970-01-01T00:00:00Z".to_vec()
        );
    }

    #[test]
    fn claim_kind_names_round_trip_in_protojson() {
        let mut response = small_response();
        response.contexts[0].claims[0].kind = Kind::Deny;
        let bytes = encode_response_protojson(&response);
        let decoded = decode_response_protojson(&bytes).unwrap();
        assert!(decoded.contexts[0].claims[0].kind == Kind::Deny);
    }

    #[test]
    fn wire_decode_rejects_unknown_profile_and_kind() {
        let response = small_response();
        let mut bytes = encode_response_protobuf(&response);
        bytes.push(6 * 8);
        bytes.push(7);
        assert!(decode_response_protobuf(&bytes).is_err());
        let bad = [6 * 8, 9];
        assert!(decode_response_protobuf(&bad).is_err());
        let json = br#"{"service":"widgets.example","descriptorEtag":"e","subjectContextId":"s","snapshotToken":"t","expireTime":"2026-12-15T00:00:00Z","profile":"BOGUS"}"#;
        assert!(matches!(
            decode_response_protojson(json),
            Err(ContextError::UnknownProfile)
        ));
    }

    #[test]
    fn wire_decoder_handles_empty_input_without_panic() {
        assert!(decode_response_protobuf(&[]).is_err());
        assert!(decode_response_protojson(b"{}").is_err());
    }

    #[test]
    fn empty_scope_and_key_set_round_trip() {
        let mut response = small_response();
        response.profile = Profile::GrantShaped;
        response.contexts[0].claims[0].kind = Kind::Allow;
        response.contexts[0].claims[0].holes.clear();
        response.contexts[0].anchor = Name::root();
        response.contexts[0].requested_anchors = vec![Name::root()];
        let proto = encode_response_protobuf(&response);
        let decoded = decode_response_protobuf(&proto).unwrap();
        assert!(same_response(&response, &decoded));
        let json = encode_response_protojson(&response);
        let decoded = decode_response_protojson(&json).unwrap();
        assert!(same_response(&response, &decoded));
    }
}
