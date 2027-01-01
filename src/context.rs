//! Permission contexts (§§3.5–3.8, 4.1). Policy projection and receipt share
//! the region geometry. Grouping is a wire concern, not a policy decision.

use crate::alias::{self, Alias};
use crate::descriptor::{Catalog, Key};
use crate::freshness::{FenceError, Source, Timestamp};
use crate::policy::Boundary;
use crate::policy::{self, Rule};
use crate::server::cache::{self, SharedProof};
use crate::{Name, Pattern, Region};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Allow,
    Deny,
    Conditional,
}

/// Direct projection is complete and cannot take a withholding budget.
pub enum Projection {
    /// Enforce declarations without exposing any context endpoint.
    Declarations,
    Direct,
    Indexed {
        maximum: Profile,
        descendant_budget: Option<usize>,
    },
}

impl Projection {
    pub(crate) fn profile(&self, requested: Profile) -> Profile {
        match self {
            Self::Direct | Self::Declarations => Profile::GrantShaped,
            Self::Indexed { maximum, .. } => maximum.negotiate(requested),
        }
    }

    pub(crate) fn is_direct(&self) -> bool {
        matches!(self, Self::Direct)
    }
}

/// Untrusted query. Validate the logical service, every anchor, and the
/// floor against the selected deployment before using it.
pub struct Query {
    pub service: String,
    pub anchors: Vec<Name>,
    pub maximum: Profile,
    pub floor: Option<String>,
}

/// Trusted, coherent snapshot attested by the host. Neither deadline nor
/// issuance authority comes from the query.
pub struct Snapshot {
    pub source: Source,
    pub proof_expiry: Timestamp,
    pub session_expiry: Timestamp,
}

impl Snapshot {
    /// Never reuse a proof past its own deadline or the caller's session.
    pub fn expires(&self) -> Timestamp {
        self.proof_expiry.earlier(self.session_expiry)
    }

    pub(crate) fn token(&self, query: &Query) -> Result<String, ContextError> {
        let floor = match &query.floor {
            Some(token) => Some(token.as_str()),
            None => None,
        };
        match self.source.fence(floor) {
            Ok(token) => Ok(String::from(token.as_str())),
            Err(FenceError::InvalidFloor) => Err(ContextError::InvalidSnapshot),
            Err(FenceError::Unavailable) => Err(ContextError::Unavailable),
        }
    }
}

#[derive(Clone)]
pub struct Stamp {
    pub service: String,
    pub descriptor_etag: String,
    pub subject: String,
    pub token: String,
    pub expires: Timestamp,
}

#[derive(Clone)]
pub struct KeySet {
    pub id: i32,
    pub keys: Vec<String>,
}

#[derive(Clone)]
pub enum Scope {
    Root,
    Resource(Name),
    Collection(Name),
}

#[derive(Clone)]
pub struct Group {
    pub scope: Scope,
    pub key_set: i32,
    pub kind: Kind,
    pub holes: Vec<Scope>,
}

#[derive(Clone)]
pub struct Context {
    pub anchor: Name,
    pub requested_anchors: Vec<Name>,
    pub claims: Vec<Group>,
    pub descendants_omitted: bool,
}

/// The response on the wire. A client must check the envelope, the key
/// table and each context before any of these claims become evidence.
#[derive(Clone)]
pub struct Response {
    pub stamp: Stamp,
    pub profile: Profile,
    pub key_sets: Vec<KeySet>,
    pub contexts: Vec<Context>,
    /// Contexts that were received but dropped as malformed. A snapshot with
    /// any is incomplete, whatever the others say.
    pub discarded: usize,
}

/// Failure to project or decode permission contexts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ContextError {
    /// The service enforces declarations but does not offer advice.
    Disabled,
    InvalidQuery,
    /// The server's own policy or alias data is malformed. Nothing about the
    /// request caused this, so it is not the caller's error.
    Fault,
    /// The caller's snapshot floor is not a token this server issues. The
    /// request is wrong (`INVALID_ARGUMENT`).
    InvalidSnapshot,
    /// This replica is retired, on a superseded epoch, or behind the caller's
    /// snapshot floor. Another replica may answer (`UNAVAILABLE`, §3.8).
    Unavailable,
    MalformedWire,
    TooLarge,
    InvalidUtf8,
    UnknownProfile,
    /// One context is malformed. Decoders drop it and count it, so this never
    /// fails a whole response (§4.4).
    InvalidContext,
}

impl core::fmt::Display for ContextError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Disabled => "permission contexts are disabled",
            Self::InvalidQuery => "invalid permission context query",
            Self::Fault => "permission context source failed",
            Self::InvalidSnapshot => "invalid snapshot floor",
            Self::Unavailable => "snapshot unavailable",
            Self::MalformedWire => "malformed permission context message",
            Self::TooLarge => "permission context message exceeds the byte limit",
            Self::InvalidUtf8 => "permission context string is not UTF-8",
            Self::UnknownProfile => "unsupported permission context profile",
            Self::InvalidContext => "invalid claims for an anchor",
        })
    }
}

impl core::error::Error for ContextError {}

// Valid UTF-8 and UTF-16 sort scalars identically except that UTF-16
// surrogate pairs precede U+E000..U+FFFF. At the first differing byte
// this moves the four-byte lead range ahead of EE and EF. Continuations
// are never reordered. No auxiliary buffers or transcoding are needed.
fn utf16_rank(byte: u8) -> u8 {
    match byte {
        0xee | 0xef => byte + 5,
        0xf0..=0xf4 => byte - 2,
        _ => byte,
    }
}

pub(crate) fn utf16_compare(left: &str, right: &str) -> core::cmp::Ordering {
    let a = left.as_bytes();
    let b = right.as_bytes();
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return if utf16_rank(a[i]) < utf16_rank(b[i]) {
                core::cmp::Ordering::Less
            } else {
                core::cmp::Ordering::Greater
            };
        }
        i += 1;
    }
    if a.len() < b.len() {
        core::cmp::Ordering::Less
    } else if a.len() > b.len() {
        core::cmp::Ordering::Greater
    } else {
        core::cmp::Ordering::Equal
    }
}

fn name_order(left: &Name, right: &Name) -> core::cmp::Ordering {
    utf16_compare(left.as_str(), right.as_str())
}

pub(crate) fn insert_sorted_text(list: &mut Vec<String>, value: &String) {
    let mut out = Vec::new();
    let mut inserted = false;
    let mut i = 0;
    while i < list.len() {
        let order = utf16_compare(&list[i], value);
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

fn region_nonempty(key: &Key, scope: &Name, holes: &[Scope]) -> bool {
    let mut excluded = Vec::new();
    for hole in holes {
        excluded.push(scope_to_name(hole));
    }
    let region = Region {
        scope: scope.clone(),
        holes: excluded,
    };
    for pattern in key.patterns() {
        if region.intersects(pattern) {
            return true;
        }
    }
    false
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

fn cell_kind(rules: &[Rule], key: &String, scope: &Name) -> Kind {
    let mut permit = false;
    let mut sure = false;
    let mut forbid = false;
    let mut final_forbid = false;
    for rule in rules {
        if rule.selects(key) && rule.scope.covers(scope) {
            add_evidence(&mut permit, &mut sure, &mut forbid, &mut final_forbid, rule);
        }
    }
    classify(permit, sure, forbid, final_forbid)
}

fn descendant_scopes(rules: &[Rule], key: &String, anchor: &Name) -> Vec<Name> {
    let mut out = Vec::new();
    for rule in rules {
        if rule.selects(key) && rule.scope != *anchor && anchor.covers(&rule.scope) {
            insert_sorted_name(&mut out, &rule.scope);
        }
    }
    out
}

fn scope_kind_for(catalog: &Catalog, name: &Name) -> Scope {
    if name.is_root() {
        Scope::Root
    } else if catalog.is_collection(name) {
        Scope::Collection(name.clone())
    } else {
        Scope::Resource(name.clone())
    }
}

/// Build the hole-free/bounded partition for one key at one anchor.
fn project_key(
    catalog: &Catalog,
    rules: &[Rule],
    key: &String,
    anchor: &Name,
    profile: Profile,
    budget: Option<usize>,
) -> (Vec<(Kind, Name, Vec<Scope>)>, bool) {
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
        let kind = cell_kind(rules, key, &names[i]);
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
        if let Some(entry) = catalog.key(key) {
            if region_nonempty(entry, &cells[idx].name, &holes) {
                if profile == Profile::GrantShaped {
                    if cells[idx].kind == Kind::Allow && holes.is_empty() {
                        out.push((cells[idx].kind, cells[idx].name.clone(), holes));
                    }
                } else {
                    out.push((cells[idx].kind, cells[idx].name.clone(), holes));
                }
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

fn is_indirect(aliases: &[Alias], anchor: &Name) -> bool {
    alias::resolve(alias::Aliases::Verified(aliases), anchor.segments()).indirect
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
        if !anchor.is_root() && !catalog.is_resource(anchor) && !is_indirect(aliases, anchor) {
            return Err(ContextError::InvalidQuery);
        }
        if seen.contains(anchor) {
            return Err(ContextError::InvalidQuery);
        }
        seen.push(anchor.clone());
        i += 1;
    }
    Ok(())
}

/// Check a query against the service alone, and return the service it names.
pub(crate) fn validate_query(
    catalog: &Catalog,
    query: &Query,
    aliases: &[Alias],
) -> Result<String, ContextError> {
    let Some(service) = catalog.api_service() else {
        return Err(ContextError::InvalidQuery);
    };
    if query.service != service || query.anchors.is_empty() || query.anchors.len() > 1024 {
        return Err(ContextError::InvalidQuery);
    }
    validate_query_anchors(catalog, &query.anchors, aliases)?;
    Ok(String::from(service))
}

pub(crate) fn project(
    catalog: &Catalog,
    rules: &[Rule],
    query: &Query,
    snapshot: &Snapshot,
    etag: &String,
    subject: &String,
    aliases: &[Alias],
    mode: &Projection,
    boundaries: &[Boundary],
    basis: &String,
    proofs: &[SharedProof],
    now: Timestamp,
) -> Result<(Response, Vec<usize>), ContextError> {
    let service = validate_query(catalog, query, aliases)?;
    if !alias::Aliases::Verified(aliases).valid_for_catalog(catalog) {
        return Err(ContextError::Fault);
    }
    let token = snapshot.token(query)?;
    let mut expires = snapshot.expires();
    let profile = mode.profile(query.maximum);
    let budget = match mode {
        Projection::Declarations => return Err(ContextError::Disabled),
        Projection::Direct => None,
        Projection::Indexed {
            descendant_budget, ..
        } => *descendant_budget,
    };
    let resolved = resolve_anchors(catalog, &query.anchors, aliases)?;
    let mut contexts: Vec<Context> = Vec::new();
    let mut key_sets: Vec<KeySet> = Vec::new();
    let mut computed = Vec::new();
    for (anchor, requested) in resolved.iter() {
        if let Some(i) = cache::find(proofs, basis, anchor, now) {
            let proof = &proofs[i];
            expires = expires.earlier(proof.expires());
            contexts.push(Context {
                anchor: anchor.clone(),
                requested_anchors: requested.to_vec(),
                claims: renumber(proof.claims(), proof.key_sets(), &mut key_sets),
                descendants_omitted: false,
            });
            continue;
        }
        computed.push(contexts.len());
        let context = project_context(
            catalog,
            rules,
            boundaries,
            anchor,
            requested,
            profile,
            budget,
            &mut key_sets,
        );
        contexts.push(context);
    }
    let response = Response {
        stamp: Stamp {
            service,
            descriptor_etag: etag.clone(),
            subject: subject.clone(),
            token,
            expires,
        },
        profile,
        key_sets,
        contexts,
        discarded: 0,
    };
    Ok((response, computed))
}

/// The same claims, with their key sets numbered in another table.
pub(crate) fn renumber(claims: &[Group], from: &[KeySet], into: &mut Vec<KeySet>) -> Vec<Group> {
    let mut out = Vec::new();
    for claim in claims {
        let key_set = match find_key_set(from, claim.key_set) {
            Some(i) => key_set_id(into, &from[i].keys),
            None => continue,
        };
        out.push(Group {
            scope: claim.scope.clone(),
            key_set,
            kind: claim.kind,
            holes: claim.holes.clone(),
        });
    }
    out
}

fn find_key_set(key_sets: &[KeySet], id: i32) -> Option<usize> {
    let mut i = 0;
    while i < key_sets.len() {
        if key_sets[i].id == id {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The canonical anchors that a reply to this query has contexts for, in
/// order, each with the names that asked for it.
pub(crate) fn anchors(
    catalog: &Catalog,
    query: &Query,
    aliases: &[Alias],
    mode: &Projection,
) -> Result<Vec<(Name, Vec<Name>)>, ContextError> {
    if matches!(mode, Projection::Declarations) {
        return Err(ContextError::Disabled);
    }
    validate_query(catalog, query, aliases)?;
    if !alias::Aliases::Verified(aliases).valid_for_catalog(catalog) {
        return Err(ContextError::Fault);
    }
    resolve_anchors(catalog, &query.anchors, aliases)
}

/// The canonical anchor, or none when a prefix resolves to nothing or to a
/// resource the caller cannot see (§3.4).
fn resolve_anchor(
    catalog: &Catalog,
    requested: &Name,
    aliases: &[Alias],
) -> Result<Option<Name>, ContextError> {
    let resolution = alias::resolve(alias::Aliases::Verified(aliases), requested.segments());
    if !resolution.missing.is_empty() || !resolution.visible {
        return Ok(None);
    }
    if !resolution.indirect {
        return Ok(Some(requested.clone()));
    }
    match Name::parse(&alias::join(&resolution.segments)) {
        Ok(name) if alias::valid_canonical(catalog, &name) => Ok(Some(name)),
        _ => Err(ContextError::Fault),
    }
}

fn resolve_anchors(
    catalog: &Catalog,
    anchors: &[Name],
    aliases: &[Alias],
) -> Result<Vec<(Name, Vec<Name>)>, ContextError> {
    let mut out: Vec<(Name, Vec<Name>)> = Vec::new();
    for requested in anchors.iter() {
        let Some(canonical) = resolve_anchor(catalog, requested, aliases)? else {
            continue;
        };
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
                if !out[index].1.contains(requested) {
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
    boundaries: &[Boundary],
    anchor: &Name,
    requested: &[Name],
    profile: Profile,
    budget: Option<usize>,
    key_sets: &mut Vec<KeySet>,
) -> Context {
    let mut claims: Vec<Group> = Vec::new();
    let mut forms: Vec<(Scope, Kind, Vec<Scope>)> = Vec::new();
    let mut form_keys: Vec<Vec<String>> = Vec::new();
    let mut omitted = false;
    let region = Pattern::exactly(anchor);
    for key in catalog.keys().iter() {
        let name = &key.permission.key;
        if !key.reaches(anchor) {
            continue;
        }
        if policy::private_below(boundaries, name, &region)
            || key_has_private_rule(rules, name, anchor)
        {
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
    form_keys: &mut Vec<Vec<String>>,
    scope: Scope,
    kind: Kind,
    holes: Vec<Scope>,
    key: &String,
) {
    let mut i = 0;
    while i < forms.len() {
        if scope_matches(&forms[i].0, &scope)
            && forms[i].1 == kind
            && holes_match(&forms[i].2, &holes)
        {
            if !form_keys[i].contains(key) {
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

fn sort_dedup_texts(keys: &mut Vec<String>) {
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    while i < keys.len() {
        insert_sorted_text(&mut out, &keys[i]);
        i += 1;
    }
    *keys = out;
}

fn key_set_id(key_sets: &mut Vec<KeySet>, keys: &[String]) -> i32 {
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

/// A rule the caller may not name without a declared boundary is an invalid
/// policy state. Claim nothing above it, nor below it when its answer can
/// change with a row (§3.6).
fn key_has_private_rule(rules: &[Rule], key: &String, anchor: &Name) -> bool {
    for rule in rules.iter() {
        if !rule.hidden || !rule.selects(key) {
            continue;
        }
        if rule.scope.covers(anchor) {
            if rule.predicate.is_some() || rule.may_error {
                return true;
            }
        } else if anchor.covers(&rule.scope) {
            return true;
        }
    }
    false
}

mod codec;
pub(crate) use codec::push_i32_decimal;
pub(crate) use codec::validate_response_key_sets;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::Catalog;
    use crate::freshness::{Revision, Source, Timestamp};
    use crate::policy::{Effect, Rule};

    const WIDGETS: &[u8] = include_bytes!("../tests/fixtures/get.pb");
    const SERVICE: &str = "widgets.v1.WidgetService";

    fn nm(value: &str) -> Name {
        Name::parse(value).unwrap()
    }

    fn ts(seconds: i64) -> Timestamp {
        Timestamp::new(seconds, 0).unwrap()
    }

    fn snapshot_ts(proof: i64, session: i64) -> Snapshot {
        Snapshot {
            source: Source::current("v1:auth:1:1").unwrap(),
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
            service: String::from("widgets.example"),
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
            list.push(String::from(*key));
        }
        Rule {
            scope: nm(scope),
            hidden: private,
            keys: list,
            effect,
            predicate: predicate.map(String::from),
            may_error,
            final_rule,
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
        answer(rules, &query(anchors, maximum), &snapshot_ts(100, 50), mode).unwrap()
    }

    fn answer(
        rules: &[Rule],
        query: &Query,
        snapshot: &Snapshot,
        mode: &Projection,
    ) -> Result<Response, ContextError> {
        let catalog = Catalog::interpret(WIDGETS, SERVICE).unwrap();
        let none = String::new();
        let etag = String::from("etag-1");
        let subject = String::from("alice/ctx");
        let (response, _) = project(
            &catalog,
            rules,
            query,
            snapshot,
            &etag,
            &subject,
            &[],
            mode,
            &[],
            &none,
            &[],
            ts(0),
        )?;
        Ok(response)
    }

    #[test]
    fn profile_negotiation_and_non_widening() {
        assert!(Profile::ScopedClaims.negotiate(Profile::ScopedClaims) == Profile::ScopedClaims);
        assert!(Profile::ScopedClaims.negotiate(Profile::GrantShaped) == Profile::GrantShaped);
        assert!(Profile::GrantShaped.negotiate(Profile::ScopedClaims) == Profile::GrantShaped);
        assert!(Profile::GrantShaped.negotiate(Profile::GrantShaped) == Profile::GrantShaped);
        let rules = [permit("companies/A", "widgets.get")];
        let response = answer(
            &rules,
            &query(&["companies/A/teams/B"], Profile::ScopedClaims),
            &snapshot_ts(100, 50),
            &Projection::Direct,
        )
        .unwrap();
        assert!(response.profile == Profile::GrantShaped);
    }

    #[test]
    fn invalid_queries_are_rejected() {
        let rules = [permit("companies/A", "widgets.get")];
        let q = query(
            &["companies/A/teams/B", "companies/A/teams/B"],
            Profile::ScopedClaims,
        );
        let result = answer(
            &rules,
            &q,
            &snapshot_ts(100, 50),
            &mode(Profile::ScopedClaims),
        );
        assert!(matches!(result, Err(ContextError::InvalidQuery)));
        let mut q = query(&["companies/A/teams/B"], Profile::ScopedClaims);
        q.service = String::from("other.example");
        let result = answer(
            &rules,
            &q,
            &snapshot_ts(100, 50),
            &mode(Profile::ScopedClaims),
        );
        assert!(matches!(result, Err(ContextError::InvalidQuery)));
        let empty = Query {
            service: String::from("widgets.example"),
            anchors: Vec::new(),
            maximum: Profile::ScopedClaims,
            floor: None,
        };
        let result = answer(
            &rules,
            &empty,
            &snapshot_ts(100, 50),
            &mode(Profile::ScopedClaims),
        );
        assert!(matches!(result, Err(ContextError::InvalidQuery)));
        let fenced = Snapshot {
            source: Source::replica(
                Revision::new("a", 1, 2).unwrap(),
                1,
                crate::freshness::ReplicaState::Active,
            )
            .unwrap(),
            proof_expiry: ts(100),
            session_expiry: ts(50),
        };
        let mut floored = query(&["companies/A/teams/B"], Profile::ScopedClaims);
        floored.floor = Some(String::from("not-a-token"));
        let result = answer(&rules, &floored, &fenced, &mode(Profile::ScopedClaims));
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
        let mode = Projection::Indexed {
            maximum: Profile::ScopedClaims,
            descendant_budget: Some(0),
        };
        let response = project_sample(&rules, &["companies/A"], Profile::ScopedClaims, &mode);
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
                    let scope = scope_to_name(&claim.scope).into_string();
                    let mut holes = Vec::new();
                    for hole in claim.holes.iter() {
                        holes.push(scope_to_name(hole).into_string());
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
            Alias::Resolved {
                supplied: nm("companies/A/aliases/one"),
                target: nm("companies/A"),
                visibility: crate::server::Visibility::Readable,
            },
            Alias::Resolved {
                supplied: nm("companies/A/aliases/two"),
                target: nm("companies/A"),
                visibility: crate::server::Visibility::OwnResource,
            },
            Alias::Missing {
                supplied: nm("companies/A/aliases/hidden"),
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
        let (response, _) = project(
            &catalog,
            &rules,
            &q,
            &snapshot_ts(100, 50),
            &String::from("e"),
            &String::from("s"),
            &aliases,
            &mode(Profile::ScopedClaims),
            &[],
            &String::new(),
            &[],
            ts(0),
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
    fn wire_order_agrees_with_utf16_at_every_encoding_boundary() {
        let cases = [
            "",
            "a",
            "a\u{7f}",
            "a\u{80}",
            "ai",
            "aé",
            "a\u{7ff}",
            "a\u{800}",
            "a\u{d7ff}",
            "a\u{10000}",
            "a\u{10ffff}",
            "a\u{e000}",
            "a\u{ffff}",
            "b",
        ];
        for left in cases {
            for right in cases {
                assert_eq!(
                    utf16_compare(left, right),
                    left.encode_utf16().cmp(right.encode_utf16())
                );
            }
        }
    }

    fn small_response() -> Response {
        Response {
            stamp: Stamp {
                service: String::from("widgets.example"),
                descriptor_etag: String::from("etag"),
                subject: String::from("alice/ctx"),
                token: String::from("v1:auth:1:7"),
                expires: ts(1_797_292_800),
            },
            profile: Profile::ScopedClaims,
            key_sets: vec![KeySet {
                id: 1,
                keys: vec![String::from("widgets.get"), String::from("widgets.list")],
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
            discarded: 0,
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
        let bytes = response.encode_protobuf();
        let decoded = Response::decode_protobuf(&bytes).unwrap();
        assert!(same_response(&response, &decoded));
    }

    #[test]
    fn protojson_round_trip_preserves_response() {
        let response = small_response();
        let bytes = response.encode_protojson();
        let decoded = Response::decode_protojson(&bytes).unwrap();
        assert!(same_response(&response, &decoded));
    }

    #[test]
    fn malformed_wire_is_rejected() {
        assert!(matches!(
            Response::decode_protobuf(&[0]),
            Err(ContextError::MalformedWire)
        ));
        assert!(matches!(
            Response::decode_protobuf(&[8, 0x80]),
            Err(ContextError::MalformedWire)
        ));
        let oversized = vec![0u8; 4_194_305];
        assert!(matches!(
            Response::decode_protobuf(&oversized),
            Err(ContextError::TooLarge)
        ));
        assert!(matches!(
            Response::decode_protojson(&oversized),
            Err(ContextError::TooLarge)
        ));
        assert!(matches!(
            Response::decode_protojson(b"{"),
            Err(ContextError::MalformedWire)
        ));
        assert!(matches!(
            Response::decode_protojson(b"[]"),
            Err(ContextError::MalformedWire)
        ));
    }

    #[test]
    fn protojson_accepts_snake_case_and_rejects_duplicate_spellings() {
        let body = br#"{"service":"widgets.example","descriptor_etag":"e","subject_context_id":"s","snapshot_token":"t","expire_time":"2026-12-15T00:00:00Z","profile":2,"key_sets":[{"id":"1","keys":["widgets.get"]}],"contexts":[{"anchor":{"service_root":{}},"claims":[],"descendants_omitted":false,"requested_anchors":[{"service_root":{}}]}]}"#;
        let decoded = Response::decode_protojson(body).unwrap();
        assert!(decoded.stamp.service.as_bytes() == b"widgets.example");
        assert!(decoded.profile == Profile::ScopedClaims);
        let dup = br#"{"service":"widgets.example","descriptorEtag":"a","descriptor_etag":"b","subjectContextId":"s","snapshotToken":"t","expireTime":"2026-12-15T00:00:00Z","profile":2}"#;
        assert!(Response::decode_protojson(dup).is_err());
    }

    #[test]
    fn protojson_encodes_timestamp_in_utc() {
        let response = small_response();
        let bytes = response.encode_protojson();
        let haystack = core::str::from_utf8(&bytes).unwrap();
        assert!(haystack.contains("\"expireTime\":\"2026-12-15T00:00:00Z\""));
    }

    #[test]
    fn timestamp_formatting_negative_and_fractional() {
        for (seconds, nanos, expected) in [
            (-1, 0, "1969-12-31T23:59:59Z"),
            (-1, 999_999_999, "1969-12-31T23:59:59.999999999Z"),
            (0, 123_000_000, "1970-01-01T00:00:00.123Z"),
            (0, 1_000, "1970-01-01T00:00:00.000001Z"),
            (0, 1, "1970-01-01T00:00:00.000000001Z"),
            (-62_135_596_800, 0, "0001-01-01T00:00:00Z"),
            (
                253_402_300_799,
                999_999_999,
                "9999-12-31T23:59:59.999999999Z",
            ),
        ] {
            assert_eq!(
                codec::format_ts(Timestamp::new(seconds, nanos).unwrap()),
                expected.as_bytes()
            );
        }
    }

    #[test]
    fn claim_kind_names_round_trip_in_protojson() {
        let mut response = small_response();
        response.contexts[0].claims[0].kind = Kind::Deny;
        let bytes = response.encode_protojson();
        let decoded = Response::decode_protojson(&bytes).unwrap();
        assert!(decoded.contexts[0].claims[0].kind == Kind::Deny);
    }

    #[test]
    fn wire_decode_rejects_unknown_profile_and_kind() {
        let response = small_response();
        let mut bytes = response.encode_protobuf();
        bytes.push(6 * 8);
        bytes.push(7);
        assert!(Response::decode_protobuf(&bytes).is_err());
        let bad = [6 * 8, 9];
        assert!(Response::decode_protobuf(&bad).is_err());
        let json = br#"{"service":"widgets.example","descriptorEtag":"e","subjectContextId":"s","snapshotToken":"t","expireTime":"2026-12-15T00:00:00Z","profile":"BOGUS"}"#;
        assert!(matches!(
            Response::decode_protojson(json),
            Err(ContextError::UnknownProfile)
        ));
    }

    #[test]
    fn wire_decoder_handles_empty_input_without_panic() {
        assert!(Response::decode_protobuf(&[]).is_err());
        assert!(Response::decode_protojson(b"{}").is_err());
    }

    #[test]
    fn empty_scope_and_key_set_round_trip() {
        let mut response = small_response();
        response.profile = Profile::GrantShaped;
        response.contexts[0].claims[0].kind = Kind::Allow;
        response.contexts[0].claims[0].holes.clear();
        response.contexts[0].anchor = Name::root();
        response.contexts[0].requested_anchors = vec![Name::root()];
        let proto = response.encode_protobuf();
        let decoded = Response::decode_protobuf(&proto).unwrap();
        assert!(same_response(&response, &decoded));
        let json = response.encode_protojson();
        let decoded = Response::decode_protojson(&json).unwrap();
        assert!(same_response(&response, &decoded));
    }
}
