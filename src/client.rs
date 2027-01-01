//! Advisory-only evaluation (§4.4). Receipt order chooses the winning
//! snapshot before either expiry or the current profile is considered.

pub use crate::alias::AliasHint;
use crate::context::{
    Context, ContextError, Group, KeySet, Kind, Profile, Query, Response, Scope, Stamp,
};
use crate::descriptor::{Catalog, Disposition, Method, MethodEffect};
use crate::domain::in_domain;
use crate::freshness::Timestamp;
use crate::policy::Ceiling;
use crate::request::{Address, Call, Check, Encoding};
use crate::{Atom, Name, Pattern, Region};
use alloc::string::String;
use alloc::vec::Vec;

/// A static restriction, independent of what claims the client has loaded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unavailable {
    Unimplemented,
    Ceiling,
    Effect,
}

impl Method {
    /// No policy snapshot or request is consulted at this stage.
    pub fn availability(&self, ceiling: &Ceiling) -> Result<(), Unavailable> {
        match self.disposition {
            Disposition::Unimplemented => return Err(Unavailable::Unimplemented),
            Disposition::Requirements => {
                if unconditional_ceiling_denies(self, ceiling, 0) {
                    return Err(Unavailable::Ceiling);
                }
            }
            Disposition::HandlerPolicy(_) | Disposition::Undeclared => {}
        }
        if ceiling.read_only()
            && (self.effect != MethodEffect::ReadOnly
                || matches!(self.disposition, Disposition::Undeclared))
        {
            return Err(Unavailable::Effect);
        }
        Ok(())
    }
}

impl core::fmt::Display for Unavailable {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Unimplemented => "method is not implemented",
            Self::Ceiling => "credential excludes a required permission",
            Self::Effect => "method may write under a read-only credential",
        })
    }
}

impl core::error::Error for Unavailable {}

/// Local advice, never a credential or an authoritative denial.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Allow,
    DenyPolicy,
    DenyCeiling,
    Conditional,
    Unloaded,
    Defer,
}

/// One prediction, or separate operation and per-item predictions for a
/// partial-success batch.
pub enum Offer {
    Atomic(Verdict),
    Partial {
        operation: Verdict,
        items: Vec<Verdict>,
    },
}

/// A discovery result, not a prediction that any one call will succeed.
/// Each unconditional requirement has evidence somewhere. These places
/// need not intersect or come from a shared token.
pub struct UsableMethod {
    rpc: String,
    requirements: Vec<Coverage>,
}

impl UsableMethod {
    pub fn rpc(&self) -> &str {
        &self.rpc
    }
    pub fn requirements(&self) -> &[Coverage] {
        &self.requirements
    }
}

/// The live, conflict-free regions supporting one required permission.
pub struct Coverage {
    key: String,
    regions: Vec<Region>,
}

impl Coverage {
    pub fn key(&self) -> &str {
        &self.key
    }
    pub fn regions(&self) -> &[Region] {
        &self.regions
    }
}

/// A local setup or dispatch failure. No ticket or state change on failure.
#[derive(Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum ClientError {
    Descriptors(crate::descriptor::RegistrationError),
    NoService,
    EmptySession,
    EmptyEtag,
    SingleRequiresRoot,
    EmptyAnchors,
    TooManyAnchors,
    DuplicateAnchor,
    InvalidAnchor,
    GenerationExhausted,
}

impl core::fmt::Display for ClientError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Descriptors(_) => "cannot interpret client descriptors",
            Self::NoService => "catalog has no logical API service",
            Self::EmptySession => "empty sign-in session",
            Self::EmptyEtag => "empty descriptor ETag",
            Self::SingleRequiresRoot => "single snapshots require a Grant-Shaped root query",
            Self::EmptyAnchors => "no anchors requested",
            Self::TooManyAnchors => "more than 1024 anchors",
            Self::DuplicateAnchor => "duplicate anchor",
            Self::InvalidAnchor => "anchor is not a local resource",
            Self::GenerationExhausted => "dispatch counter exhausted",
        })
    }
}

impl core::fmt::Debug for ClientError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Descriptors(reason) => reason.fmt(f),
            _ => core::fmt::Display::fmt(self, f),
        }
    }
}

impl core::error::Error for ClientError {}

/// What to do about the descriptor version, not a signal to retry a write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefreshAction {
    None,
    RefreshDescriptors,
}

/// Why a current reply could not be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejection {
    Malformed,
    WrongService,
    WrongProfile,
    Expired,
    StaleFloor,
}

/// Outcome of delivering a reply. A rejected multi-snapshot reply leaves
/// evidence alone. A bad reply to the current single fetch clears it.
#[derive(Clone, Copy)]
#[must_use = "handle descriptor drift and discarded contexts"]
pub enum Receipt {
    /// Stale dispatch or wrong session. No state change.
    Ignored,
    /// The current fetch ended without a reply. The evidence and the floor
    /// stay, until the evidence expires.
    Unchanged,
    /// The current single snapshot was dropped. Its floor is retained.
    Cleared(Rejection),
    /// A valid envelope, but not one complete Grant-Shaped root snapshot.
    Incomplete { discarded: usize },
    /// A multi-snapshot reply was rejected as a whole.
    Rejected(Rejection),
    /// The valid contexts were installed, including any empty contexts.
    Accepted {
        refresh: RefreshAction,
        discarded: usize,
    },
}

impl Receipt {
    /// Did this reply install evidence?
    pub fn accepted(self) -> bool {
        matches!(self, Self::Accepted { .. })
    }

    /// Total dropped by decoding and catalog validation.
    pub fn discarded_contexts(self) -> usize {
        match self {
            Self::Accepted { discarded, .. } | Self::Incomplete { discarded } => discarded,
            _ => 0,
        }
    }

    /// Refresh in the background on drift. Do not clear the floor.
    pub fn refresh(self) -> RefreshAction {
        match self {
            Self::Accepted { refresh, .. } => refresh,
            _ => RefreshAction::None,
        }
    }
}

/// A dispatch ticket is consumed on delivery. It belongs to one service
/// and sign-in even before the first reply establishes a subject. Deliver
/// it to the client that issued it. If no reply comes, [`Client::finish`] it
/// with [`Delivery::TransportError`] or drop it.
///
/// One ticket is worth one delivery:
/// ```compile_fail,E0382
/// use authz::client::{Client, Delivery, Ticket};
/// use authz::freshness::Timestamp;
/// fn twice(client: &mut Client, ticket: Ticket, now: Timestamp) {
///     let _ = client.finish(ticket, Delivery::TransportError, now);
///     let _ = client.finish(ticket, Delivery::Malformed, now);
/// }
/// ```
pub struct Ticket {
    service: String,
    session: String,
    generation: u64,
    maximum: Profile,
    floor: Option<String>,
    retention: Retention,
}

/// How a fetch ended, with what came back.
#[derive(Clone)]
pub enum Delivery {
    /// The body of a successful reply, as it was received.
    RawBytes { encoding: Encoding, bytes: Vec<u8> },
    /// A successful reply that the host's own codec decoded.
    Typed(Response),
    /// A successful reply that the host's own codec could not decode.
    Malformed,
    /// No reply came, or an error that says nothing about permissions.
    TransportError,
    /// The host gave the fetch up.
    Cancelled,
}

/// Choose by the answers the client needs, not by server implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retention {
    /// Only the last complete root reply. One outstanding fetch at a time.
    Single,
    /// Concurrent anchor queries. Expired contexts still supersede older ones.
    Multi,
}

/// Descriptor features understood by this advisory client. A Core client
/// cannot infer the additional keys a guarded writer may check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Features {
    Core,
    FieldGuards,
}

/// Evidence from a single delivery. Never store requested alias mappings.
struct Frame {
    // Monotonic era assigned at delivery. A reply without valid contexts
    // advances the floor without storing a frame.
    slot: u64,
    stamp: Stamp,
    profile: Profile,
    contexts: Vec<Projected>,
}

#[derive(Clone)]
struct Claim {
    key: String,
    kind: Kind,
    region: Region,
}

struct Projected {
    anchor: Name,
    claims: Vec<Claim>,
}

/// Advisory state for one logical service and sign-in session.
///
/// The host must associate each authenticated reply with its dispatch
/// ticket and give different clients distinct local session identifiers.
pub struct Client {
    catalog: Catalog,
    session: String,
    retention: Retention,
    issued: u64,
    invalid_through: u64,
    next_slot: u64,
    subject: Option<String>,
    floor: Option<String>,
    loaded_etag: Option<String>,
    history: Vec<Frame>,
}

fn max_anchors() -> usize {
    1024
}
fn max_contexts() -> usize {
    4096
}
fn key_in_hierarchy(catalog: &Catalog, key: &String, scope: &Name) -> bool {
    let Some(entry) = catalog.key(key) else {
        return true;
    };
    entry.prefix_compatible(scope)
}

fn key_exists(catalog: &Catalog, key: &String) -> bool {
    catalog.key(key).is_some()
}

fn scope_valid(catalog: &Catalog, scope: &Scope) -> bool {
    match scope {
        Scope::Root => true,
        Scope::Resource(name) => catalog.is_resource(name),
        Scope::Collection(name) => catalog.is_collection(name),
    }
}

fn scope_name(scope: &Scope) -> Name {
    match scope {
        Scope::Root => Name::root(),
        Scope::Resource(name) => name.clone(),
        Scope::Collection(name) => name.clone(),
    }
}

fn hole_strictly_under(scope: &Name, hole: &Name) -> bool {
    hole.segments().len() > scope.segments().len() && scope.covers(hole)
}

fn find_key_set<'a>(sets: &'a [KeySet], id: i32) -> Option<&'a KeySet> {
    let mut i = 0;
    while i < sets.len() {
        if sets[i].id == id {
            return Some(&sets[i]);
        }
        i += 1;
    }
    None
}

fn hole_within_name(hole: &Name, scope: &Name) -> bool {
    hole.covers(scope) || scope.covers(hole)
}

fn region_constrained(
    _scope: &Name,
    holes: &[Name],
    clip: &Name,
    out: &mut Vec<Name>,
    start: usize,
) {
    let mut i = start;
    while i < holes.len() {
        if hole_within_name(&holes[i], clip) {
            out.push(holes[i].clone());
        }
        i += 1;
    }
}

fn region_has_in_scope(patterns: &[Pattern], scope: &Name, holes: &[Name], clip: &Name) -> bool {
    let limit = if scope.covers(clip) {
        clip.clone()
    } else if clip.covers(scope) {
        scope.clone()
    } else {
        return false;
    };
    let mut constrained: Vec<Name> = Vec::new();
    region_constrained(scope, holes, &limit, &mut constrained, 0);
    let region = Region {
        scope: limit,
        holes: constrained,
    };
    let mut i = 0;
    while i < patterns.len() {
        if region.intersects(&patterns[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn region_has_name_patterns(patterns: &[Pattern], scope: &Name, holes: &[Name]) -> bool {
    let region = Region {
        scope: scope.clone(),
        holes: holes.to_vec(),
    };
    let mut i = 0;
    while i < patterns.len() {
        if region.intersects(&patterns[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn region_overlaps(catalog: &Catalog, key: &String, left: &Region, right: &Region) -> bool {
    regions_overlap_domain(target_patterns(catalog, key), left, right)
}

fn key_reaches_holes(
    catalog: &Catalog,
    key: &String,
    holes: &[Scope],
    scope: &Name,
    start: usize,
) -> bool {
    if !key_in_hierarchy(catalog, key, scope) {
        return false;
    }
    let mut h = start;
    while h < holes.len() {
        if !key_in_hierarchy(catalog, key, &scope_name(&holes[h])) {
            return false;
        }
        h += 1;
    }
    true
}

fn keys_valid_for_group(
    catalog: &Catalog,
    scope: &Name,
    holes: &[Scope],
    keys: &[String],
    start: usize,
) -> bool {
    let mut k = start;
    while k < keys.len() {
        let key = &keys[k];
        if key_exists(catalog, key) && !key_reaches_holes(catalog, key, holes, scope, 0) {
            return false;
        }
        k += 1;
    }
    true
}

fn any_known_key(catalog: &Catalog, keys: &[String], start: usize) -> bool {
    let mut i = start;
    while i < keys.len() {
        if key_exists(catalog, &keys[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn holes_structurally_valid(scope: &Name, holes: &[Scope], start: usize) -> bool {
    let mut i = start;
    while i < holes.len() {
        if !hole_strictly_under(scope, &scope_name(&holes[i])) {
            return false;
        }
        i += 1;
    }
    true
}

fn scope_arm_valid(catalog: &Catalog, scope: &Scope, holes: &[Scope], start: usize) -> bool {
    if !scope_valid(catalog, scope) {
        return false;
    }
    let mut i = start;
    while i < holes.len() {
        if !scope_valid(catalog, &holes[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn context_group_valid(
    catalog: &Catalog,
    profile: Profile,
    anchor: &Name,
    group: &Group,
    keys: &[String],
) -> bool {
    let scope = scope_name(&group.scope);
    if !anchor.covers(&scope) {
        return false;
    }
    if profile == Profile::GrantShaped && (group.kind != Kind::Allow || !group.holes.is_empty()) {
        return false;
    }
    if !holes_structurally_valid(&scope, &group.holes, 0) {
        return false;
    }
    if any_known_key(catalog, keys, 0) && !scope_arm_valid(catalog, &group.scope, &group.holes, 0) {
        return false;
    }
    keys_valid_for_group(catalog, &scope, &group.holes, keys, 0)
}

fn duplicate_claim_conflict(
    catalog: &Catalog,
    claims: &[Claim],
    claim: &Claim,
    start: usize,
) -> bool {
    let mut prior = start;
    while prior < claims.len() {
        if claims[prior].key == claim.key
            && claims[prior].kind != claim.kind
            && region_overlaps(catalog, &claim.key, &claims[prior].region, &claim.region)
        {
            return true;
        }
        prior += 1;
    }
    false
}

fn group_holes(group: &Group) -> Vec<Name> {
    let mut holes: Vec<Name> = Vec::new();
    let mut h = 0;
    while h < group.holes.len() {
        holes.push(scope_name(&group.holes[h]));
        h += 1;
    }
    holes
}

fn expand_group_keys(
    catalog: &Catalog,
    group: &Group,
    keys: &[String],
    region: &Region,
    claims: &mut Vec<Claim>,
    start: usize,
) -> bool {
    let mut k = start;
    while k < keys.len() {
        if key_exists(catalog, &keys[k]) {
            let claim = Claim {
                key: keys[k].clone(),
                kind: group.kind,
                region: region.clone(),
            };
            if duplicate_claim_conflict(catalog, claims, &claim, 0) {
                return false;
            }
            claims.push(claim);
        }
        k += 1;
    }
    true
}

fn expand_group(
    catalog: &Catalog,
    profile: Profile,
    anchor: &Name,
    group: &Group,
    keys: &[String],
    claims: &mut Vec<Claim>,
) -> bool {
    if !context_group_valid(catalog, profile, anchor, group, keys) {
        return false;
    }
    let region = Region {
        scope: scope_name(&group.scope),
        holes: group_holes(group),
    };
    expand_group_keys(catalog, group, keys, &region, claims, 0)
}

fn expand_context(
    catalog: &Catalog,
    key_sets: &[KeySet],
    profile: Profile,
    context: &Context,
) -> Option<Projected> {
    let mut claims: Vec<Claim> = Vec::new();
    let mut total = 0usize;
    let mut g = 0;
    while g < context.claims.len() {
        let group = &context.claims[g];
        let Some(set) = find_key_set(key_sets, group.key_set) else {
            return None;
        };
        // §4.4 discards no context for its size. Only the count must fit.
        if set.keys.len() > usize::MAX - total {
            return None;
        }
        total += set.keys.len();
        if !expand_group(
            catalog,
            profile,
            &context.anchor,
            group,
            &set.keys,
            &mut claims,
        ) {
            return None;
        }
        g += 1;
    }
    Some(Projected {
        anchor: context.anchor.clone(),
        claims,
    })
}

fn valid_context_in_catalog(catalog: &Catalog, context: &Context) -> bool {
    let anchor = &context.anchor;
    if !anchor.is_root() && !catalog.is_resource(anchor) {
        return false;
    }
    let mut r = 0;
    while r < context.requested_anchors.len() {
        let name = &context.requested_anchors[r];
        if !name.is_root() && !catalog.is_resource(name) {
            return false;
        }
        r += 1;
    }
    true
}

fn anchor_claimed(contexts: &[Context], index: usize) -> bool {
    let mut i = 0;
    while i < index {
        if contexts[i].anchor == contexts[index].anchor {
            return true;
        }
        i += 1;
    }
    false
}

fn requested_in_prior(a: &[Name], b: &[Name], p: usize) -> bool {
    let mut q = 0;
    while q < a.len() {
        if a[q] == b[p] {
            return true;
        }
        q += 1;
    }
    false
}

fn requested_lists_collide(a: &[Name], b: &[Name], start: usize) -> bool {
    let mut p = start;
    while p < b.len() {
        if requested_in_prior(a, b, p) {
            return true;
        }
        p += 1;
    }
    false
}

fn requested_claimed(contexts: &[Context], index: usize) -> bool {
    let context = &contexts[index];
    let mut i = 0;
    while i < index {
        if requested_lists_collide(
            &context.requested_anchors,
            &contexts[i].requested_anchors,
            0,
        ) {
            return true;
        }
        i += 1;
    }
    false
}

fn profile_within(profile: Profile, maximum: Profile) -> bool {
    match (profile, maximum) {
        (Profile::ScopedClaims, Profile::GrantShaped) => false,
        _ => true,
    }
}

fn frame_live(frame: &Frame, now: Timestamp, maximum: Option<Profile>) -> bool {
    if frame.stamp.expires.is_expired_at(now) {
        return false;
    }
    match maximum {
        Some(Profile::GrantShaped) => frame.profile == Profile::GrantShaped,
        Some(Profile::ScopedClaims) => true,
        None => false,
    }
}

fn same_opt_text(a: &Option<String>, b: &Option<String>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => *x == *y,
        (None, None) => true,
        _ => false,
    }
}

fn subject_changed(current: &Option<String>, incoming: &String) -> bool {
    match current {
        Some(subject) => *subject != *incoming,
        None => false,
    }
}

fn multi_floor_ok(
    subject_change: bool,
    current_floor: &Option<String>,
    ticket_floor: &Option<String>,
    token: &String,
) -> bool {
    if subject_change && current_floor.is_some() && !same_opt_text(ticket_floor, current_floor) {
        return false;
    }
    match current_floor {
        Some(floor) => {
            if *floor == *token {
                true
            } else {
                same_opt_text(ticket_floor, current_floor)
            }
        }
        None => true,
    }
}

fn same_name_slice(left: &[Name], right: &[Name]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn same_region(left: &Region, right: &Region) -> bool {
    left.scope == right.scope && same_name_slice(&left.holes, &right.holes)
}

fn push_unique_region(regions: &mut Vec<Region>, candidate: &Region) {
    let mut i = 0;
    while i < regions.len() {
        if same_region(&regions[i], candidate) {
            return;
        }
        i += 1;
    }
    regions.push(candidate.clone());
}

fn slot_claim_selected(
    history: &[Frame],
    slots: &[u64],
    t: usize,
    domain: &[Pattern],
    all: &[Claim],
    claim: &Claim,
) -> bool {
    claim.kind == Kind::Allow
        && region_has_name_patterns(domain, &claim.region.scope, &claim.region.holes)
        && !claim_denied_in(all, claim, domain, 0)
        && !root_claim_superseded(history, slots, t, domain, claim)
}

fn push_unique_regions(out: &mut Vec<Region>, items: &[Region]) {
    let mut i = 0;
    while i < items.len() {
        push_unique_region(out, &items[i]);
        i += 1;
    }
}

fn target_patterns<'a>(catalog: &'a Catalog, key: &String) -> &'a [Pattern] {
    match catalog.key(key) {
        Some(entry) => &entry.patterns,
        None => &[],
    }
}

fn regions_overlap_domain(domain: &[Pattern], left: &Region, right: &Region) -> bool {
    let inner = if left.scope.covers(&right.scope) {
        right.scope.clone()
    } else if right.scope.covers(&left.scope) {
        left.scope.clone()
    } else {
        return false;
    };
    let mut holes = left.holes.clone();
    let mut i = 0;
    while i < right.holes.len() {
        holes.push(right.holes[i].clone());
        i += 1;
    }
    region_has_name_patterns(domain, &inner, &holes)
}

fn allow_conflicts_with_denies(
    domain: &[Pattern],
    allow: &Claim,
    claims: &[Claim],
    start: usize,
) -> bool {
    let mut j = start;
    while j < claims.len() {
        if claims[j].kind == Kind::Deny
            && regions_overlap_domain(domain, &allow.region, &claims[j].region)
        {
            return true;
        }
        j += 1;
    }
    false
}

fn claims_conflict(domain: &[Pattern], claims: &[Claim]) -> bool {
    let mut i = 0;
    while i < claims.len() {
        if claims[i].kind == Kind::Allow
            && allow_conflicts_with_denies(domain, &claims[i], claims, 0)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn anchor_intersects_claim_region(domain: &[Pattern], anchor: &Name, claim: &Claim) -> bool {
    region_has_in_scope(domain, &claim.region.scope, &claim.region.holes, anchor)
}

fn key_reaches_patterns(domain: &[Pattern], anchor: &Name) -> bool {
    let mut i = 0;
    while i < domain.len() {
        if domain[i].reaches(anchor) {
            return true;
        }
        i += 1;
    }
    false
}

fn target_has_kind(target: &Name, all: &[Claim], kind: Kind) -> bool {
    let mut i = 0;
    while i < all.len() {
        if all[i].kind == kind && all[i].region.covers(target) {
            return true;
        }
        i += 1;
    }
    false
}

fn target_conflict(target: &Name, all: &[Claim]) -> bool {
    target_has_kind(target, all, Kind::Allow) && target_has_kind(target, all, Kind::Deny)
}

fn deny_conflicts_scope(domain: &[Pattern], scope: &Name, left: &Claim, right: &Claim) -> bool {
    let l_ok = left.region.scope.covers(scope) || scope.covers(&left.region.scope);
    let r_ok = right.region.scope.covers(scope) || scope.covers(&right.region.scope);
    if !l_ok || !r_ok {
        return false;
    }
    let outer = if left.region.scope.covers(&right.region.scope) {
        left.region.scope.clone()
    } else {
        right.region.scope.clone()
    };
    let clip = if outer.covers(scope) {
        scope.clone()
    } else {
        outer
    };
    if region_has_in_scope(domain, &left.region.scope, &left.region.holes, &clip)
        && region_has_in_scope(domain, &right.region.scope, &right.region.holes, &clip)
    {
        // overlap check on the constrained intersection handles shared targetable names
        let mut left_holes: Vec<Name> = Vec::new();
        let mut right_holes: Vec<Name> = Vec::new();
        region_constrained(
            &left.region.scope,
            &left.region.holes,
            &clip,
            &mut left_holes,
            0,
        );
        region_constrained(
            &right.region.scope,
            &right.region.holes,
            &clip,
            &mut right_holes,
            0,
        );
        let mut both = left_holes;
        let mut b = 0;
        while b < right_holes.len() {
            both.push(right_holes[b].clone());
            b += 1;
        }
        return region_has_in_scope(domain, &clip, &both, &clip);
    }
    false
}

fn allow_conflicts_in_scope(
    domain: &[Pattern],
    scope: &Name,
    allow: &Claim,
    all: &[Claim],
    start: usize,
) -> bool {
    let mut j = start;
    while j < all.len() {
        if all[j].kind == Kind::Deny && deny_conflicts_scope(domain, scope, allow, &all[j]) {
            return true;
        }
        j += 1;
    }
    false
}

fn scope_conflict(domain: &[Pattern], scope: &Name, all: &[Claim]) -> bool {
    let mut i = 0;
    while i < all.len() {
        if all[i].kind == Kind::Allow && allow_conflicts_in_scope(domain, scope, &all[i], all, 0) {
            return true;
        }
        i += 1;
    }
    false
}

#[derive(Clone)]
enum QueryTarget {
    Concrete(Name),
    Wildcard(Pattern),
}

fn restrict_domain(domain: &[Pattern], target: &Pattern) -> Vec<Pattern> {
    let mut out: Vec<Pattern> = Vec::new();
    let mut i = 0;
    while i < domain.len() {
        if let Some(restricted) = restrict_pattern_pair(&domain[i], target) {
            out.push(restricted);
        }
        i += 1;
    }
    out
}

fn restrict_pattern_pair(domain: &Pattern, query: &Pattern) -> Option<Pattern> {
    if domain.atoms.len() != query.atoms.len() {
        return None;
    }
    let mut atoms: Vec<Atom> = Vec::new();
    let mut i = 0;
    while i < domain.atoms.len() {
        match (&domain.atoms[i], &query.atoms[i]) {
            (Atom::Literal(expected), Atom::Literal(given)) => {
                if expected != given {
                    return None;
                }
                atoms.push(Atom::Literal(given.clone()));
            }
            (Atom::Literal(_), Atom::Id(_)) => return None,
            (Atom::Id(_), Atom::Literal(given)) => atoms.push(Atom::Literal(given.clone())),
            (Atom::Id(variable), Atom::Id(_)) => atoms.push(Atom::Id(variable.clone())),
        }
        i += 1;
    }
    Some(Pattern { atoms })
}

fn pattern_fixed_prefix(pattern: &Pattern) -> Name {
    let mut bytes: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < pattern.atoms.len() {
        match &pattern.atoms[i] {
            Atom::Literal(literal) => {
                if i > 0 {
                    bytes.push(b'/');
                }
                bytes.extend_from_slice(literal.as_bytes());
            }
            Atom::Id(_) => break,
        }
        i += 1;
    }
    if bytes.is_empty() {
        return Name::root();
    }
    match Name::from_bytes(&bytes) {
        Ok(name) => name,
        Err(_) => Name::root(),
    }
}

fn query_target_intersects(anchor: &Name, target: &QueryTarget) -> bool {
    match target {
        QueryTarget::Concrete(name) => anchor.covers(name),
        QueryTarget::Wildcard(pattern) => pattern.reaches(anchor),
    }
}

fn claim_covers_query(candidates: &[Pattern], fixed: &Name, claim: &Claim) -> bool {
    if !claim.region.scope.covers(fixed) {
        return false;
    }
    let mut h = 0;
    while h < claim.region.holes.len() {
        if region_intersects_patterns(candidates, &claim.region.holes[h], &[]) {
            return false;
        }
        h += 1;
    }
    true
}

fn claim_hits_wildcard_region(candidates: &[Pattern], claim: &Claim) -> bool {
    region_intersects_patterns(candidates, &claim.region.scope, &claim.region.holes)
}

fn region_intersects_patterns(domain: &[Pattern], scope: &Name, holes: &[Name]) -> bool {
    region_has_name_patterns(domain, scope, holes)
}

fn target_verdict(live: &[Claim], target: &Name) -> Verdict {
    if target_has_kind(target, live, Kind::Allow) {
        return Verdict::Allow;
    }
    if target_has_kind(target, live, Kind::Deny) {
        return Verdict::DenyPolicy;
    }
    if target_has_kind(target, live, Kind::Conditional) {
        return Verdict::Conditional;
    }
    Verdict::Unloaded
}

fn region_covers_scope(scope: &Name, claim: &Claim) -> bool {
    if !claim.region.scope.covers(scope) {
        return false;
    }
    let mut h = 0;
    while h < claim.region.holes.len() {
        let hole = &claim.region.holes[h];
        if hole.covers(scope) || scope.covers(hole) {
            return false;
        }
        h += 1;
    }
    true
}

fn context_reaches_scope(anchor: &Name, scope: &Name, domain: &[Pattern]) -> bool {
    if anchor.covers(scope) {
        return true;
    }
    if scope.covers(anchor) {
        let mut i = 0;
        while i < domain.len() {
            if domain[i].reaches(anchor) {
                return true;
            }
            i += 1;
        }
    }
    false
}

fn expanded_context_at(
    catalog: &Catalog,
    key_sets: &[KeySet],
    profile: Profile,
    contexts: &[Context],
    index: usize,
) -> Option<Projected> {
    let context = &contexts[index];
    if !valid_context_in_catalog(catalog, context) {
        return None;
    }
    expand_context(catalog, key_sets, profile, context)
}

fn expanded_contexts(
    catalog: &Catalog,
    key_sets: &[KeySet],
    profile: Profile,
    contexts: &[Context],
) -> Vec<Projected> {
    let mut out: Vec<Projected> = Vec::new();
    let mut i = 0;
    while i < contexts.len() {
        if let Some(projected) = expanded_context_at(catalog, key_sets, profile, contexts, i) {
            out.push(projected);
        }
        i += 1;
    }
    out
}

fn response_context_collision(contexts: &[Context]) -> bool {
    let mut i = 0;
    while i < contexts.len() {
        if anchor_claimed(contexts, i) || requested_claimed(contexts, i) {
            return true;
        }
        i += 1;
    }
    false
}

enum AnchorFilter {
    Any,
    Target(QueryTarget),
    Scope { scope: Name, domain: Vec<Pattern> },
}

fn anchor_matches_filter(anchor: &Name, filter: &AnchorFilter) -> bool {
    match filter {
        AnchorFilter::Any => true,
        AnchorFilter::Target(target) => query_target_intersects(anchor, target),
        AnchorFilter::Scope { scope, domain } => context_reaches_scope(anchor, scope, domain),
    }
}

fn slot_seen(slots: &[u64], slot: u64, start: usize) -> bool {
    let mut t = start;
    while t < slots.len() {
        if slots[t] == slot {
            return true;
        }
        t += 1;
    }
    false
}

fn collect_slots_back(history: &[Frame], slots: &mut Vec<u64>, start: usize) {
    let mut i = start;
    while i > 0 {
        i -= 1;
        let slot = history[i].slot;
        if !slot_seen(slots, slot, 0) {
            slots.push(slot);
        }
    }
}

fn newer_context_intersects_claim(
    history: &[Frame],
    contexts: &[(usize, usize)],
    domain: &[Pattern],
    claim: &Claim,
    start: usize,
) -> bool {
    let mut c = start;
    while c < contexts.len() {
        let (fi, ci) = contexts[c];
        let anchor = &history[fi].contexts[ci].anchor;
        if key_reaches_patterns(domain, anchor)
            && anchor_intersects_claim_region(domain, anchor, claim)
        {
            return true;
        }
        c += 1;
    }
    false
}

fn root_claim_superseded(
    history: &[Frame],
    slots: &[u64],
    newer_index: usize,
    domain: &[Pattern],
    claim: &Claim,
) -> bool {
    let mut t = 0;
    while t < newer_index {
        let newer = latest_contexts(history, slots[t], &AnchorFilter::Any);
        if newer_context_intersects_claim(history, &newer, domain, claim, 0) {
            return true;
        }
        t += 1;
    }
    false
}

fn claims_for_latest(history: &[Frame], latest: &[(usize, usize)], key: &String) -> Vec<Claim> {
    let mut out: Vec<Claim> = Vec::new();
    let mut i = 0;
    while i < latest.len() {
        let (fi, ci) = latest[i];
        live_claims_in_context(&history[fi].contexts[ci], key, &mut out, 0);
        i += 1;
    }
    out
}

fn claim_denied_in(all: &[Claim], claim: &Claim, domain: &[Pattern], start: usize) -> bool {
    let mut j = start;
    while j < all.len() {
        if all[j].kind == Kind::Deny
            && regions_overlap_domain(domain, &claim.region, &all[j].region)
        {
            return true;
        }
        j += 1;
    }
    false
}

fn combine_targets_immediate(results: &[(Verdict, Option<u64>)], start: usize) -> Option<Verdict> {
    let mut i = start;
    while i < results.len() {
        match results[i].0 {
            Verdict::DenyCeiling => return Some(Verdict::DenyCeiling),
            Verdict::DenyPolicy => return Some(Verdict::DenyPolicy),
            Verdict::Defer => return Some(Verdict::Defer),
            _ => {}
        }
        i += 1;
    }
    None
}

fn combine_target_allowed(
    results: &[(Verdict, Option<u64>)],
    index: usize,
    slot: &mut Option<u64>,
) -> bool {
    if results[index].0 != Verdict::Allow {
        return false;
    }
    let Some(current) = &results[index].1 else {
        return true;
    };
    match slot {
        None => {
            *slot = Some(*current);
            false
        }
        Some(prior) => *prior != *current,
    }
}

fn unconditional_ceiling_denies(method: &Method, ceiling: &Ceiling, start: usize) -> bool {
    let mut r = start;
    while r < method.requirements.len() {
        let requirement = &method.requirements[r];
        if requirement.condition.is_none() && !ceiling.permits(&requirement.permission) {
            return true;
        }
        r += 1;
    }
    false
}

fn filled_items(verdict: Verdict, count: usize, start: usize) -> Vec<Verdict> {
    let mut items: Vec<Verdict> = Vec::new();
    let mut i = start;
    while i < count {
        items.push(verdict);
        i += 1;
    }
    items
}

fn push_checks(out: &mut Vec<Check>, checks: &[Check], start: usize) {
    let mut k = start;
    while k < checks.len() {
        out.push(checks[k].clone());
        k += 1;
    }
}

fn combined_checks(operation: &[Check], item: &[Check]) -> Vec<Check> {
    let mut combined: Vec<Check> = Vec::new();
    push_checks(&mut combined, operation, 0);
    push_checks(&mut combined, item, 0);
    combined
}

fn anchor_in(list: &[Name], anchor: &Name, start: usize) -> bool {
    let mut i = start;
    while i < list.len() {
        if list[i] == *anchor {
            return true;
        }
        i += 1;
    }
    false
}

fn frame_has_anchor(frame: &Frame, filter: &AnchorFilter) -> bool {
    let mut c = 0;
    while c < frame.contexts.len() {
        if anchor_matches_filter(&frame.contexts[c].anchor, filter) {
            return true;
        }
        c += 1;
    }
    false
}

fn maybe_add_latest(
    frame_index: usize,
    c: usize,
    context: &Projected,
    filter: &AnchorFilter,
    anchors: &mut Vec<Name>,
    out: &mut Vec<(usize, usize)>,
) {
    if anchor_matches_filter(&context.anchor, filter) && !anchor_in(anchors, &context.anchor, 0) {
        anchors.push(context.anchor.clone());
        out.push((frame_index, c));
    }
}

fn add_latest_from_frame(
    frame_index: usize,
    frame: &Frame,
    slot: u64,
    filter: &AnchorFilter,
    anchors: &mut Vec<Name>,
    out: &mut Vec<(usize, usize)>,
    start: usize,
) {
    if frame.slot != slot {
        return;
    }
    let mut c = start;
    while c < frame.contexts.len() {
        maybe_add_latest(frame_index, c, &frame.contexts[c], filter, anchors, out);
        c += 1;
    }
}

fn latest_contexts(history: &[Frame], slot: u64, filter: &AnchorFilter) -> Vec<(usize, usize)> {
    let mut anchors: Vec<Name> = Vec::new();
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut i = history.len();
    while i > 0 {
        i -= 1;
        add_latest_from_frame(i, &history[i], slot, filter, &mut anchors, &mut out, 0);
    }
    out
}

fn wildcard_allowed(claims: &[Claim], candidates: &[Pattern], fixed: &Name, start: usize) -> bool {
    let mut i = start;
    while i < claims.len() {
        if claims[i].kind == Kind::Allow && claim_covers_query(candidates, fixed, &claims[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn wildcard_denied(claims: &[Claim], candidates: &[Pattern], start: usize) -> bool {
    let mut i = start;
    while i < claims.len() {
        if claims[i].kind == Kind::Deny && claim_hits_wildcard_region(candidates, &claims[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn live_claims_in_context(context: &Projected, key: &String, out: &mut Vec<Claim>, start: usize) {
    let mut c = start;
    while c < context.claims.len() {
        if context.claims[c].key == *key {
            out.push(context.claims[c].clone());
        }
        c += 1;
    }
}

fn ceiling_denies(checks: &[Check], ceiling: &Ceiling, start: usize) -> bool {
    let mut i = start;
    while i < checks.len() {
        if !ceiling.permits(&checks[i].permission) {
            return true;
        }
        i += 1;
    }
    false
}

impl Client {
    /// Load a client-only interpretation. An unsupported RPC declaration
    /// becomes unknown, not an empty allow. Neither this interpretation nor
    /// a Core client's ignored guards can be passed to server registration.
    pub fn from_descriptors(
        descriptors: &[u8],
        service: &str,
        extensions: crate::descriptor::AuthzExtensions,
        features: Features,
        session: &str,
        retention: Retention,
    ) -> Result<Self, ClientError> {
        let catalog = match Catalog::read(
            descriptors,
            service,
            extensions,
            true,
            features == Features::Core,
        ) {
            Ok(catalog) => catalog,
            Err(error) => return Err(ClientError::Descriptors(error)),
        };
        Self::new(catalog, session, retention)
    }

    /// Start without cached evidence. Use a fresh session identifier for each
    /// sign-in and client instance; the service comes from trusted descriptors.
    pub fn new(catalog: Catalog, session: &str, retention: Retention) -> Result<Self, ClientError> {
        if catalog.api_service().is_none() {
            return Err(ClientError::NoService);
        }
        if session.is_empty() {
            return Err(ClientError::EmptySession);
        }
        Ok(Self {
            catalog,
            session: String::from(session),
            retention,
            issued: 0,
            invalid_through: 0,
            next_slot: 0,
            subject: None,
            floor: None,
            loaded_etag: None,
            history: Vec::new(),
        })
    }

    /// Record the HTTP or build-time ETag of the loaded descriptors so drift
    /// on the very first reply reports [`RefreshAction::RefreshDescriptors`].
    pub fn with_etag(mut self, etag: &str) -> Result<Self, ClientError> {
        if etag.is_empty() {
            return Err(ClientError::EmptyEtag);
        }
        self.loaded_etag = Some(String::from(etag));
        Ok(self)
    }

    /// The descriptors against which claims and calls are interpreted.
    pub fn catalog(&self) -> &Catalog {
        &self.catalog
    }

    /// The subject established by the first accepted reply of this sign-in.
    pub fn subject_context(&self) -> Option<&str> {
        match &self.subject {
            Some(value) => Some(value),
            None => None,
        }
    }

    /// The tag of the loaded descriptors, not necessarily the last reply.
    pub fn loaded_etag(&self) -> Option<&str> {
        match &self.loaded_etag {
            Some(value) => Some(value),
            None => None,
        }
    }

    fn valid_anchor(&self, anchor: &Name) -> bool {
        anchor.is_root() || self.catalog.is_resource(anchor)
    }

    fn validate_anchor_at(&self, anchors: &[Name], index: usize) -> Result<(), ClientError> {
        if !self.valid_anchor(&anchors[index]) {
            return Err(ClientError::InvalidAnchor);
        }
        let mut i = 0;
        while i < index {
            if anchors[i] == anchors[index] {
                return Err(ClientError::DuplicateAnchor);
            }
            i += 1;
        }
        Ok(())
    }

    fn validate_anchors(&self, anchors: &[Name]) -> Result<(), ClientError> {
        let mut i = 0;
        while i < anchors.len() {
            if let Err(error) = self.validate_anchor_at(anchors, i) {
                return Err(error);
            }
            i += 1;
        }
        Ok(())
    }

    /// Fetch the Grant-Shaped service root. A single-snapshot client
    /// supersedes its previous fetch; a multi-snapshot client may overlap them.
    pub fn dispatch_root(&mut self) -> Result<(Query, Ticket), ClientError> {
        let mut anchors = Vec::new();
        anchors.push(Name::root());
        self.dispatch(anchors, Profile::GrantShaped)
    }

    /// Start a fetch with the last accepted snapshot as a freshness floor.
    /// In single mode only one Grant-Shaped root anchor is valid.
    pub fn dispatch(
        &mut self,
        anchors: Vec<Name>,
        maximum: Profile,
    ) -> Result<(Query, Ticket), ClientError> {
        let Some(service) = self.catalog.api_service() else {
            return Err(ClientError::NoService);
        };
        if anchors.is_empty() {
            return Err(ClientError::EmptyAnchors);
        }
        if anchors.len() > max_anchors() {
            return Err(ClientError::TooManyAnchors);
        }
        if self.retention == Retention::Single
            && (maximum != Profile::GrantShaped || anchors.len() != 1 || !anchors[0].is_root())
        {
            return Err(ClientError::SingleRequiresRoot);
        }
        self.validate_anchors(&anchors)?;
        if self.issued == u64::MAX {
            return Err(ClientError::GenerationExhausted);
        }
        if self.retention == Retention::Single {
            self.invalid_through = self.issued;
        }
        self.issued += 1;
        let query = Query {
            service: String::from(service),
            anchors,
            maximum,
            floor: self.floor.clone(),
        };
        let ticket = Ticket {
            service: query.service.clone(),
            session: self.session.clone(),
            generation: self.issued,
            maximum,
            floor: query.floor.clone(),
            retention: self.retention,
        };
        Ok((query, ticket))
    }

    /// Discard advice and abandon every in-flight fetch on authoritative
    /// denial. Retain the floor so a refresh cannot roll back a revocation.
    pub fn invalidate(&mut self) {
        self.invalid_through = self.issued;
        self.history = Vec::new();
    }

    /// Drop the oldest whole snapshot slots whose frames have all expired at
    /// `now`, stopping at the first slot with a live frame. Retains the floor,
    /// subject, descriptor ETag, dispatch counter and monotonic slot counter
    /// so an expired revocation or newer slot cannot revive older evidence.
    /// Returns the number of frames removed.
    pub fn evict_expired(&mut self, now: Timestamp) -> usize {
        let count = expired_prefix(&self.history, now);
        self.drop_prefix(count)
    }

    /// Drop the oldest whole snapshot slots until at most `max_slots` distinct
    /// slots remain. Passing `0` clears cached frames without cancelling
    /// in-flight fetches. Retains the floor, subject, descriptor ETag,
    /// dispatch counter and monotonic slot counter. Returns the number of
    /// frames removed.
    pub fn retain_slots(&mut self, max_slots: usize) -> usize {
        let count = retain_slots_prefix(&self.history, max_slots);
        self.drop_prefix(count)
    }

    fn drop_prefix(&mut self, count: usize) -> usize {
        if count == 0 {
            return 0;
        }
        let total = self.history.len();
        if count >= total {
            self.history = Vec::new();
            return total;
        }
        let keep = total - count;
        let mut kept_rev: Vec<Frame> = Vec::new();
        let mut i = 0;
        while i < keep {
            let Some(frame) = self.history.pop() else {
                break;
            };
            kept_rev.push(frame);
            i += 1;
        }
        let mut kept: Vec<Frame> = Vec::new();
        let mut j = 0;
        while j < keep {
            let Some(frame) = kept_rev.pop() else {
                break;
            };
            kept.push(frame);
            j += 1;
        }
        self.history = kept;
        count
    }

    /// Switch sign-in. Only descriptor tracking survives.
    pub fn sign_in(&mut self, session: &str) -> Result<(), ClientError> {
        if session.is_empty() {
            return Err(ClientError::EmptySession);
        }
        self.invalidate();
        self.session = String::from(session);
        self.subject = None;
        self.floor = None;
        Ok(())
    }

    /// Install a trusted descriptor bundle with its HTTP or build tag.
    /// An interpretation change invalidates old evidence, not the floor.
    /// Switching services requires a new client.
    pub fn refresh_catalog(&mut self, catalog: Catalog, etag: &str) -> Result<(), ClientError> {
        if etag.is_empty() {
            return Err(ClientError::EmptyEtag);
        }
        let Some(service) = self.catalog.api_service() else {
            return Err(ClientError::NoService);
        };
        let Some(next) = catalog.api_service() else {
            return Err(ClientError::NoService);
        };
        if service != next {
            return Err(ClientError::NoService);
        }
        self.invalidate();
        self.catalog = catalog;
        self.loaded_etag = Some(String::from(etag));
        Ok(())
    }

    /// Interpret and install a refreshed client-only descriptor bundle in place,
    /// preserving the session, subject, freshness floor and dispatch counter.
    /// Unsupported declarations degrade to unknown as in [`Self::from_descriptors`].
    pub fn refresh_descriptors(
        &mut self,
        descriptors: &[u8],
        service: &str,
        extensions: crate::descriptor::AuthzExtensions,
        features: Features,
        etag: &str,
    ) -> Result<(), ClientError> {
        if etag.is_empty() {
            return Err(ClientError::EmptyEtag);
        }
        let catalog = match Catalog::read(
            descriptors,
            service,
            extensions,
            true,
            features == Features::Core,
        ) {
            Ok(catalog) => catalog,
            Err(error) => return Err(ClientError::Descriptors(error)),
        };
        self.refresh_catalog(catalog, etag)
    }

    fn take(&mut self, ticket: &Ticket) -> bool {
        if ticket.generation <= self.invalid_through
            || ticket.generation > self.issued
            || ticket.session != self.session
            || ticket.retention != self.retention
        {
            return false;
        }
        let Some(service) = self.catalog.api_service() else {
            return false;
        };
        if ticket.service != service {
            return false;
        }
        if self.retention == Retention::Single {
            self.invalid_through = self.issued;
        }
        true
    }

    fn reject(&mut self, reason: Rejection) -> Receipt {
        match self.retention {
            Retention::Single => {
                self.history = Vec::new();
                Receipt::Cleared(reason)
            }
            Retention::Multi => Receipt::Rejected(reason),
        }
    }

    /// End a fetch, whatever came of it. After an authoritative
    /// `PERMISSION_DENIED`, call [`Self::invalidate`] instead.
    pub fn finish(&mut self, ticket: Ticket, delivery: Delivery, now: Timestamp) -> Receipt {
        let (encoding, bytes) = match delivery {
            Delivery::RawBytes { encoding, bytes } => (encoding, bytes),
            Delivery::Typed(response) => return self.receive(ticket, &response, now),
            Delivery::Malformed => return self.receive_malformed(ticket),
            Delivery::TransportError | Delivery::Cancelled => {
                if !self.take(&ticket) {
                    return Receipt::Ignored;
                }
                return Receipt::Unchanged;
            }
        };
        let decoded = match encoding {
            Encoding::Protobuf => Response::decode_protobuf(&bytes),
            Encoding::ProtoJson => Response::decode_protojson(&bytes),
        };
        match decoded {
            Ok(response) => self.receive(ticket, &response, now),
            Err(ContextError::UnknownProfile) => {
                if !self.take(&ticket) {
                    return Receipt::Ignored;
                }
                self.reject(Rejection::WrongProfile)
            }
            Err(_) => self.receive_malformed(ticket),
        }
    }

    /// A reply arrived but failed wire decoding. For a transport failure
    /// instead, drop the ticket or [`Self::finish`] it as one.
    pub fn receive_malformed(&mut self, ticket: Ticket) -> Receipt {
        if !self.take(&ticket) {
            return Receipt::Ignored;
        }
        self.reject(Rejection::Malformed)
    }

    /// Consume one ticket. The newest intersecting context wins *before*
    /// expiry checks, so an expired revocation cannot revive an older allow.
    pub fn receive(&mut self, ticket: Ticket, response: &Response, now: Timestamp) -> Receipt {
        if !self.take(&ticket) {
            return Receipt::Ignored;
        }
        if let Err(reason) = envelope(response, &ticket.service, ticket.maximum, now) {
            return self.reject(reason);
        }
        let stamp = &response.stamp;
        let switched = subject_changed(&self.subject, &stamp.subject);
        if self.retention == Retention::Multi
            && !multi_floor_ok(switched, &self.floor, &ticket.floor, &stamp.token)
        {
            return self.reject(Rejection::StaleFloor);
        }
        let contexts = expanded_contexts(
            &self.catalog,
            &response.key_sets,
            response.profile,
            &response.contexts,
        );
        let discarded = response.discarded + (response.contexts.len() - contexts.len());
        let single = self.retention == Retention::Single;
        if single && !complete_root(response, &contexts) {
            self.history = Vec::new();
            return Receipt::Incomplete { discarded };
        }
        if single {
            return self.replace_snapshot(response, contexts, discarded);
        }
        if switched {
            return self.replace_snapshot(response, contexts, discarded);
        }
        self.install(response, contexts, discarded)
    }

    // Even overlapping replies with the same token must not switch the
    // subject back after this point (§3.8).
    fn replace_snapshot(
        &mut self,
        response: &Response,
        contexts: Vec<Projected>,
        discarded: usize,
    ) -> Receipt {
        self.invalidate();
        self.install(response, contexts, discarded)
    }

    // Only consecutive deliveries with the same token may share a slot.
    // Check the prior floor before overwriting it and require the last stored
    // frame to belong to the active slot so empty replies still separate
    // repeated tokens across an intervening era.
    fn snapshot_slot(&mut self, token: &String) -> u64 {
        if let Some(floor) = &self.floor
            && *floor == *token
            && self.next_slot > 0
        {
            let end = self.history.len();
            if end > 0 {
                let last = &self.history[end - 1];
                if last.slot == self.next_slot - 1 && last.stamp.token == *token {
                    return last.slot;
                }
            }
        }
        let slot = self.next_slot;
        self.next_slot += 1;
        slot
    }

    fn install(
        &mut self,
        response: &Response,
        contexts: Vec<Projected>,
        discarded: usize,
    ) -> Receipt {
        let stamp = &response.stamp;
        let slot = self.snapshot_slot(&stamp.token);
        self.subject = Some(stamp.subject.clone());
        self.floor = Some(stamp.token.clone());
        if !contexts.is_empty() {
            compact_history(&mut self.history, slot, &contexts);
            self.history.push(Frame {
                slot,
                stamp: stamp.clone(),
                profile: response.profile,
                contexts,
            });
        }
        let refresh = match &self.loaded_etag {
            None => {
                self.loaded_etag = Some(stamp.descriptor_etag.clone());
                RefreshAction::None
            }
            Some(tag) if *tag != stamp.descriptor_etag => RefreshAction::RefreshDescriptors,
            Some(_) => RefreshAction::None,
        };
        Receipt::Accepted { refresh, discarded }
    }

    /// Evaluate against one explicit clock reading. The view borrows all
    /// evidence, so a refresh cannot change it during an evaluation.
    pub fn at(&self, now: Timestamp) -> Advice<'_> {
        Advice {
            catalog: &self.catalog,
            history: &self.history,
            now,
            maximum: Profile::ScopedClaims,
        }
    }
}

fn context_superseded(
    anchor: &Name,
    same_slot: bool,
    incoming: &[Projected],
    start: usize,
) -> bool {
    let mut i = start;
    while i < incoming.len() {
        let candidate = &incoming[i].anchor;
        if same_slot {
            if *candidate == *anchor {
                return true;
            }
        } else if candidate.covers(anchor) {
            return true;
        }
        i += 1;
    }
    false
}

fn compact_contexts(
    mut contexts: Vec<Projected>,
    same_slot: bool,
    incoming: &[Projected],
) -> Vec<Projected> {
    let total = contexts.len();
    let mut kept_rev: Vec<Projected> = Vec::new();
    let mut i = 0;
    while i < total {
        let Some(context) = contexts.pop() else {
            break;
        };
        if !context_superseded(&context.anchor, same_slot, incoming, 0) {
            kept_rev.push(context);
        }
        i += 1;
    }
    let kept_len = kept_rev.len();
    let mut kept: Vec<Projected> = Vec::new();
    let mut j = 0;
    while j < kept_len {
        let Some(context) = kept_rev.pop() else {
            break;
        };
        kept.push(context);
        j += 1;
    }
    kept
}

fn compact_history(history: &mut Vec<Frame>, slot: u64, incoming: &[Projected]) {
    let total = history.len();
    if total == 0 {
        return;
    }
    let mut kept_rev: Vec<Frame> = Vec::new();
    let mut i = 0;
    while i < total {
        let Some(frame) = history.pop() else {
            break;
        };
        let same_slot = frame.slot == slot;
        let contexts = compact_contexts(frame.contexts, same_slot, incoming);
        if !contexts.is_empty() {
            kept_rev.push(Frame {
                slot: frame.slot,
                stamp: frame.stamp,
                profile: frame.profile,
                contexts,
            });
        }
        i += 1;
    }
    let kept_len = kept_rev.len();
    let mut j = 0;
    while j < kept_len {
        let Some(frame) = kept_rev.pop() else {
            break;
        };
        history.push(frame);
        j += 1;
    }
}

fn expired_prefix(history: &[Frame], now: Timestamp) -> usize {
    if history.is_empty() || !history[0].stamp.expires.is_expired_at(now) {
        return 0;
    }
    let mut slot_start = 0;
    let mut i = 1;
    while i < history.len() {
        let next_start = if history[i].slot != history[i - 1].slot {
            i
        } else {
            slot_start
        };
        if !history[i].stamp.expires.is_expired_at(now) {
            return next_start;
        }
        slot_start = next_start;
        i += 1;
    }
    history.len()
}

fn retain_slots_prefix(history: &[Frame], max_slots: usize) -> usize {
    if max_slots == 0 {
        return history.len();
    }
    let mut distinct = 0;
    let mut last_slot: Option<u64> = None;
    let mut i = history.len();
    while i > 0 {
        i -= 1;
        let slot = history[i].slot;
        let changed = match last_slot {
            None => true,
            Some(prev) => prev != slot,
        };
        if changed {
            if distinct == max_slots {
                return i + 1;
            }
            last_slot = Some(slot);
            distinct += 1;
        }
    }
    0
}

fn envelope(
    response: &Response,
    service: &str,
    maximum: Profile,
    now: Timestamp,
) -> Result<(), Rejection> {
    let stamp = &response.stamp;
    if stamp.service != service {
        return Err(Rejection::WrongService);
    }
    if !profile_within(response.profile, maximum) {
        return Err(Rejection::WrongProfile);
    }
    if stamp.expires.is_expired_at(now) {
        return Err(Rejection::Expired);
    }
    if stamp.token.is_empty()
        || stamp.subject.is_empty()
        || stamp.descriptor_etag.is_empty()
        || response.contexts.len() > max_contexts()
        || response.discarded > max_contexts() - response.contexts.len()
        || response_context_collision(&response.contexts)
    {
        return Err(Rejection::Malformed);
    }
    match crate::context::validate_response_key_sets(&response.key_sets) {
        Ok(()) => Ok(()),
        Err(_) => Err(Rejection::Malformed),
    }
}

fn complete_root(response: &Response, contexts: &[Projected]) -> bool {
    response.discarded == 0
        && response.contexts.len() == 1
        && contexts.len() == 1
        && contexts[0].anchor.is_root()
        && !response.contexts[0].descendants_omitted
}

/// One validated stateless Grant-Shaped root snapshot (§4.4).
/// Check [`Self::refresh`] before gating consent on declared effect.
#[must_use = "check descriptor drift before relying on stateless advice"]
pub struct RootSnapshot<'a> {
    catalog: &'a Catalog,
    history: Vec<Frame>,
    now: Timestamp,
    refresh: RefreshAction,
    discarded: usize,
}

impl RootSnapshot<'_> {
    /// Did the reply pass complete Grant-Shaped root validation?
    pub fn accepted(&self) -> bool {
        !self.history.is_empty()
    }

    /// Refresh signal against the caller-supplied loaded descriptor ETag.
    pub fn refresh(&self) -> RefreshAction {
        self.refresh
    }

    /// Total contexts dropped by decoding and catalog validation.
    pub fn discarded_contexts(&self) -> usize {
        self.discarded
    }

    /// The server's `descriptor_etag` when the reply was accepted.
    pub fn descriptor_etag(&self) -> Option<&str> {
        if self.history.is_empty() {
            None
        } else {
            Some(self.history[0].stamp.descriptor_etag.as_str())
        }
    }

    /// Evaluate offers, aliases, usable listings and allowed keys against
    /// this stateless root snapshot without re-parsing descriptors.
    pub fn advice(&self) -> Advice<'_> {
        Advice {
            catalog: self.catalog,
            history: &self.history,
            now: self.now,
            maximum: Profile::GrantShaped,
        }
    }
}

impl Catalog {
    /// Validate a single authenticated Grant-Shaped root response for
    /// stateless per-request evaluation (§4.4) without consuming this catalog.
    /// Pass the loaded descriptors' HTTP, build-time or recorded ETag as
    /// `loaded_etag` to surface drift through [`RootSnapshot::refresh`].
    pub fn root_snapshot(
        &self,
        response: &Response,
        loaded_etag: Option<&str>,
        now: Timestamp,
    ) -> RootSnapshot<'_> {
        let mut history = Vec::new();
        let mut refresh = RefreshAction::None;
        let mut discarded = 0;
        if let Some(service) = self.api_service()
            && let Ok(()) = envelope(response, service, Profile::GrantShaped, now)
        {
            let contexts = expanded_contexts(
                self,
                &response.key_sets,
                response.profile,
                &response.contexts,
            );
            discarded = response.discarded + (response.contexts.len() - contexts.len());
            if complete_root(response, &contexts) {
                if let Some(expected) = loaded_etag
                    && response.stamp.descriptor_etag.as_str() != expected
                {
                    refresh = RefreshAction::RefreshDescriptors;
                }
                history.push(Frame {
                    slot: 0,
                    stamp: response.stamp.clone(),
                    profile: response.profile,
                    contexts,
                });
            }
        }
        RootSnapshot {
            catalog: self,
            history,
            now,
            refresh,
            discarded,
        }
    }

    /// Stateless advice from a single authenticated Grant-Shaped root
    /// response. A malformed, partial, expired or mismatched reply provides
    /// no evidence. Static restrictions still apply. No tokens are saved.
    /// Use [`Self::root_snapshot`] to compare a loaded `descriptor_etag`
    /// or evaluate listings and aliases without re-parsing descriptors.
    pub fn offer_from_root(
        &self,
        response: &Response,
        call: Call<'_>,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Result<Offer, Unavailable> {
        self.root_snapshot(response, None, now)
            .advice()
            .offer(call, ceiling)
    }
}

fn has_live(
    history: &[Frame],
    latest: &[(usize, usize)],
    now: Timestamp,
    maximum: Profile,
) -> bool {
    for pair in latest {
        if frame_live(&history[pair.0], now, Some(maximum)) {
            return true;
        }
    }
    false
}

/// A read-only view of the client's evidence at a host-supplied time.
#[derive(Clone, Copy)]
pub struct Advice<'a> {
    catalog: &'a Catalog,
    history: &'a [Frame],
    now: Timestamp,
    maximum: Profile,
}

impl Advice<'_> {
    /// Cap the claims used to prove an offer without undoing supersession
    /// or hiding a conflicting denial from a higher profile.
    #[must_use]
    pub fn with_profile(mut self, maximum: Profile) -> Self {
        self.maximum = maximum;
        self
    }

    fn winning_slot(self, filter: &AnchorFilter) -> Option<u64> {
        let mut i = self.history.len();
        while i > 0 {
            i -= 1;
            if frame_has_anchor(&self.history[i], filter) {
                return Some(self.history[i].slot);
            }
        }
        None
    }

    fn evaluate_key(
        self,
        key: &String,
        target: &Name,
        now: Timestamp,
        maximum: Profile,
    ) -> (Verdict, Option<u64>) {
        self.evaluate_target(key, &QueryTarget::Concrete(target.clone()), now, maximum)
    }

    fn evaluate_target(
        self,
        key: &String,
        target: &QueryTarget,
        now: Timestamp,
        maximum: Profile,
    ) -> (Verdict, Option<u64>) {
        let domain = target_patterns(self.catalog, key);
        let candidates = match target {
            QueryTarget::Concrete(name) => {
                if !in_domain(domain, name) {
                    return (Verdict::Unloaded, None);
                }
                Vec::new()
            }
            QueryTarget::Wildcard(pattern) => {
                let candidates = restrict_domain(domain, pattern);
                if candidates.is_empty() {
                    return (Verdict::Unloaded, None);
                }
                candidates
            }
        };
        let filter = AnchorFilter::Target(target.clone());
        let Some(slot) = self.winning_slot(&filter) else {
            return (Verdict::Unloaded, None);
        };
        let latest = latest_contexts(self.history, slot, &filter);
        // Expired and higher-profile claims can still contradict a live proof.
        let all = claims_for_latest(self.history, &latest, key);
        let conflict = match target {
            QueryTarget::Concrete(name) => target_conflict(name, &all),
            QueryTarget::Wildcard(_) => claims_conflict(&candidates, &all),
        };
        if conflict {
            return (Verdict::Unloaded, Some(slot));
        }
        let live = self.live_claims(&latest, key, now, Some(maximum));
        let verdict = match target {
            QueryTarget::Concrete(name) => target_verdict(&live, name),
            QueryTarget::Wildcard(pattern) => {
                let fixed = pattern_fixed_prefix(pattern);
                if wildcard_allowed(&live, &candidates, &fixed, 0) {
                    Verdict::Allow
                } else if wildcard_denied(&live, &candidates, 0) {
                    Verdict::DenyPolicy
                } else {
                    Verdict::Unloaded
                }
            }
        };
        (verdict, Some(slot))
    }

    fn live_claims(
        self,
        latest: &[(usize, usize)],
        key: &String,
        now: Timestamp,
        maximum: Option<Profile>,
    ) -> Vec<Claim> {
        let mut out: Vec<Claim> = Vec::new();
        let mut i = 0;
        while i < latest.len() {
            let (fi, ci) = latest[i];
            if frame_live(&self.history[fi], now, maximum) {
                live_claims_in_context(&self.history[fi].contexts[ci], key, &mut out, 0);
            }
            i += 1;
        }
        out
    }

    fn combine_targets(self, results: Vec<(Verdict, Option<u64>)>) -> Verdict {
        if results.is_empty() {
            return Verdict::Defer;
        }
        if let Some(immediate) = combine_targets_immediate(&results, 0) {
            return immediate;
        }
        let mut slot: Option<u64> = None;
        let mut unloaded = false;
        let mut mismatched = false;
        let mut conditional = false;
        let mut i = 0;
        while i < results.len() {
            if combine_target_allowed(&results, i, &mut slot) {
                mismatched = true;
            }
            if results[i].0 == Verdict::Conditional {
                conditional = true;
            }
            if results[i].0 == Verdict::Unloaded {
                unloaded = true;
            }
            i += 1;
        }
        if unloaded {
            return Verdict::Unloaded;
        }
        if conditional {
            return Verdict::Conditional;
        }
        if !mismatched && slot.is_some() {
            Verdict::Allow
        } else {
            Verdict::Unloaded
        }
    }

    fn wildcard_shorthand(method: &Method, check: &Check) -> bool {
        let filtered = method.item_filter.is_some()
            && !method.requirements.is_empty()
            && method.requirements[0].permission.key == check.permission.key;
        let resource_target = matches!(check.target, crate::descriptor::Target::Resource(_));
        filtered || resource_target
    }

    /// Only an ALLOW over every name an unresolved segment could stand for
    /// proves anything about it (§3.4).
    fn push_candidates(
        self,
        key: &String,
        ranges: &[Pattern],
        now: Timestamp,
        results: &mut Vec<(Verdict, Option<u64>)>,
    ) {
        for range in ranges {
            let target = QueryTarget::Wildcard(range.clone());
            let (verdict, slot) = self.evaluate_target(key, &target, now, self.maximum);
            if verdict == Verdict::Allow {
                results.push((verdict, slot));
            } else {
                results.push((Verdict::Unloaded, slot));
            }
        }
    }

    fn evaluate_checks(
        self,
        method: &Method,
        checks: &[Check],
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Verdict {
        if ceiling_denies(checks, ceiling, 0) {
            return Verdict::DenyCeiling;
        }
        let mut results: Vec<(Verdict, Option<u64>)> = Vec::new();
        let mut i = 0;
        while i < checks.len() {
            let check = &checks[i];
            match &check.address {
                Address::Unbound => return Verdict::Defer,
                Address::Unknown => results.push((Verdict::Unloaded, None)),
                Address::Concrete(target) => {
                    results.push(self.evaluate_key(
                        &check.permission.key,
                        target,
                        now,
                        self.maximum,
                    ));
                }
                Address::Missing(ranges) => {
                    // Widening an in-place hint must not turn an actual
                    // wildcard Get or Search into a universal client check.
                    if Self::wildcard_shorthand(method, check) && check.has_wildcard() {
                        return Verdict::Defer;
                    }
                    self.push_candidates(&check.permission.key, ranges, now, &mut results);
                }
                Address::Wildcard(pattern) => {
                    if Self::wildcard_shorthand(method, check) {
                        return Verdict::Defer;
                    }
                    results.push(self.evaluate_target(
                        &check.permission.key,
                        &QueryTarget::Wildcard(pattern.clone()),
                        now,
                        self.maximum,
                    ));
                }
            }
            i += 1;
        }
        self.combine_targets(results)
    }

    /// Predict one request, including guards, dynamic checks and batch items.
    pub fn offer(self, call: Call<'_>, ceiling: &Ceiling) -> Result<Offer, Unavailable> {
        self.offer_with_aliases(call, ceiling, &[])
    }

    /// Use current client-side alias knowledge (§3.4). A range that can
    /// change parent or depth gives `Unloaded`, even under a broad allow.
    /// A malformed or ambiguous hint list yields [`Verdict::Defer`].
    pub fn offer_with_aliases(
        self,
        call: Call<'_>,
        ceiling: &Ceiling,
        aliases: &[AliasHint],
    ) -> Result<Offer, Unavailable> {
        let now = self.now;
        let Some(method) = self.catalog.method(call.rpc) else {
            if ceiling.read_only() {
                return Err(Unavailable::Effect);
            }
            return Ok(Offer::Atomic(Verdict::Defer));
        };
        method.availability(ceiling)?;
        match &method.disposition {
            Disposition::HandlerPolicy(_) | Disposition::Undeclared => {
                return Ok(Offer::Atomic(Verdict::Defer));
            }
            Disposition::Unimplemented => return Err(Unavailable::Unimplemented),
            Disposition::Requirements => {}
        }
        let aliases = crate::alias::Aliases::Advisory(aliases);
        if !aliases.valid_for_catalog(self.catalog) {
            return Ok(Offer::Atomic(Verdict::Defer));
        }
        let plan = match crate::request::bind_with_aliases(self.catalog, method, call, aliases) {
            Ok(plan) => plan,
            Err(_) => return Ok(Offer::Atomic(Verdict::Defer)),
        };
        let always_partial = match &method.batch {
            Some(batch) => matches!(batch.partial, crate::descriptor::PartialSuccess::Always),
            None => false,
        };
        let plan_partial = plan.partial;
        let partial = if plan_partial { true } else { always_partial };
        if !partial {
            return Ok(Offer::Atomic(
                self.atomic_batch_verdict(method, &plan, ceiling, now),
            ));
        }
        let operation = if plan.operation.is_empty() {
            Verdict::Allow
        } else {
            self.evaluate_checks(method, &plan.operation, ceiling, now)
        };
        if operation == Verdict::Defer {
            return Ok(Offer::Atomic(Verdict::Defer));
        }
        if operation == Verdict::DenyPolicy || operation == Verdict::DenyCeiling {
            let items = filled_items(operation, plan.items.len(), 0);
            return Ok(Offer::Partial { operation, items });
        }
        if plan.items.is_empty() {
            return Ok(Offer::Atomic(Verdict::Defer));
        }
        let items = self.partial_item_verdicts(method, &plan, ceiling, now);
        Ok(Offer::Partial { operation, items })
    }

    fn atomic_batch_verdict(
        self,
        method: &Method,
        plan: &crate::request::Plan,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Verdict {
        let mut checks: Vec<Check> = Vec::new();
        push_checks(&mut checks, &plan.operation, 0);
        let mut bindable = !plan.invalid;
        let mut item_index = 0;
        while item_index < plan.items.len() {
            let item = &plan.items[item_index];
            if item.is_unnamed() {
                bindable = false;
            }
            push_checks(&mut checks, &item.checks, 0);
            item_index += 1;
        }
        // Without items there is nothing to bind what each item requires.
        if let Some(blank) = &plan.blank
            && !blank.checks.is_empty()
        {
            bindable = false;
            push_checks(&mut checks, &blank.checks, 0);
        }
        // The ceiling is static, so it decides before anything is bound.
        if ceiling_denies(&checks, ceiling, 0) {
            return Verdict::DenyCeiling;
        }
        if !bindable || checks.is_empty() {
            return Verdict::Defer;
        }
        let verdict = self.evaluate_checks(method, &checks, ceiling, now);
        // The server refuses an empty batch, so never advise it.
        if plan.blank.is_some() && verdict == Verdict::Allow {
            return Verdict::Defer;
        }
        verdict
    }

    fn partial_item_verdict(
        self,
        method: &Method,
        plan: &crate::request::Plan,
        item: &crate::request::Item,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Verdict {
        let combined = combined_checks(&plan.operation, &item.checks);
        if ceiling_denies(&combined, ceiling, 0) {
            return Verdict::DenyCeiling;
        }
        if plan.invalid || item.invalid || item.is_unnamed() || item.checks.is_empty() {
            return Verdict::Defer;
        }
        self.evaluate_checks(method, &combined, ceiling, now)
    }

    fn partial_item_verdicts(
        self,
        method: &Method,
        plan: &crate::request::Plan,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Vec<Verdict> {
        let mut items: Vec<Verdict> = Vec::new();
        let mut i = 0;
        while i < plan.items.len() {
            items.push(self.partial_item_verdict(method, plan, &plan.items[i], ceiling, now));
            i += 1;
        }
        items
    }

    /// Universal listing for a chosen scope. Require one shared snapshot
    /// and a covering, hole-free proof for each unconditional requirement.
    pub fn usable_methods_at(self, scope: &Name, ceiling: &Ceiling) -> Vec<String> {
        let mut out = Vec::new();
        for method in self.catalog.methods() {
            if matches!(method.disposition, Disposition::Requirements)
                && let Ok(()) = method.availability(ceiling)
                && self.method_usable_at_scope(method, scope, self.now)
            {
                out.push(method.rpc.clone());
            }
        }
        out
    }

    /// Existential discovery. For each unconditional key return the regions
    /// in which the client has a live ALLOW. A narrower, newer context can
    /// supersede an old region even if the newer proof has already expired.
    pub fn discover(self, ceiling: &Ceiling) -> Vec<UsableMethod> {
        let mut out = Vec::new();
        for method in self.catalog.methods() {
            if !matches!(method.disposition, Disposition::Requirements) {
                continue;
            }
            if let Err(_) = method.availability(ceiling) {
                continue;
            }
            let mut requirements = Vec::new();
            if self.method_usable_at_root(method, self.now, &mut requirements) {
                out.push(UsableMethod {
                    rpc: method.rpc.clone(),
                    requirements,
                });
            }
        }
        out
    }

    fn method_usable_at_scope(self, method: &Method, scope: &Name, now: Timestamp) -> bool {
        let mut shared: Option<u64> = None;
        let mut checked = false;
        let mut i = 0;
        while i < method.requirements.len() {
            let requirement = &method.requirements[i];
            i += 1;
            if requirement.condition.is_some() {
                continue;
            }
            checked = true;
            let key = &requirement.permission.key;
            if self.catalog.key(key).is_none() {
                return false;
            }
            let targets = requirement.binding.target_patterns();
            let mut binds = false;
            let mut j = 0;
            while j < targets.len() {
                if targets[j].reaches(scope) {
                    binds = true;
                    break;
                }
                j += 1;
            }
            if !binds {
                return false;
            }
            let domain = target_patterns(self.catalog, key);
            if domain.is_empty() {
                return false;
            }
            let Some(slot) = self.scope_slot(key, scope, domain, now) else {
                return false;
            };
            match &shared {
                None => shared = Some(slot),
                Some(prior) => {
                    if *prior != slot {
                        return false;
                    }
                }
            }
        }
        checked
    }

    fn key_root_regions(self, key: &String, domain: &[Pattern], now: Timestamp) -> Vec<Region> {
        let mut out: Vec<Region> = Vec::new();
        let mut slots: Vec<u64> = Vec::new();
        collect_slots_back(self.history, &mut slots, self.history.len());
        let mut t = 0;
        while t < slots.len() {
            let extra = self.slot_root_regions(key, domain, now, &slots, t);
            push_unique_regions(&mut out, &extra);
            t += 1;
        }
        out
    }

    fn slot_root_regions(
        self,
        key: &String,
        domain: &[Pattern],
        now: Timestamp,
        slots: &[u64],
        t: usize,
    ) -> Vec<Region> {
        let mut out: Vec<Region> = Vec::new();
        let latest = latest_contexts(self.history, slots[t], &AnchorFilter::Any);
        let all = claims_for_latest(self.history, &latest, key);
        let live = self.live_claims(&latest, key, now, Some(self.maximum));
        let mut i = 0;
        while i < live.len() {
            let claim = &live[i];
            if slot_claim_selected(self.history, slots, t, domain, &all, claim) {
                let region = claim.region.clone();
                push_unique_region(&mut out, &region);
            }
            i += 1;
        }
        out
    }

    fn method_usable_at_root(
        self,
        method: &Method,
        now: Timestamp,
        requirements: &mut Vec<Coverage>,
    ) -> bool {
        let mut checked = false;
        let mut i = 0;
        while i < method.requirements.len() {
            let requirement = &method.requirements[i];
            i += 1;
            if requirement.condition.is_some() {
                continue;
            }
            checked = true;
            let key = &requirement.permission.key;
            if self.catalog.key(key).is_none() {
                return false;
            }
            let domain = target_patterns(self.catalog, key);
            if domain.is_empty() {
                return false;
            }
            let found = self.key_root_regions(key, domain, now);
            if found.is_empty() {
                return false;
            }
            requirements.push(Coverage {
                key: key.clone(),
                regions: found,
            });
        }
        checked
    }

    /// Proven keys in UTF-16 order. `None` means the winning snapshot has
    /// no usable context; `Some([])` means evidence exists but proves no
    /// keys. At the service root this reports existential coverage.
    pub fn allowed_keys(self, target: &Name) -> Option<Vec<String>> {
        if !target.is_root() && !self.catalog.is_resource(target) {
            return None;
        }
        let filter = if target.is_root() {
            AnchorFilter::Any
        } else {
            AnchorFilter::Target(QueryTarget::Concrete(target.clone()))
        };
        let Some(slot) = self.winning_slot(&filter) else {
            return None;
        };
        let latest = latest_contexts(self.history, slot, &filter);
        let mut out = Vec::new();
        for entry in self.catalog.keys() {
            let key = &entry.permission.key;
            let domain = &entry.patterns;
            let allowed = if target.is_root() {
                !self.key_root_regions(key, domain, self.now).is_empty()
            } else {
                entry.reaches(target) && self.scope_allowed(key, target, domain, self.now)
            };
            if allowed {
                crate::context::insert_sorted_text(&mut out, key);
            }
        }
        if out.is_empty() && !has_live(self.history, &latest, self.now, self.maximum) {
            return None;
        }
        Some(out)
    }

    fn scope_allowed(self, key: &String, scope: &Name, domain: &[Pattern], now: Timestamp) -> bool {
        self.scope_slot(key, scope, domain, now).is_some()
    }

    fn scope_slot(
        self,
        key: &String,
        scope: &Name,
        domain: &[Pattern],
        now: Timestamp,
    ) -> Option<u64> {
        let filter = AnchorFilter::Scope {
            scope: scope.clone(),
            domain: domain.to_vec(),
        };
        let Some(slot) = self.winning_slot(&filter) else {
            return None;
        };
        let latest = latest_contexts(self.history, slot, &filter);
        let all = claims_for_latest(self.history, &latest, key);
        if scope_conflict(domain, scope, &all) {
            return None;
        }
        let live = self.live_claims(&latest, key, now, Some(self.maximum));
        let mut i = 0;
        while i < live.len() {
            if live[i].kind == Kind::Allow && region_covers_scope(scope, &live[i]) {
                return Some(slot);
            }
            i += 1;
        }
        None
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::Name;
    use crate::context::{Context, Group, KeySet, Kind, Response, Scope, Stamp};
    use crate::descriptor::Catalog;
    use crate::freshness::Timestamp;
    use crate::policy::{Ceiling, Limit, ResourceType};
    use crate::request::{EncodedCall, Encoding};

    const SERVICE: &str = "widgets.v1.WidgetService";

    fn catalog() -> Catalog {
        Catalog::interpret(include_bytes!("../tests/fixtures/widgets.pb"), SERVICE).unwrap()
    }

    fn name(value: &str) -> Name {
        Name::parse(value).unwrap()
    }

    fn now() -> Timestamp {
        Timestamp::new(1_000, 0).unwrap()
    }

    fn stamp(subject: &str, token: &str, etag: &str, expires: i64) -> Stamp {
        Stamp {
            service: String::from("widgets.example"),
            descriptor_etag: String::from(etag),
            subject: String::from(subject),
            token: String::from(token),
            expires: Timestamp::new(expires, 0).unwrap(),
        }
    }

    fn team_context(anchor: &str, kind: Kind, _key: &str) -> Context {
        Context {
            anchor: name(anchor),
            requested_anchors: vec![name(anchor)],
            claims: vec![Group {
                scope: Scope::Resource(name(anchor)),
                key_set: 1,
                kind,
                holes: Vec::new(),
            }],
            descendants_omitted: false,
        }
    }

    fn response(stamp: Stamp, profile: Profile, contexts: Vec<Context>) -> Response {
        Response {
            stamp,
            profile,
            key_sets: vec![KeySet {
                id: 1,
                keys: vec![String::from("widgets.get")],
            }],
            contexts,
            discarded: 0,
        }
    }

    fn response_with_keys(
        stamp: Stamp,
        profile: Profile,
        contexts: Vec<Context>,
        keys: Vec<&str>,
    ) -> Response {
        let mut texts: Vec<String> = Vec::new();
        let mut i = 0;
        while i < keys.len() {
            texts.push(String::from(keys[i]));
            i += 1;
        }
        Response {
            stamp,
            profile,
            key_sets: vec![KeySet { id: 1, keys: texts }],
            contexts,
            discarded: 0,
        }
    }

    fn list_call(parent: &str) -> EncodedCall {
        let mut body = vec![0x0a];
        body.push(parent.len() as u8);
        body.extend_from_slice(parent.as_bytes());
        EncodedCall {
            rpc: ("widgets.v1.WidgetService/ListWidgets").into(),
            encoding: Encoding::Protobuf,
            body,
        }
    }

    fn get_call(target: &str) -> EncodedCall {
        let mut body = vec![0x0a];
        body.push(target.len() as u8);
        body.extend_from_slice(target.as_bytes());
        EncodedCall {
            rpc: ("widgets.v1.WidgetService/GetWidget").into(),
            encoding: Encoding::Protobuf,
            body,
        }
    }

    #[test]
    fn dispatch_advances_generation_and_rejects_bad_anchors() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let root = Name::root();
        let (query, ticket) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        assert_eq!(query.service.as_bytes(), b"widgets.example");
        assert_eq!(query.anchors.len(), 1);
        assert!(query.floor.is_none());
        assert_eq!(ticket.generation, 1);
        let (_, ticket2) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        assert_eq!(ticket2.generation, 2);
        let bad = name("companies/A/teams");
        assert_eq!(
            client.dispatch(vec![bad], Profile::GrantShaped).err(),
            Some(ClientError::InvalidAnchor)
        );
        assert_eq!(
            client.dispatch(Vec::new(), Profile::GrantShaped).err(),
            Some(ClientError::EmptyAnchors)
        );
    }

    #[test]
    fn receive_consumes_ticket_and_evaluates_concrete_target() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let response = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        let receipt = client.receive(ticket, &response, now());
        assert!(receipt.accepted());
        assert_eq!(receipt.refresh(), RefreshAction::None);

        let call = get_call("companies/A/teams/B/widgets/w1");
        let offer = client
            .at(now())
            .offer(call.as_call(), &Ceiling::Unrestricted)
            .unwrap();
        match offer {
            Offer::Atomic(Verdict::Allow) => {}
            _ => panic!("expected allow"),
        }

        let (_, ticket2) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let receipt2 = client.receive(ticket2, &response, now());
        assert!(receipt2.accepted());
    }

    #[test]
    fn expired_newer_snapshot_does_not_resurrect_older_allow() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, t1) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let first = response(
            stamp("alice", "t1", "e1", 5_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(t1, &first, now()).accepted());

        let (_, t2) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let second = response(
            stamp("alice", "t2", "e1", 1_500),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(t2, &second, now()).accepted());

        let call = get_call("companies/A/teams/B/widgets/w1");
        match client
            .at(Timestamp::new(2_000, 0).unwrap())
            .offer(call.as_call(), &Ceiling::Unrestricted)
            .unwrap()
        {
            Offer::Atomic(Verdict::Unloaded) => {}
            _ => panic!("expired newer snapshot must not fall back"),
        }
    }

    #[test]
    fn etag_drift_and_sign_in_reset() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let root = Name::root();
        let (_, t1) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        let first = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert_eq!(
            client.receive(t1, &first, now()).refresh(),
            RefreshAction::None
        );
        let (_, t2) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        let drift = response(
            stamp("alice", "t2", "e2", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert_eq!(
            client.receive(t2, &drift, now()).refresh(),
            RefreshAction::RefreshDescriptors
        );
        client.sign_in("s2").unwrap();
        assert!(client.history.is_empty());
        assert!(client.subject.is_none());
        assert!(client.floor.is_none());
    }

    #[test]
    fn single_retention_requires_complete_root() {
        let mut client = Client::new(catalog(), "s1", Retention::Single).unwrap();
        let root = Name::root();
        let (_, t1) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        let mut ctx = team_context("companies/A/teams/B", Kind::Allow, "widgets.get");
        ctx.anchor = Name::root();
        ctx.scope_set_root();
        let complete = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![ctx],
        );
        assert!(client.receive(t1, &complete, now()).accepted());
        assert_eq!(client.history.len(), 1);

        let (_, t2) = client.dispatch(vec![root], Profile::GrantShaped).unwrap();
        let incomplete = response(
            stamp("alice", "t2", "e1", 2_000),
            Profile::GrantShaped,
            vec![
                team_context("companies/A/teams/B", Kind::Allow, "widgets.get"),
                team_context("companies/A/teams/C", Kind::Allow, "widgets.get"),
            ],
        );
        assert!(matches!(
            client.receive(t2, &incomplete, now()),
            Receipt::Incomplete { discarded: 0 }
        ));
        assert!(client.history.is_empty());
    }

    #[test]
    fn sign_in_invalidates_older_ticket() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let root = Name::root();
        let (_, ticket) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        client.sign_in("s2").unwrap();
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(!client.receive(ticket, &resp, now()).accepted());
    }

    #[test]
    fn multi_subject_change_requires_floor() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, t1) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let r1 = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(t1, &r1, now()).accepted());
        // Dispatch before allowing a subject change: floor is t1.
        let (_, t2) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let r2 = response(
            stamp("bob", "t2", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(t2, &r2, now()).accepted());
        assert_eq!(client.subject.as_ref().unwrap().as_bytes(), b"bob");
        // Repeating the current token with the wrong saved floor is rejected.
        let (_, t3) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let r3 = response(
            stamp("carol", "t3", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        // The ticket was built with floor t2, so this is accepted.
        assert!(client.receive(t3, &r3, now()).accepted());
    }

    #[test]
    fn availability_blocks_before_snapshots() {
        let client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let call = get_call("companies/A/teams/B/widgets/w1");
        let denied = Ceiling::Restricted(vec![Limit {
            resource: ResourceType::Exact(String::from("other/Thing")),
            class: crate::descriptor::AccessClass::Read,
        }]);
        assert_eq!(
            client.at(now()).offer(call.as_call(), &denied).err(),
            Some(Unavailable::Ceiling)
        );
    }

    trait RootScope {
        fn scope_set_root(&mut self);
    }

    impl RootScope for Context {
        fn scope_set_root(&mut self) {
            self.claims[0].scope = Scope::Root;
        }
    }

    #[test]
    fn per_context_error_discards_only_context() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let good = name("companies/A/teams/B");
        let bad = name("companies/A/teams/C");
        let (_, ticket) = client
            .dispatch(vec![good.clone(), bad.clone()], Profile::ScopedClaims)
            .unwrap();
        let mut invalid = team_context("companies/A/teams/C", Kind::Allow, "widgets.get");
        invalid.claims[0].key_set = 99;
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::ScopedClaims,
            vec![
                team_context("companies/A/teams/B", Kind::Allow, "widgets.get"),
                invalid,
            ],
        );
        let receipt = client.receive(ticket, &resp, now());
        assert!(receipt.accepted());
        assert_eq!(receipt.discarded_contexts(), 1);
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client
                .at(now())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Allow)
        ));
        let call_c = get_call("companies/A/teams/C/widgets/w1");
        assert!(matches!(
            client
                .at(now())
                .offer(call_c.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    /// §4.4 lists what discards a context, and size is not on the list. Keys
    /// the client does not define are skipped (§3.7).
    #[test]
    fn a_large_context_is_not_discarded() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client.dispatch(vec![team], Profile::GrantShaped).unwrap();
        let mut resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        let id = resp.contexts[0].claims[0].key_set;
        for set in resp.key_sets.iter_mut().filter(|set| set.id == id) {
            set.keys = vec![String::from("widgets.get")];
            for i in 0..20_000 {
                set.keys.push(format!("widgets.z{i:05}"));
            }
        }
        let receipt = client.receive(ticket, &resp, now());
        assert!(receipt.accepted());
        assert_eq!(receipt.discarded_contexts(), 0);
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client
                .at(now())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Allow)
        ));
    }

    #[test]
    fn duplicate_anchor_rejects_whole_response() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let ctx = team_context("companies/A/teams/B", Kind::Allow, "widgets.get");
        let mut ctx2 = team_context("companies/A/teams/B", Kind::Allow, "widgets.get");
        ctx2.requested_anchors = vec![name("companies/A/teams/C")];
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![ctx, ctx2],
        );
        let receipt = client.receive(ticket, &resp, now());
        assert!(!receipt.accepted());
    }

    #[test]
    fn same_token_conflict_is_unloaded() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::ScopedClaims)
            .unwrap();
        let allow = team_context("companies/A/teams/B", Kind::Allow, "widgets.get");
        let mut deny = team_context("companies/A/teams/B/widgets/w1", Kind::Deny, "widgets.get");
        deny.requested_anchors = vec![name("companies/A/teams/B/widgets/w1")];
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::ScopedClaims,
            vec![allow, deny],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client
                .at(now())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    #[test]
    fn wildcard_allow_and_deny() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::ScopedClaims)
            .unwrap();
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::ScopedClaims,
            vec![Context {
                anchor: team.clone(),
                requested_anchors: vec![team.clone()],
                claims: vec![Group {
                    scope: Scope::Resource(name("companies/A/teams/B")),
                    key_set: 1,
                    kind: Kind::Allow,
                    holes: Vec::new(),
                }],
                descendants_omitted: false,
            }],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        let mut body = vec![0x0a];
        body.push(20);
        body.extend_from_slice(b"companies/A/teams/-");
        let call = EncodedCall {
            rpc: ("widgets.v1.WidgetService/GetWidget").into(),
            encoding: Encoding::Protobuf,
            body,
        };
        assert!(matches!(
            client
                .at(now())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Defer)
        ));
    }

    #[test]
    fn scope_listing_requires_covering_allow() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        let keys = client.at(now()).allowed_keys(&team).unwrap();
        let mut found = false;
        let mut i = 0;
        while i < keys.len() {
            if keys[i].as_bytes() == b"widgets.get" {
                found = true;
            }
            i += 1;
        }
        assert!(found);
        let empty = client.at(now()).allowed_keys(&name("companies/A/teams/C"));
        assert!(empty.is_none());
    }

    #[test]
    fn wildcard_list_allow_and_root_listing() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let company = name("companies/A");
        let (_, ticket) = client
            .dispatch(vec![company.clone()], Profile::GrantShaped)
            .unwrap();
        let mut ctx = team_context("companies/A", Kind::Allow, "widgets.list");
        ctx.claims[0].scope = Scope::Resource(company.clone());
        let resp = response_with_keys(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![ctx],
            vec!["widgets.list"],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        let wildcard = list_call("companies/A/teams/-");
        assert!(matches!(
            client
                .at(now())
                .offer(wildcard.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Allow)
        ));
        let wildcard_other = list_call("companies/B/teams/-");
        assert!(matches!(
            client
                .at(now())
                .offer(wildcard_other.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
        let keys = client.at(now()).allowed_keys(&Name::root()).unwrap();
        let mut found = false;
        let mut i = 0;
        while i < keys.len() {
            if keys[i].as_bytes() == b"widgets.list" {
                found = true;
            }
            i += 1;
        }
        assert!(found);
    }

    #[test]
    fn note_authoritative_denial_evicts_evidence_but_keeps_floor() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        assert_eq!(client.floor.as_ref().unwrap().as_bytes(), b"t1");
        client.invalidate();
        assert!(client.history.is_empty());
        assert_eq!(client.floor.as_ref().unwrap().as_bytes(), b"t1");
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client
                .at(now())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    #[test]
    fn response_profile_and_key_set_errors_reject() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, t1) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let scoped = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::ScopedClaims,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(!client.receive(t1, &scoped, now()).accepted());
        let (_, t2) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let mut bad = response(
            stamp("alice", "t2", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        bad.key_sets[0].keys = vec![String::from("widgets.get"), String::from("widgets.get")];
        assert!(!client.receive(t2, &bad, now()).accepted());
    }

    #[test]
    fn per_context_bad_scope_and_grant_shaped_deny_discard_context() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let bad = team_context("companies/A/teams/B", Kind::Deny, "widgets.get");
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![bad],
        );
        let receipt = client.receive(ticket, &resp, now());
        assert!(receipt.accepted());
        assert_eq!(receipt.discarded_contexts(), 1);
    }

    #[test]
    fn expiry_equality_is_expired() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client
                .at(Timestamp::new(2_000, 0).unwrap())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
        assert!(matches!(
            client
                .at(Timestamp::new(1_999, 0).unwrap())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Allow)
        ));
    }

    #[test]
    fn wildcard_deny_from_interior_context() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let company = name("companies/A");
        let team_c = name("companies/A/teams/C");
        let (_, ticket) = client
            .dispatch(vec![company.clone(), team_c.clone()], Profile::ScopedClaims)
            .unwrap();
        let deny = team_context("companies/A/teams/C", Kind::Deny, "widgets.list");
        let mut allow = team_context("companies/A", Kind::Allow, "widgets.list");
        allow.claims[0].scope = Scope::Resource(company.clone());
        allow.claims[0].holes = vec![Scope::Resource(team_c.clone())];
        let resp = response_with_keys(
            stamp("alice", "t1", "e1", 2_000),
            Profile::ScopedClaims,
            vec![allow, deny],
            vec!["widgets.list"],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        let wildcard = list_call("companies/A/teams/-");
        assert!(matches!(
            client
                .at(now())
                .offer(wildcard.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::DenyPolicy)
        ));
    }

    #[test]
    fn utf16_surrogate_order_is_enforced() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let root = Name::root();
        let (_, ticket) = client.dispatch(vec![root], Profile::GrantShaped).unwrap();
        let mut resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![],
        );
        // U+10000 (surrogate D800 DC00) sorts before U+E000.
        resp.key_sets[0].keys = vec![String::from("\u{e000}"), String::from("\u{10000}")];
        assert!(!client.receive(ticket, &resp, now()).accepted());
        let (_, ticket2) = client
            .dispatch(vec![Name::root()], Profile::GrantShaped)
            .unwrap();
        let mut good = response(
            stamp("alice", "t2", "e1", 2_000),
            Profile::GrantShaped,
            vec![],
        );
        good.key_sets[0].keys = vec![String::from("\u{10000}"), String::from("\u{e000}")];
        assert!(client.receive(ticket2, &good, now()).accepted());
    }

    #[test]
    fn escaped_punctuation_and_multibyte_keyset_sort() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let root = Name::root();
        let (_, ticket) = client.dispatch(vec![root], Profile::GrantShaped).unwrap();
        let mut resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![],
        );
        // U+10000 begins with D800, which sorts before U+E000.
        resp.key_sets[0].keys = vec![String::from("widgets.get"), String::from("widgets.list")];
        let mut bad = resp;
        bad.key_sets[0].keys = vec![String::from("widgets.list"), String::from("widgets.get")];
        let receipt = client.receive(ticket, &bad, now());
        assert!(!receipt.accepted());
    }

    #[test]
    fn nodes_outside_known_scope_are_unloaded() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(ticket, &resp, now()).accepted());
        let call = get_call("companies/A/teams/C/widgets/w1");
        assert!(matches!(
            client
                .at(now())
                .offer(call.as_call(), &Ceiling::Unrestricted)
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    #[test]
    fn malformed_key_set_id_invalidates_whole_response() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let mut resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        resp.key_sets[0].id = 0;
        assert!(!client.receive(ticket, &resp, now()).accepted());
    }

    #[test]
    fn wrong_service_or_empty_token_rejects_envelope() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let (_, t1) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let mut wrong = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        wrong.stamp.service = String::from("other.example");
        assert!(!client.receive(t1, &wrong, now()).accepted());
        let (_, t2) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let mut empty = response(
            stamp("alice", "", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(!client.receive(t2, &empty, now()).accepted());
        let (_, t3) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        empty.stamp.token = String::from("t3");
        assert!(client.receive(t3, &empty, now()).accepted());
    }

    #[test]
    fn an_exhausted_counter_never_reuses_a_dispatch() {
        for retention in [Retention::Single, Retention::Multi] {
            let mut client = Client::new(catalog(), "s1", retention).unwrap();
            client.issued = u64::MAX - 1;
            let (_, last) = client.dispatch_root().unwrap();
            assert_eq!(
                client.dispatch_root().err(),
                Some(ClientError::GenerationExhausted)
            );
            // The refused fetch leaves the last one in flight.
            let reply = response(
                stamp("alice", "t1", "e1", 2_000),
                Profile::GrantShaped,
                vec![Context {
                    anchor: Name::root(),
                    requested_anchors: vec![Name::root()],
                    claims: vec![],
                    descendants_omitted: false,
                }],
            );
            assert!(client.receive(last, &reply, now()).accepted());
        }
    }

    #[test]
    fn root_listing_withholds_superseded_claim() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let root = Name::root();
        let (_, t1) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        let old = response_with_keys(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![Context {
                anchor: Name::root(),
                requested_anchors: vec![Name::root()],
                claims: vec![Group {
                    scope: Scope::Resource(name("companies/A/teams/B")),
                    key_set: 1,
                    kind: Kind::Allow,
                    holes: Vec::new(),
                }],
                descendants_omitted: false,
            }],
            vec!["widgets.get"],
        );
        assert!(client.receive(t1, &old, now()).accepted());
        let first_keys = client.at(now()).allowed_keys(&Name::root()).unwrap();
        let mut found = false;
        let mut i = 0;
        while i < first_keys.len() {
            if first_keys[i].as_bytes() == b"widgets.get" {
                found = true;
            }
            i += 1;
        }
        assert!(found);
        // A newer snapshot containing a valid context that intersects the
        // older claim region supersedes it even if the new snapshot has no
        // ALLOW for this key.
        let (_, t2) = client
            .dispatch(vec![name("companies/A/teams/B")], Profile::ScopedClaims)
            .unwrap();
        let newer_ctx = team_context("companies/A/teams/B", Kind::Deny, "widgets.list");
        let newer = response_with_keys(
            stamp("alice", "t2", "e1", 2_000),
            Profile::ScopedClaims,
            vec![newer_ctx],
            vec!["widgets.list"],
        );
        assert!(client.receive(t2, &newer, now()).accepted());
        let ks = client.at(now()).allowed_keys(&Name::root()).unwrap();
        let mut found = false;
        let mut z = 0;
        while z < ks.len() {
            if ks[z].as_bytes() == b"widgets.get" {
                found = true;
            }
            z += 1;
        }
        assert!(!found);
    }

    #[test]
    fn compaction_bounds_history_and_next_slot_stays_monotonic() {
        let mut client = Client::new(catalog(), "s1", Retention::Multi).unwrap();
        let team = name("companies/A/teams/B");
        let other = name("companies/A/teams/B2");
        let company = name("companies/A");
        let mut i = 0;
        while i < 100 {
            let token = format!("tok-{i}");
            let (_, ticket) = client
                .dispatch(vec![team.clone()], Profile::GrantShaped)
                .unwrap();
            let resp = response(
                stamp("alice", &token, "e1", 2_000),
                Profile::GrantShaped,
                vec![team_context(
                    "companies/A/teams/B",
                    Kind::Allow,
                    "widgets.get",
                )],
            );
            assert!(client.receive(ticket, &resp, now()).accepted());
            i += 1;
        }
        assert_eq!(client.history.len(), 1);
        assert_eq!(client.next_slot, 100);
        assert_eq!(client.history[0].slot, 99);

        // An empty reply advances floor without adding a frame, and a repeated token opens a new slot.
        let (_, empty_ticket) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let empty = response(
            stamp("alice", "gap", "e1", 2_000),
            Profile::GrantShaped,
            vec![],
        );
        assert!(client.receive(empty_ticket, &empty, now()).accepted());
        assert_eq!(client.history.len(), 1);
        assert_eq!(client.floor.as_deref(), Some("gap"));

        let (_, repeated_ticket) = client
            .dispatch(vec![other.clone()], Profile::GrantShaped)
            .unwrap();
        let repeated = response(
            stamp("alice", "tok-99", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B2",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(repeated_ticket, &repeated, now()).accepted());
        assert_eq!(client.history.len(), 2);
        assert_eq!(client.history[0].slot, 99);
        assert_eq!(client.history[1].slot, 101);
        assert_eq!(client.next_slot, 102);

        // A covering anchor in a newer slot drops both older frames.
        let (_, cov_ticket) = client
            .dispatch(vec![company.clone()], Profile::GrantShaped)
            .unwrap();
        let covering = response(
            stamp("alice", "cov", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context("companies/A", Kind::Allow, "widgets.get")],
        );
        assert!(client.receive(cov_ticket, &covering, now()).accepted());
        assert_eq!(client.history.len(), 1);
        assert_eq!(client.history[0].slot, 102);
        assert_eq!(client.next_slot, 103);

        // Same-slot multi-anchor compaction drops shadowed contexts and emptied frames.
        let (_, pair_ticket) = client
            .dispatch(vec![team.clone(), other.clone()], Profile::GrantShaped)
            .unwrap();
        let pair = response(
            stamp("alice", "pair", "e1", 2_000),
            Profile::GrantShaped,
            vec![
                team_context("companies/A/teams/B", Kind::Allow, "widgets.get"),
                team_context("companies/A/teams/B2", Kind::Allow, "widgets.get"),
            ],
        );
        assert!(client.receive(pair_ticket, &pair, now()).accepted());
        assert_eq!(client.history.len(), 2);
        let (_, refresh_b) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let r_b = response(
            stamp("alice", "pair", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(refresh_b, &r_b, now()).accepted());
        assert_eq!(client.history.len(), 3);
        assert_eq!(client.history[1].contexts.len(), 1);
        let (_, refresh_b2) = client
            .dispatch(vec![other.clone()], Profile::GrantShaped)
            .unwrap();
        let r_b2 = response(
            stamp("alice", "pair", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B2",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(client.receive(refresh_b2, &r_b2, now()).accepted());
        assert_eq!(client.history.len(), 3);
        assert_eq!(client.history[1].slot, 103);
        assert_eq!(client.history[2].slot, 103);
        assert_eq!(client.next_slot, 104);

        // Eviction preserves floor, subject, loaded_etag, issued, invalid_through, and next_slot.
        let before_issued = client.issued;
        let before_invalid = client.invalid_through;
        assert_eq!(client.retain_slots(1), 1);
        assert_eq!(client.history.len(), 2);
        assert_eq!(client.next_slot, 104);
        assert_eq!(client.floor.as_deref(), Some("pair"));
        assert_eq!(client.subject_context(), Some("alice"));
        assert_eq!(client.loaded_etag(), Some("e1"));
        assert_eq!(client.issued, before_issued);
        assert_eq!(client.invalid_through, before_invalid);
    }
}
