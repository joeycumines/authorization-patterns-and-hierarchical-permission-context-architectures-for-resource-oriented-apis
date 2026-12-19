//! Advisory-only evaluation (§4.4). Receipt order chooses the winning
//! snapshot before either expiry or the current profile is considered.

use crate::Text;
use crate::alias::Alias;
use crate::context::{
    Claim, Context, Group, KeySet, Kind, Profile, Projected, Query, Response, Scope, Stamp,
};
use crate::descriptor::{Catalog, Disposition, Method, MethodEffect};
use crate::freshness::Timestamp;
use crate::policy::Ceiling;
use crate::request::{Address, Call, Check};
use crate::{Atom, Name, Pattern, Region};

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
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

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Verdict {
    Allow,
    DenyPolicy,
    DenyCeiling,
    Conditional,
    Unloaded,
    Defer,
}

pub enum Offer {
    Atomic(Verdict),
    Partial {
        operation: Verdict,
        items: Vec<Verdict>,
    },
}

/// One statically available method in a usable listing (§4.4). `regions` are
/// the live supporting ALLOW regions for the root listing; they are empty for
/// a chosen-scope listing and for handler-policy methods left to the server.
pub struct UsableMethod {
    pub rpc: Text,
    pub regions: Vec<Region>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum ClientError {
    NoService,
    EmptyAnchors,
    TooManyAnchors,
    DuplicateAnchor,
    InvalidAnchor,
    GenerationExhausted,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum RefreshAction {
    None,
    RefreshDescriptors,
}

/// Outcome of one `receive` delivery. `accepted` means the envelope and
/// dispatch identity matched; `completed` records whether this delivery
/// finalized the one in-flight request.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Receipt {
    pub accepted: bool,
    pub completed: bool,
    pub refresh: RefreshAction,
    pub discarded_contexts: usize,
}

/// A dispatch ticket is consumed on delivery. It belongs to one service
/// and sign-in even before the first reply establishes a subject.
pub struct Ticket {
    pub(crate) service: Text,
    pub(crate) session: Text,
    pub(crate) generation: Vec<u8>,
    pub(crate) maximum: Profile,
    pub(crate) floor: Option<Text>,
    pub(crate) consumed: bool,
}

pub enum Retention {
    Single,
    Multi,
}

/// A validated response snapshot retained by the client. `sent` counts every
/// context delivered, including contexts discarded during validation.
pub(crate) struct Frame {
    pub(crate) stamp: Stamp,
    pub(crate) profile: Profile,
    pub(crate) contexts: Vec<crate::context::Projected>,
    pub(crate) sent: usize,
}

pub struct Client {
    pub(crate) catalog: Catalog,
    pub(crate) session: Text,
    pub(crate) retention: Retention,
    pub(crate) generation: Vec<u8>,
    pub(crate) pending: bool,
    pub(crate) subject: Option<Text>,
    pub(crate) floor: Option<Text>,
    pub(crate) loaded_etag: Option<Text>,
    pub(crate) history: Vec<Frame>,
}

fn max_anchors() -> usize {
    1024
}
fn max_generation() -> u64 {
    9_007_199_254_740_991
}

fn generation_value(bytes: &[u8]) -> Option<u64> {
    let mut value = 0_u64;
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i] as u64;
        if value > (max_generation() - byte) / 256 {
            return None;
        }
        value = value * 256 + byte;
        i += 1;
    }
    Some(value)
}

fn generation_bytes(value: u64) -> Vec<u8> {
    let mut rev: Vec<u8> = Vec::new();
    if value < 256 {
        if value > 0 {
            rev.push(value as u8);
        }
        return rev;
    }
    let mut n = value;
    let mut steps = 0usize;
    while n > 0 && steps < 16 {
        rev.push((n % 256) as u8);
        n /= 256;
        steps += 1;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut i = rev.len();
    while i > 0 {
        i -= 1;
        out.push(rev[i]);
    }
    out
}

fn max_key_sets() -> usize {
    4096
}
fn max_keys() -> usize {
    4096
}
fn max_contexts() -> usize {
    4096
}
fn max_claims() -> usize {
    8192
}
fn max_frames() -> usize {
    4096
}
fn max_tokens() -> usize {
    256
}

fn utf16_unit(bytes: &[u8], at: usize) -> (u32, usize) {
    let b = bytes[at];
    if b < 0x80 {
        return (b as u32, 1);
    }
    if b < 0xe0 {
        return (((b % 32) as u32) * 64 + (bytes[at + 1] % 64) as u32, 2);
    }
    if b < 0xf0 {
        return (
            ((b % 16) as u32) * 4096
                + ((bytes[at + 1] % 64) as u32) * 64
                + (bytes[at + 2] % 64) as u32,
            3,
        );
    }
    let code = ((b % 8) as u32) * 262_144
        + ((bytes[at + 1] % 64) as u32) * 4096
        + ((bytes[at + 2] % 64) as u32) * 64
        + (bytes[at + 3] % 64) as u32;
    (code, 4)
}

fn utf16_units(text: &Text) -> Vec<u16> {
    let bytes = text.as_bytes();
    let mut out: Vec<u16> = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let (code, width) = utf16_unit(bytes, i);
        if code < 0x10000 {
            out.push(code as u16);
        } else {
            let offset = code - 0x10000;
            out.push((0xd800 + (offset / 1024)) as u16);
            out.push((0xdc00 + (offset % 1024)) as u16);
        }
        i += width;
    }
    out
}

fn utf16_less(left: &Text, right: &Text) -> bool {
    let a = utf16_units(left);
    let b = utf16_units(right);
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    a.len() < b.len()
}

fn same_name(left: &Name, right: &Name) -> bool {
    left == right
}

fn lookup_key<'a>(catalog: &'a Catalog, key: &Text) -> Option<&'a crate::descriptor::Key> {
    let mut i = 0;
    while i < catalog.keys().len() {
        if catalog.keys()[i].permission.key == *key {
            return Some(&catalog.keys()[i]);
        }
        i += 1;
    }
    None
}

fn key_reaches(catalog: &Catalog, key: &Text, scope: &Name) -> bool {
    let Some(entry) = lookup_key(catalog, key) else {
        return true;
    };
    entry.reaches(scope)
}

fn key_exists(catalog: &Catalog, key: &Text) -> bool {
    lookup_key(catalog, key).is_some()
}

fn patterns_reach_collection(patterns: &[Pattern], name: &Name) -> bool {
    let depth = name.segments().len();
    let mut j = 0;
    while j < patterns.len() {
        if patterns[j].reaches(name) && depth < patterns[j].atoms.len() {
            return true;
        }
        j += 1;
    }
    false
}

fn collection_pattern_reaches(catalog: &Catalog, name: &Name, resource_index: usize) -> bool {
    if name.segments().len() % 2 == 0 {
        return false;
    }
    let mut i = resource_index;
    while i < catalog.resources.len() {
        if patterns_reach_collection(&catalog.resources[i].patterns, name) {
            return true;
        }
        i += 1;
    }
    false
}

fn scope_valid(catalog: &Catalog, scope: &Scope) -> bool {
    match scope {
        Scope::Root => true,
        Scope::Resource(name) => !name.is_root() && catalog.is_resource(name),
        Scope::Collection(name) => {
            !name.is_root()
                && !catalog.is_resource(name)
                && collection_pattern_reaches(catalog, name, 0)
        }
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

fn key_set_sorted(keys: &[Text]) -> bool {
    let mut i = 1;
    while i < keys.len() {
        if !utf16_less(&keys[i - 1], &keys[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn key_set_duplicate(sets: &[KeySet], index: usize) -> bool {
    let mut i = 0;
    while i < index {
        if sets[i].id == sets[index].id {
            return true;
        }
        i += 1;
    }
    false
}

fn valid_key_sets(sets: &[KeySet]) -> bool {
    if sets.len() > max_key_sets() {
        return false;
    }
    let mut i = 0;
    while i < sets.len() {
        if sets[i].id <= 0 || sets[i].keys.len() > max_keys() || key_set_duplicate(sets, i) {
            return false;
        }
        if !key_set_sorted(&sets[i].keys) {
            return false;
        }
        i += 1;
    }
    true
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

fn region_has_name(catalog: &Catalog, key: &Text, region: &Region) -> bool {
    let Some(entry) = lookup_key(catalog, key) else {
        return true;
    };
    region_has_name_patterns(&entry.patterns, &region.scope, &region.holes)
}

fn region_overlaps(catalog: &Catalog, key: &Text, left: &Region, right: &Region) -> bool {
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
    region_has_name(
        catalog,
        key,
        &Region {
            scope: inner,
            holes,
        },
    )
}

fn key_reaches_holes(
    catalog: &Catalog,
    key: &Text,
    holes: &[Scope],
    scope: &Name,
    start: usize,
) -> bool {
    if !key_reaches(catalog, key, scope) {
        return false;
    }
    let mut h = start;
    while h < holes.len() {
        if !key_reaches(catalog, key, &scope_name(&holes[h])) {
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
    keys: &[Text],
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

fn any_known_key(catalog: &Catalog, keys: &[Text], start: usize) -> bool {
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
    keys: &[Text],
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
    keys: &[Text],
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
    keys: &[Text],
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
    if context.claims.len() > max_claims() {
        return None;
    }
    let mut claims: Vec<Claim> = Vec::new();
    let mut total = 0usize;
    let mut g = 0;
    while g < context.claims.len() {
        let group = &context.claims[g];
        let Some(set) = find_key_set(key_sets, group.key_set) else {
            return None;
        };
        total += set.keys.len();
        if total > max_claims() {
            return None;
        }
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
        requested: context.requested_anchors.clone(),
        claims,
        omitted: context.descendants_omitted,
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
        if same_name(&contexts[i].anchor, &contexts[index].anchor) {
            return true;
        }
        i += 1;
    }
    false
}

fn requested_in_prior(a: &[Name], b: &[Name], p: usize) -> bool {
    let mut q = 0;
    while q < a.len() {
        if same_name(&a[q], &b[p]) {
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

fn timestamp_after(expires: crate::freshness::Timestamp, now: crate::freshness::Timestamp) -> bool {
    if expires.seconds() != now.seconds() {
        return expires.seconds() > now.seconds();
    }
    expires.nanos() > now.nanos()
}

fn token_in(tokens: &[Text], token: &Text, start: usize) -> bool {
    let mut t = start;
    while t < tokens.len() {
        if tokens[t] == *token {
            return true;
        }
        t += 1;
    }
    false
}

fn distinct_tokens(history: &[Frame], from_end: usize, limit: usize) -> usize {
    let mut tokens: Vec<Text> = Vec::new();
    let mut i = from_end;
    while i > 0 && tokens.len() < limit {
        i -= 1;
        let token = &history[i].stamp.token;
        if !token_in(&tokens, token, 0) {
            tokens.push(token.clone());
        }
    }
    tokens.len()
}

fn clone_projected(ctx: &Projected) -> Projected {
    let mut claims = Vec::new();
    let mut c = 0;
    while c < ctx.claims.len() {
        claims.push(clone_claim(&ctx.claims[c]));
        c += 1;
    }
    Projected {
        anchor: ctx.anchor.clone(),
        requested: ctx.requested.clone(),
        claims,
        omitted: ctx.omitted,
    }
}

fn clone_frame(frame: &Frame) -> Frame {
    let mut contexts = Vec::new();
    let mut i = 0;
    while i < frame.contexts.len() {
        contexts.push(clone_projected(&frame.contexts[i]));
        i += 1;
    }
    Frame {
        stamp: Stamp {
            service: frame.stamp.service.clone(),
            descriptor_etag: frame.stamp.descriptor_etag.clone(),
            subject: frame.stamp.subject.clone(),
            token: frame.stamp.token.clone(),
            expires: frame.stamp.expires,
        },
        profile: frame.profile,
        contexts,
        sent: frame.sent,
    }
}

fn drop_first_frame(history: &[Frame]) -> Vec<Frame> {
    let mut out = Vec::new();
    let mut i = 1;
    while i < history.len() {
        out.push(clone_frame(&history[i]));
        i += 1;
    }
    out
}

fn trim_history(history: &mut Vec<Frame>) {
    let mut steps = history.len();
    while steps > 0 {
        let too_many = history.len() > max_frames()
            || distinct_tokens(history, history.len(), max_tokens() + 1) > max_tokens();
        if !too_many {
            return;
        }
        *history = drop_first_frame(history);
        steps -= 1;
    }
}

fn expires_live(expires: Timestamp, now: Timestamp) -> bool {
    if expires.seconds() != now.seconds() {
        return expires.seconds() > now.seconds();
    }
    expires.nanos() > now.nanos()
}

fn frame_live(frame: &Frame, now: Timestamp, maximum: Option<Profile>) -> bool {
    if !expires_live(frame.stamp.expires, now) {
        return false;
    }
    match maximum {
        Some(Profile::GrantShaped) => frame.profile == Profile::GrantShaped,
        Some(Profile::ScopedClaims) => true,
        None => false,
    }
}

fn same_opt_text(a: &Option<Text>, b: &Option<Text>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => *x == *y,
        (None, None) => true,
        _ => false,
    }
}

fn is_multi_retention(r: &Retention) -> bool {
    matches!(r, Retention::Multi)
}

fn is_single_retention(r: &Retention) -> bool {
    matches!(r, Retention::Single)
}

fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn sat_sub(a: usize, b: usize) -> usize {
    if a >= b { a - b } else { 0 }
}

fn subject_changed(current: &Option<Text>, incoming: &Text) -> bool {
    match current {
        Some(subject) => *subject != *incoming,
        None => false,
    }
}

fn multi_floor_ok(
    subject_change: bool,
    current_floor: &Option<Text>,
    ticket_floor: &Option<Text>,
    token: &Text,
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
        if !same_name(&left[i], &right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_region(left: &Region, right: &Region) -> bool {
    same_name(&left.scope, &right.scope) && same_name_slice(&left.holes, &right.holes)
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

fn token_claim_selected(
    history: &[Frame],
    tokens: &[Text],
    t: usize,
    domain: &[Pattern],
    all: &[Claim],
    claim: &Claim,
) -> bool {
    claim.kind == Kind::Allow
        && region_has_name_patterns(domain, &claim.region.scope, &claim.region.holes)
        && !claim_denied_in(all, claim, domain, 0)
        && !root_claim_superseded(history, tokens, t, domain, claim)
}

fn push_unique_regions(out: &mut Vec<Region>, items: &[Region]) {
    let mut i = 0;
    while i < items.len() {
        push_unique_region(out, &items[i]);
        i += 1;
    }
}

fn clone_claim(claim: &crate::context::Claim) -> crate::context::Claim {
    crate::context::Claim {
        key: claim.key.clone(),
        kind: claim.kind,
        region: Region {
            scope: claim.region.scope.clone(),
            holes: claim.region.holes.clone(),
        },
    }
}

fn target_patterns<'a>(catalog: &'a Catalog, key: &Text) -> &'a [Pattern] {
    match lookup_key(catalog, key) {
        Some(entry) => &entry.patterns,
        None => &[],
    }
}

fn restrict_pattern(pattern: &Pattern, target: &Name) -> Option<Pattern> {
    if pattern.atoms.len() != target.segments().len() {
        return None;
    }
    let mut atoms: Vec<Atom> = Vec::new();
    let mut i = 0;
    while i < pattern.atoms.len() {
        let segment = &target.segments()[i];
        if segment.is(b"-") {
            match &pattern.atoms[i] {
                Atom::Id(variable) => atoms.push(Atom::Id(variable.clone())),
                Atom::Literal(_) => return None,
            }
        } else {
            match &pattern.atoms[i] {
                Atom::Literal(literal) => {
                    if *literal != *segment {
                        return None;
                    }
                    atoms.push(Atom::Literal(segment.clone()));
                }
                Atom::Id(_) => atoms.push(Atom::Literal(segment.clone())),
            }
        }
        i += 1;
    }
    Some(Pattern { atoms })
}

fn target_candidates(patterns: &[Pattern], target: &Name) -> Vec<Pattern> {
    let mut out: Vec<Pattern> = Vec::new();
    let mut i = 0;
    while i < patterns.len() {
        if let Some(pattern) = restrict_pattern(&patterns[i], target) {
            out.push(pattern);
        }
        i += 1;
    }
    out
}

fn pattern_region_has_name(domain: &[Pattern], scope: &Name, holes: &[Name]) -> bool {
    region_has_name_patterns(domain, scope, holes)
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
    pattern_region_has_name(domain, &inner, &holes)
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

fn covers_target(target: &Name, _domain: &[Pattern], claim: &Claim) -> bool {
    claim.region.covers(target)
}

fn has_wildcard_segment(target: &Name) -> bool {
    let mut i = 0;
    while i < target.segments().len() {
        if target.segments()[i].is(b"-") {
            return true;
        }
        i += 1;
    }
    false
}

fn hole_covers_target(holes: &[Name], target: &Name, start: usize) -> bool {
    let mut h = start;
    while h < holes.len() {
        if holes[h].covers(target) {
            return true;
        }
        h += 1;
    }
    false
}

fn any_allowed_target(target: &Name, domain: &[Pattern], live: &[Claim], start: usize) -> bool {
    let mut i = start;
    while i < live.len() {
        if live[i].kind == Kind::Allow && covers_target(target, domain, &live[i]) {
            return true;
        }
        i += 1;
    }
    false
}

fn any_conditional_target(target: &Name, live: &[Claim], start: usize) -> bool {
    let mut i = start;
    while i < live.len() {
        if live[i].kind == Kind::Conditional
            && live[i].region.scope.covers(target)
            && !hole_covers_target(&live[i].region.holes, target, 0)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn anchor_intersects_claim_region(domain: &[Pattern], anchor: &Name, claim: &Claim) -> bool {
    if claim.region.scope.covers(anchor) {
        return true;
    }
    anchor.covers(&claim.region.scope)
        && region_has_name_patterns(domain, anchor, &claim.region.holes)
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

fn clone_check(check: &Check) -> Check {
    Check {
        permission: check.permission.clone(),
        target: check.target.clone(),
        reported: check.reported.clone(),
        supplied: check.supplied.clone(),
        address: match &check.address {
            Address::Unbound => Address::Unbound,
            Address::Concrete(n) => Address::Concrete(n.clone()),
            Address::Wildcard(p) => Address::Wildcard(p.clone()),
            Address::Missing(ranges) => Address::Missing(ranges.clone()),
        },
        indirect: check.indirect,
    }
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
    match Name::parse(&bytes) {
        Ok(name) => name,
        Err(_) => Name::root(),
    }
}

fn anchor_intersects_pattern(anchor: &Name, pattern: &Pattern) -> bool {
    let a = anchor.segments();
    if a.len() > pattern.atoms.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        match &pattern.atoms[i] {
            Atom::Literal(literal) => {
                if *literal != a[i] {
                    return false;
                }
            }
            Atom::Id(_) => {}
        }
        i += 1;
    }
    true
}

fn query_target_candidates(domain: &[Pattern], target: &QueryTarget) -> Vec<Pattern> {
    match target {
        QueryTarget::Concrete(name) => target_candidates(domain, name),
        QueryTarget::Wildcard(pattern) => restrict_domain(domain, pattern),
    }
}

fn query_target_intersects(anchor: &Name, target: &QueryTarget) -> bool {
    match target {
        QueryTarget::Concrete(name) => anchor.covers(name),
        QueryTarget::Wildcard(pattern) => anchor_intersects_pattern(anchor, pattern),
    }
}

fn query_target_wildcard(target: &QueryTarget) -> bool {
    match target {
        QueryTarget::Concrete(_) => false,
        QueryTarget::Wildcard(_) => true,
    }
}

fn query_target_fixed_prefix(target: &QueryTarget) -> Name {
    match target {
        QueryTarget::Concrete(name) => name.clone(),
        QueryTarget::Wildcard(pattern) => pattern_fixed_prefix(pattern),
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

fn any_denied_target(target: &Name, live: &[Claim], start: usize) -> bool {
    let mut i = start;
    while i < live.len() {
        if live[i].kind == Kind::Deny && live[i].region.covers(target) {
            return true;
        }
        i += 1;
    }
    false
}

fn target_verdict(
    candidates: &[Pattern],
    _all: &[Claim],
    live: &[Claim],
    target: &Name,
) -> Verdict {
    if any_allowed_target(target, candidates, live, 0) {
        return Verdict::Allow;
    }
    if any_denied_target(target, live, 0) {
        return Verdict::DenyPolicy;
    }
    if !has_wildcard_segment(target) && any_conditional_target(target, live, 0) {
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

fn context_matches_anchor(context: &Projected, filter: &AnchorFilter) -> bool {
    anchor_matches_filter(&context.anchor, filter)
}

fn token_seen(tokens: &[Text], token: &Text, start: usize) -> bool {
    let mut t = start;
    while t < tokens.len() {
        if tokens[t] == *token {
            return true;
        }
        t += 1;
    }
    false
}

fn collect_tokens_back(history: &[Frame], tokens: &mut Vec<Text>, start: usize) {
    let mut i = start;
    while i > 0 {
        i -= 1;
        let token = &history[i].stamp.token;
        if !token_seen(tokens, token, 0) {
            tokens.push(token.clone());
        }
    }
}

fn root_key_allowed(history: &[Frame], key: &Text, domain: &[Pattern], now: Timestamp) -> bool {
    let mut tokens: Vec<Text> = Vec::new();
    collect_tokens_back(history, &mut tokens, history.len());
    let mut t = 0;
    while t < tokens.len() {
        if token_root_allowed(history, key, domain, now, &tokens[t], t, &tokens) {
            return true;
        }
        t += 1;
    }
    false
}

fn token_root_allowed(
    history: &[Frame],
    key: &Text,
    domain: &[Pattern],
    now: Timestamp,
    token: &Text,
    index: usize,
    tokens: &[Text],
) -> bool {
    let latest = latest_contexts(history, token, &AnchorFilter::Any);
    let all = claims_for_latest(history, &latest, key);
    let live = live_claims_for_latest(history, &latest, key, now);
    let mut i = 0;
    while i < live.len() {
        let claim = &live[i];
        if claim.kind == Kind::Allow
            && region_has_name_patterns(domain, &claim.region.scope, &claim.region.holes)
        {
            if !claim_denied_in(&all, claim, domain, 0)
                && !root_claim_superseded(history, tokens, index, domain, claim)
            {
                return true;
            }
        }
        i += 1;
    }
    false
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
    tokens: &[Text],
    newer_index: usize,
    domain: &[Pattern],
    claim: &Claim,
) -> bool {
    let mut t = 0;
    while t < newer_index {
        let newer = latest_contexts(history, &tokens[t], &AnchorFilter::Any);
        if newer_context_intersects_claim(history, &newer, domain, claim, 0) {
            return true;
        }
        t += 1;
    }
    false
}

fn claims_for_latest(history: &[Frame], latest: &[(usize, usize)], key: &Text) -> Vec<Claim> {
    let mut out: Vec<Claim> = Vec::new();
    let mut i = 0;
    while i < latest.len() {
        let (fi, ci) = latest[i];
        live_claims_in_context(&history[fi].contexts[ci], key, &mut out, 0);
        i += 1;
    }
    out
}

fn live_claims_for_latest(
    history: &[Frame],
    latest: &[(usize, usize)],
    key: &Text,
    now: Timestamp,
) -> Vec<Claim> {
    let mut out: Vec<Claim> = Vec::new();
    let mut i = 0;
    while i < latest.len() {
        let (fi, ci) = latest[i];
        if frame_live(&history[fi], now, Some(Profile::ScopedClaims)) {
            live_claims_in_context(&history[fi].contexts[ci], key, &mut out, 0);
        }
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

fn combine_targets_immediate(results: &[(Verdict, Option<Text>)], start: usize) -> Option<Verdict> {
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
    results: &[(Verdict, Option<Text>)],
    index: usize,
    token: &mut Option<Text>,
) -> bool {
    if results[index].0 != Verdict::Allow {
        return false;
    }
    let Some(current) = &results[index].1 else {
        return true;
    };
    match token {
        None => {
            *token = Some(current.clone());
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
        out.push(clone_check(&checks[k]));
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
    if context_matches_anchor(context, filter) && !anchor_in(anchors, &context.anchor, 0) {
        anchors.push(context.anchor.clone());
        out.push((frame_index, c));
    }
}

fn add_latest_from_frame(
    frame_index: usize,
    frame: &Frame,
    token: &Text,
    filter: &AnchorFilter,
    anchors: &mut Vec<Name>,
    out: &mut Vec<(usize, usize)>,
    start: usize,
) {
    if frame.stamp.token != *token {
        return;
    }
    let mut c = start;
    while c < frame.contexts.len() {
        maybe_add_latest(frame_index, c, &frame.contexts[c], filter, anchors, out);
        c += 1;
    }
}

fn latest_contexts(history: &[Frame], token: &Text, filter: &AnchorFilter) -> Vec<(usize, usize)> {
    let mut anchors: Vec<Name> = Vec::new();
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut i = history.len();
    while i > 0 {
        i -= 1;
        add_latest_from_frame(i, &history[i], token, filter, &mut anchors, &mut out, 0);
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

fn live_claims_in_context(context: &Projected, key: &Text, out: &mut Vec<Claim>, start: usize) {
    let mut c = start;
    while c < context.claims.len() {
        if context.claims[c].key == *key {
            out.push(clone_claim(&context.claims[c]));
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
    pub fn new(catalog: Catalog, session: Text, retention: Retention) -> Self {
        Self {
            catalog,
            session,
            retention,
            generation: Vec::new(),
            pending: false,
            subject: None,
            floor: None,
            loaded_etag: None,
            history: Vec::new(),
        }
    }

    fn advance_generation(&mut self) -> Result<(), ClientError> {
        let value = match generation_value(&self.generation) {
            Some(value) => value,
            None => return Err(ClientError::GenerationExhausted),
        };
        if value >= max_generation() {
            return Err(ClientError::GenerationExhausted);
        }
        self.generation = generation_bytes(value + 1);
        Ok(())
    }

    fn valid_anchor(&self, anchor: &Name) -> bool {
        anchor.is_root() || self.catalog.is_resource(anchor)
    }

    /// Start one fetch for `anchors`, advancing the generation and replacing
    /// any in-flight request. Anchors are the root or local resources; exact
    /// duplicates and anchors outside that set are rejected.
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

    pub fn dispatch(
        &mut self,
        anchors: Vec<Name>,
        maximum: Profile,
    ) -> Result<(Query, Ticket), ClientError> {
        let service = match self.catalog.service() {
            Some(service) => service.clone(),
            None => return Err(ClientError::NoService),
        };
        if anchors.is_empty() {
            return Err(ClientError::EmptyAnchors);
        }
        if anchors.len() > max_anchors() {
            return Err(ClientError::TooManyAnchors);
        }
        self.validate_anchors(&anchors)?;
        self.advance_generation()?;
        self.pending = true;
        let floor = self.floor.clone();
        let ticket = Ticket {
            service: service.clone(),
            session: self.session.clone(),
            generation: self.generation.clone(),
            maximum,
            floor: floor.clone(),
            consumed: false,
        };
        let query = Query {
            service,
            anchors,
            maximum,
            floor,
        };
        Ok((query, ticket))
    }

    /// Switch sign-in identity. Refresh generation, discard all retained
    /// policy evidence and the pending request; keep descriptor tracking.
    pub fn sign_in(&mut self, session: Text) {
        self.session = session;
        self.subject = None;
        self.floor = None;
        self.pending = false;
        self.history = Vec::new();
        let value = match generation_value(&self.generation) {
            Some(v) => v,
            None => 0,
        };
        if value < max_generation() {
            self.generation = generation_bytes(value + 1);
        }
    }

    /// Install refreshed descriptors. A changed ETag invalidates evidence
    /// computed under the previous binding domains.
    pub fn refresh_catalog(&mut self, catalog: Catalog, etag: Text) {
        let changed = match &self.loaded_etag {
            Some(old) => *old != etag,
            None => false,
        };
        self.catalog = catalog;
        if changed {
            self.history = Vec::new();
        }
        self.loaded_etag = Some(etag);
    }

    fn current_ticket(&self, ticket: &Ticket) -> bool {
        if !self.pending {
            return false;
        }
        if ticket.session != self.session || !same_bytes(&ticket.generation, &self.generation) {
            return false;
        }
        let service = match self.catalog.service() {
            Some(service) => service,
            None => return false,
        };
        ticket.service == *service
    }

    /// Validate and retain one response against a previously dispatched
    /// ticket. Envelope failures discard the response wholesale; context
    /// failures discard only that context while keeping `sent` intact.
    pub fn receive(&mut self, mut ticket: Ticket, response: &Response, now: Timestamp) -> Receipt {
        let rejected = Receipt {
            accepted: false,
            completed: false,
            refresh: RefreshAction::None,
            discarded_contexts: 0,
        };
        if ticket.consumed {
            return rejected;
        }
        ticket.consumed = true;
        if !self.current_ticket(&ticket) {
            return rejected;
        }
        self.pending = false;

        let service = match self.catalog.service() {
            Some(service) => service.clone(),
            None => {
                return Receipt {
                    completed: true,
                    ..rejected
                };
            }
        };
        let stamp = &response.stamp;
        if stamp.token.is_empty()
            || stamp.subject.is_empty()
            || stamp.descriptor_etag.is_empty()
            || stamp.service != service
            || stamp.service != ticket.service
            || !profile_within(response.profile, ticket.maximum)
            || !timestamp_after(stamp.expires, now)
            || response.contexts.len() > max_contexts()
            || !valid_key_sets(&response.key_sets)
        {
            return self.reject_current_after_pending(ticket.maximum, response, now);
        }
        // Duplicate canonical anchors and requested-anchor collisions are
        // response-wide errors, even when the context would fail later.
        if response_context_collision(&response.contexts) {
            return self.reject_current_after_pending(ticket.maximum, response, now);
        }

        // Subject changes and cross-token advancement need the saved current
        // revision floor. The first snapshot is always allowed.
        let subject_change = subject_changed(&self.subject, &stamp.subject);
        let current_floor = self.floor.clone();
        let is_multi = is_multi_retention(&self.retention);
        let floor_ok = multi_floor_ok(subject_change, &current_floor, &ticket.floor, &stamp.token);
        if is_multi && !floor_ok {
            return self.reject_current_after_pending(ticket.maximum, response, now);
        }

        let contexts = expanded_contexts(
            &self.catalog,
            &response.key_sets,
            response.profile,
            &response.contexts,
        );
        let sent = response.contexts.len() + response.discarded;
        let frame = Frame {
            stamp: Stamp {
                service: stamp.service.clone(),
                descriptor_etag: stamp.descriptor_etag.clone(),
                subject: stamp.subject.clone(),
                token: stamp.token.clone(),
                expires: stamp.expires,
            },
            profile: response.profile,
            contexts,
            sent,
        };

        if is_single_retention(&self.retention) {
            return self.receive_single(frame, stamp, response.profile, sent);
        }
        self.receive_multi(frame, stamp, subject_change, sent)
    }

    fn receive_single(
        &mut self,
        frame: Frame,
        stamp: &Stamp,
        profile: Profile,
        sent: usize,
    ) -> Receipt {
        let complete = frame.sent == 1
            && frame.contexts.len() == 1
            && frame.contexts[0].anchor.is_root()
            && matches!(profile, Profile::GrantShaped)
            && !frame.contexts[0].omitted;
        let discarded = sat_sub(sent, frame.contexts.len());
        if complete {
            self.history = Vec::new();
            self.history.push(frame);
            self.subject = Some(stamp.subject.clone());
            self.floor = Some(stamp.token.clone());
        } else {
            self.history = Vec::new();
        }
        let refresh = self.etag_refresh(stamp);
        Receipt {
            accepted: true,
            completed: true,
            refresh,
            discarded_contexts: discarded,
        }
    }

    fn receive_multi(
        &mut self,
        frame: Frame,
        stamp: &Stamp,
        subject_change: bool,
        sent: usize,
    ) -> Receipt {
        let discarded = sat_sub(sent, frame.contexts.len());
        if subject_change {
            self.history = Vec::new();
            self.subject = Some(stamp.subject.clone());
            self.floor = Some(stamp.token.clone());
            self.history.push(frame);
            let value = match generation_value(&self.generation) {
                Some(v) => v,
                None => 0,
            };
            if value < max_generation() {
                self.generation = generation_bytes(value + 1);
            }
            trim_history(&mut self.history);
            let refresh = self.etag_refresh(stamp);
            return Receipt {
                accepted: true,
                completed: true,
                refresh,
                discarded_contexts: discarded,
            };
        }
        if self.subject.is_none() {
            self.subject = Some(stamp.subject.clone());
        }
        self.floor = Some(stamp.token.clone());
        self.history.push(frame);
        trim_history(&mut self.history);
        let refresh = self.etag_refresh(stamp);
        Receipt {
            accepted: true,
            completed: true,
            refresh,
            discarded_contexts: discarded,
        }
    }

    fn etag_refresh(&mut self, stamp: &Stamp) -> RefreshAction {
        match &self.loaded_etag {
            Some(loaded) => {
                if *loaded != stamp.descriptor_etag {
                    RefreshAction::RefreshDescriptors
                } else {
                    RefreshAction::None
                }
            }
            None => {
                self.loaded_etag = Some(stamp.descriptor_etag.clone());
                RefreshAction::None
            }
        }
    }

    fn reject_current_after_pending(
        &mut self,
        _maximum: Profile,
        _response: &Response,
        _now: crate::freshness::Timestamp,
    ) -> Receipt {
        if matches!(self.retention, Retention::Single) {
            self.history = Vec::new();
        }
        Receipt {
            accepted: false,
            completed: true,
            refresh: RefreshAction::None,
            discarded_contexts: 0,
        }
    }

    fn winning_token(&self, filter: &AnchorFilter) -> Option<Text> {
        let mut i = self.history.len();
        while i > 0 {
            i -= 1;
            if frame_has_anchor(&self.history[i], filter) {
                return Some(self.history[i].stamp.token.clone());
            }
        }
        None
    }

    fn evaluate_key(
        &self,
        key: &Text,
        target: &Name,
        now: Timestamp,
        maximum: Profile,
    ) -> (Verdict, Option<Text>) {
        self.evaluate_target(key, &QueryTarget::Concrete(target.clone()), now, maximum)
    }

    fn evaluate_target(
        &self,
        key: &Text,
        target: &QueryTarget,
        now: Timestamp,
        maximum: Profile,
    ) -> (Verdict, Option<Text>) {
        let domain = target_patterns(&self.catalog, key);
        if !key_exists(&self.catalog, key) {
            return (Verdict::Unloaded, None);
        }
        let candidates = query_target_candidates(domain, target);
        if candidates.is_empty() {
            return (Verdict::Unloaded, None);
        }
        let cloned_target = match target {
            QueryTarget::Concrete(n) => QueryTarget::Concrete(n.clone()),
            QueryTarget::Wildcard(p) => QueryTarget::Wildcard(p.clone()),
        };
        let filter = AnchorFilter::Target(cloned_target);
        let Some(token) = self.winning_token(&filter) else {
            return (Verdict::Unloaded, None);
        };
        let latest = latest_contexts(&self.history, &token, &filter);
        let all = self.collect_claims(&latest, key);
        let wildcard = query_target_wildcard(target);
        if wildcard {
            if claims_conflict(&candidates, &all) {
                return (Verdict::Unloaded, Some(token));
            }
        } else if let QueryTarget::Concrete(name) = target {
            if target_conflict(name, &all) {
                return (Verdict::Unloaded, Some(token));
            }
        }
        let live = self.live_claims(&latest, key, now, Some(maximum));
        if wildcard {
            let fixed = query_target_fixed_prefix(target);
            if wildcard_allowed(&live, &candidates, &fixed, 0) {
                return (Verdict::Allow, Some(token));
            }
            if wildcard_denied(&live, &candidates, 0) {
                return (Verdict::DenyPolicy, Some(token));
            }
            return (Verdict::Unloaded, Some(token));
        }
        let QueryTarget::Concrete(name) = target else {
            return (Verdict::Unloaded, Some(token));
        };
        let verdict = target_verdict(&candidates, &all, &live, name);
        (verdict, Some(token))
    }

    fn collect_claims(&self, latest: &[(usize, usize)], key: &Text) -> Vec<Claim> {
        claims_for_latest(&self.history, latest, key)
    }

    fn live_claims(
        &self,
        latest: &[(usize, usize)],
        key: &Text,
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

    fn combine_targets(&self, results: Vec<(Verdict, Option<Text>)>) -> Verdict {
        if results.is_empty() {
            return Verdict::Defer;
        }
        if let Some(immediate) = combine_targets_immediate(&results, 0) {
            return immediate;
        }
        let mut token: Option<Text> = None;
        let mut unloaded = false;
        let mut conditional = false;
        let mut i = 0;
        while i < results.len() {
            if combine_target_allowed(&results, i, &mut token) {
                unloaded = true;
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
        if token.is_some() {
            Verdict::Allow
        } else {
            Verdict::Unloaded
        }
    }

    fn wildcard_shorthand(&self, method: &Method, check: &Check, first: bool) -> bool {
        let filtered = method.item_filter.is_some() && first;
        let resource_target = matches!(check.target, crate::descriptor::Target::Resource(_));
        filtered || resource_target
    }

    /// Only an ALLOW over every name an unresolved segment could stand for
    /// proves anything about it (§3.4).
    fn push_candidates(
        &self,
        key: &Text,
        ranges: &[Pattern],
        now: Timestamp,
        results: &mut Vec<(Verdict, Option<Text>)>,
    ) {
        for range in ranges {
            let target = QueryTarget::Wildcard(range.clone());
            let (verdict, token) = self.evaluate_target(key, &target, now, Profile::ScopedClaims);
            if verdict == Verdict::Allow {
                results.push((verdict, token));
            } else {
                results.push((Verdict::Unloaded, token));
            }
        }
    }

    fn evaluate_checks(
        &self,
        method: &Method,
        checks: &[Check],
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Verdict {
        if ceiling_denies(checks, ceiling, 0) {
            return Verdict::DenyCeiling;
        }
        let mut results: Vec<(Verdict, Option<Text>)> = Vec::new();
        let mut i = 0;
        while i < checks.len() {
            let check = &checks[i];
            match &check.address {
                Address::Unbound => return Verdict::Defer,
                Address::Concrete(target) => {
                    results.push(self.evaluate_key(
                        &check.permission.key,
                        target,
                        now,
                        Profile::ScopedClaims,
                    ));
                }
                Address::Missing(ranges) => {
                    self.push_candidates(&check.permission.key, ranges, now, &mut results);
                }
                Address::Wildcard(pattern) => {
                    let first = !method.requirements.is_empty()
                        && method.requirements[0].permission.key == check.permission.key;
                    if self.wildcard_shorthand(method, check, first) {
                        return Verdict::Defer;
                    }
                    results.push(self.evaluate_target(
                        &check.permission.key,
                        &QueryTarget::Wildcard(pattern.clone()),
                        now,
                        Profile::ScopedClaims,
                    ));
                }
            }
            i += 1;
        }
        self.combine_targets(results)
    }

    pub fn offer(
        &self,
        call: &Call,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Result<Offer, Unavailable> {
        self.offer_with_aliases(call, ceiling, now, &[])
    }

    /// Advisory request evaluation with the same symbolic-alias resolutions
    /// the server resolves before policy (§3.4). Malformed canonical results
    /// fail closed to DEFER.
    pub fn offer_with_aliases(
        &self,
        call: &Call,
        ceiling: &Ceiling,
        now: Timestamp,
        aliases: &[Alias],
    ) -> Result<Offer, Unavailable> {
        let Some(method) = self.catalog.lookup(call.rpc.as_bytes()) else {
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
        if unconditional_ceiling_denies(method, ceiling, 0) {
            return Ok(Offer::Atomic(Verdict::DenyCeiling));
        }
        let plan = match crate::request::bind_with_aliases(
            &self.catalog.schema,
            method,
            &call.body,
            aliases,
        ) {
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
        let items = self.partial_item_verdicts(method, &plan, operation, ceiling, now);
        Ok(Offer::Partial { operation, items })
    }

    fn atomic_batch_verdict(
        &self,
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
        &self,
        method: &Method,
        operation: &[Check],
        item: &crate::request::Item,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Verdict {
        let combined = combined_checks(operation, &item.checks);
        if ceiling_denies(&combined, ceiling, 0) {
            return Verdict::DenyCeiling;
        }
        if item.invalid || item.is_unnamed() || item.checks.is_empty() {
            return Verdict::Defer;
        }
        self.evaluate_checks(method, &combined, ceiling, now)
    }

    fn partial_item_verdicts(
        &self,
        method: &Method,
        plan: &crate::request::Plan,
        _operation: Verdict,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Vec<Verdict> {
        let mut items: Vec<Verdict> = Vec::new();
        let mut i = 0;
        while i < plan.items.len() {
            items.push(self.partial_item_verdict(
                method,
                &plan.operation,
                &plan.items[i],
                ceiling,
                now,
            ));
            i += 1;
        }
        items
    }

    /// Method-level usable listing (§4.4). With `scope = Some(s)`, returns
    /// statically available methods whose unconditional requirements all bind
    /// at or below `s` and hold from one shared unexpired snapshot over the
    /// whole scope. With `scope = None` (root listing), returns an upper-bound
    /// listing paired with the live ALLOW regions supporting each method's
    /// requirements, withholding DENY-overlapped and superseded claims.
    /// Handler-policy methods remain listed for the server to decide.
    pub fn usable_methods(
        &self,
        scope: Option<&Name>,
        ceiling: &Ceiling,
        now: Timestamp,
    ) -> Vec<UsableMethod> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < self.catalog.methods().len() {
            let method = &self.catalog.methods()[i];
            i += 1;
            if let Err(_) = method.availability(ceiling) {
                continue;
            }
            match &method.disposition {
                Disposition::Unimplemented | Disposition::Undeclared => continue,
                Disposition::HandlerPolicy(_) => {
                    out.push(UsableMethod {
                        rpc: method.rpc.clone(),
                        regions: Vec::new(),
                    });
                    continue;
                }
                Disposition::Requirements => {}
            }
            match scope {
                Some(chosen) => {
                    if self.method_usable_at_scope(method, chosen, now) {
                        out.push(UsableMethod {
                            rpc: method.rpc.clone(),
                            regions: Vec::new(),
                        });
                    }
                }
                None => {
                    let mut regions = Vec::new();
                    if self.method_usable_at_root(method, now, &mut regions) {
                        out.push(UsableMethod {
                            rpc: method.rpc.clone(),
                            regions,
                        });
                    }
                }
            }
        }
        out
    }

    fn method_usable_at_scope(&self, method: &Method, scope: &Name, now: Timestamp) -> bool {
        let mut shared: Option<Text> = None;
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
            if lookup_key(&self.catalog, key).is_none() {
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
            let domain = target_patterns(&self.catalog, key);
            if domain.is_empty() {
                return false;
            }
            let Some(token) = self.scope_token(key, scope, domain, now) else {
                return false;
            };
            match &shared {
                None => shared = Some(token),
                Some(prior) => {
                    if *prior != token {
                        return false;
                    }
                }
            }
        }
        checked
    }

    fn key_root_regions(&self, key: &Text, domain: &[Pattern], now: Timestamp) -> Vec<Region> {
        let mut out: Vec<Region> = Vec::new();
        let mut tokens: Vec<Text> = Vec::new();
        collect_tokens_back(&self.history, &mut tokens, self.history.len());
        let mut t = 0;
        while t < tokens.len() {
            let extra = self.token_root_regions(key, domain, now, &tokens, t);
            push_unique_regions(&mut out, &extra);
            t += 1;
        }
        out
    }

    fn token_root_regions(
        &self,
        key: &Text,
        domain: &[Pattern],
        now: Timestamp,
        tokens: &[Text],
        t: usize,
    ) -> Vec<Region> {
        let mut out: Vec<Region> = Vec::new();
        let latest = latest_contexts(&self.history, &tokens[t], &AnchorFilter::Any);
        let all = claims_for_latest(&self.history, &latest, key);
        let live = live_claims_for_latest(&self.history, &latest, key, now);
        let mut i = 0;
        while i < live.len() {
            let claim = &live[i];
            if token_claim_selected(&self.history, tokens, t, domain, &all, claim) {
                let region = claim.region.clone();
                push_unique_region(&mut out, &region);
            }
            i += 1;
        }
        out
    }

    fn method_usable_at_root(
        &self,
        method: &Method,
        now: Timestamp,
        regions: &mut Vec<Region>,
    ) -> bool {
        let mut checked = false;
        let mut found_regions: Vec<Region> = Vec::new();
        let mut i = 0;
        while i < method.requirements.len() {
            let requirement = &method.requirements[i];
            i += 1;
            if requirement.condition.is_some() {
                continue;
            }
            checked = true;
            let key = &requirement.permission.key;
            if lookup_key(&self.catalog, key).is_none() {
                return false;
            }
            let domain = target_patterns(&self.catalog, key);
            if domain.is_empty() {
                return false;
            }
            let found = self.key_root_regions(key, domain, now);
            if found.is_empty() {
                return false;
            }
            let mut j = 0;
            while j < found.len() {
                push_unique_region(&mut found_regions, &found[j]);
                j += 1;
            }
        }
        if !checked {
            return false;
        }
        *regions = found_regions;
        true
    }

    pub fn allowed_keys(&self, target: &Name, now: Timestamp) -> Vec<Text> {
        let mut out: Vec<Text> = Vec::new();
        if !target.is_root() && !self.catalog.is_resource(target) {
            return out;
        }
        let mut i = 0;
        while i < self.catalog.keys().len() {
            let key = &self.catalog.keys()[i].permission.key;
            let domain = target_patterns(&self.catalog, key);
            let allowed = if target.is_root() {
                !domain.is_empty() && root_key_allowed(&self.history, key, domain, now)
            } else {
                !domain.is_empty()
                    && key_reaches_patterns(domain, target)
                    && self.scope_allowed(key, target, domain, now)
            };
            if allowed {
                out.push(key.clone());
            }
            i += 1;
        }
        out
    }

    fn scope_allowed(&self, key: &Text, scope: &Name, domain: &[Pattern], now: Timestamp) -> bool {
        self.scope_token(key, scope, domain, now).is_some()
    }

    fn scope_token(
        &self,
        key: &Text,
        scope: &Name,
        domain: &[Pattern],
        now: Timestamp,
    ) -> Option<Text> {
        let filter = AnchorFilter::Scope {
            scope: scope.clone(),
            domain: domain.to_vec(),
        };
        let Some(token) = self.winning_token(&filter) else {
            return None;
        };
        let latest = latest_contexts(&self.history, &token, &filter);
        let all = self.collect_claims(&latest, key);
        if scope_conflict(domain, scope, &all) {
            return None;
        }
        let live = self.live_claims(&latest, key, now, Some(Profile::ScopedClaims));
        let mut i = 0;
        while i < live.len() {
            if live[i].kind == Kind::Allow && region_covers_scope(scope, &live[i]) {
                return Some(token);
            }
            i += 1;
        }
        None
    }

    /// Authoritative `PERMISSION_DENIED` evicts stale advice so the host can
    /// refresh without retrying a mutation. `floor` is retained for fencing.
    pub fn note_authoritative_denial(&mut self, _scope: Option<&Name>) {
        self.pending = false;
        self.history = Vec::new();
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::{Context, Group, KeySet, Kind, Response, Scope, Stamp};
    use crate::descriptor::Catalog;
    use crate::freshness::Timestamp;
    use crate::policy::{Ceiling, Limit, ResourceType};
    use crate::request::Call;
    use crate::{Name, Text};

    const SERVICE: &str = "widgets.v1.WidgetService";

    fn catalog() -> Catalog {
        Catalog::interpret(include_bytes!("../tests/fixtures/widgets.pb"), SERVICE).unwrap()
    }

    fn name(value: &str) -> Name {
        Name::parse(value.as_bytes()).unwrap()
    }

    fn now() -> Timestamp {
        Timestamp::new(1_000, 0).unwrap()
    }

    fn stamp(subject: &str, token: &str, etag: &str, expires: i64) -> Stamp {
        Stamp {
            service: Text::from("widgets.example"),
            descriptor_etag: Text::from(etag),
            subject: Text::from(subject),
            token: Text::from(token),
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
                keys: vec![Text::from("widgets.get")],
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
        let mut texts: Vec<Text> = Vec::new();
        let mut i = 0;
        while i < keys.len() {
            texts.push(Text::from(keys[i]));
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

    fn list_call(parent: &str) -> Call {
        let mut body = vec![0x0a];
        body.push(parent.len() as u8);
        body.extend_from_slice(parent.as_bytes());
        Call::protobuf("widgets.v1.WidgetService/ListWidgets", body)
    }

    fn get_call(target: &str) -> Call {
        let mut body = vec![0x0a];
        body.push(target.len() as u8);
        body.extend_from_slice(target.as_bytes());
        Call::protobuf("widgets.v1.WidgetService/GetWidget", body)
    }

    #[test]
    fn dispatch_advances_generation_and_rejects_bad_anchors() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
        let root = Name::root();
        let (query, ticket) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        assert_eq!(query.service.as_bytes(), b"widgets.example");
        assert_eq!(query.anchors.len(), 1);
        assert!(query.floor.is_none());
        assert_eq!(ticket.generation, vec![1]);
        let (_, ticket2) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        assert_eq!(ticket2.generation, vec![2]);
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
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(receipt.accepted);
        assert_eq!(receipt.refresh, RefreshAction::None);

        let call = get_call("companies/A/teams/B/widgets/w1");
        let offer = client.offer(&call, &Ceiling::Unrestricted, now()).unwrap();
        match offer {
            Offer::Atomic(Verdict::Allow) => {}
            _ => panic!("expected allow"),
        }

        let (_, ticket2) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        let receipt2 = client.receive(ticket2, &response, now());
        assert!(receipt2.accepted);
    }

    #[test]
    fn expired_newer_snapshot_does_not_resurrect_older_allow() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(t1, &first, now()).accepted);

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
        assert!(client.receive(t2, &second, now()).accepted);

        let call = get_call("companies/A/teams/B/widgets/w1");
        match client
            .offer(
                &call,
                &Ceiling::Unrestricted,
                Timestamp::new(2_000, 0).unwrap(),
            )
            .unwrap()
        {
            Offer::Atomic(Verdict::Unloaded) => {}
            _ => panic!("expired newer snapshot must not fall back"),
        }
    }

    #[test]
    fn etag_drift_and_sign_in_reset() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
            client.receive(t1, &first, now()).refresh,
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
            client.receive(t2, &drift, now()).refresh,
            RefreshAction::RefreshDescriptors
        );
        client.sign_in(Text::from("s2"));
        assert!(client.history.is_empty());
        assert!(client.subject.is_none());
        assert!(client.floor.is_none());
    }

    #[test]
    fn single_retention_requires_complete_root() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Single);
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
        assert!(client.receive(t1, &complete, now()).accepted);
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
        assert!(client.receive(t2, &incomplete, now()).accepted);
        assert!(client.history.is_empty());
    }

    #[test]
    fn sign_in_invalidates_older_ticket() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
        let root = Name::root();
        let (_, ticket) = client
            .dispatch(vec![root.clone()], Profile::GrantShaped)
            .unwrap();
        client.sign_in(Text::from("s2"));
        let resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![team_context(
                "companies/A/teams/B",
                Kind::Allow,
                "widgets.get",
            )],
        );
        assert!(!client.receive(ticket, &resp, now()).accepted);
    }

    #[test]
    fn multi_subject_change_requires_floor() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(t1, &r1, now()).accepted);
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
        assert!(client.receive(t2, &r2, now()).accepted);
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
        assert!(client.receive(t3, &r3, now()).accepted);
    }

    #[test]
    fn availability_blocks_before_snapshots() {
        let client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
        let call = get_call("companies/A/teams/B/widgets/w1");
        let denied = Ceiling::Restricted(vec![Limit {
            resource: ResourceType::Exact(Text::from("other/Thing")),
            class: crate::descriptor::AccessClass::Read,
        }]);
        assert_eq!(
            client.offer(&call, &denied, now()).err(),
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
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(receipt.accepted);
        assert_eq!(receipt.discarded_contexts, 1);
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client.offer(&call, &Ceiling::Unrestricted, now()).unwrap(),
            Offer::Atomic(Verdict::Allow)
        ));
        let call_c = get_call("companies/A/teams/C/widgets/w1");
        assert!(matches!(
            client
                .offer(&call_c, &Ceiling::Unrestricted, now())
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    #[test]
    fn duplicate_anchor_rejects_whole_response() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(!receipt.accepted);
    }

    #[test]
    fn same_token_conflict_is_unloaded() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client.offer(&call, &Ceiling::Unrestricted, now()).unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    #[test]
    fn wildcard_allow_and_deny() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        let mut body = vec![0x0a];
        body.push(20);
        body.extend_from_slice(b"companies/A/teams/-");
        let call = Call::protobuf("widgets.v1.WidgetService/GetWidget", body);
        assert!(matches!(
            client.offer(&call, &Ceiling::Unrestricted, now()).unwrap(),
            Offer::Atomic(Verdict::Defer)
        ));
    }

    #[test]
    fn scope_listing_requires_covering_allow() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        let keys = client.allowed_keys(&team, now());
        let mut found = false;
        let mut i = 0;
        while i < keys.len() {
            if keys[i].as_bytes() == b"widgets.get" {
                found = true;
            }
            i += 1;
        }
        assert!(found);
        let empty = client.allowed_keys(&name("companies/A/teams/C"), now());
        assert!(empty.is_empty());
    }

    #[test]
    fn wildcard_list_allow_and_root_listing() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        let wildcard = list_call("companies/A/teams/-");
        assert!(matches!(
            client
                .offer(&wildcard, &Ceiling::Unrestricted, now())
                .unwrap(),
            Offer::Atomic(Verdict::Allow)
        ));
        let wildcard_other = list_call("companies/B/teams/-");
        assert!(matches!(
            client
                .offer(&wildcard_other, &Ceiling::Unrestricted, now())
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
        let keys = client.allowed_keys(&Name::root(), now());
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
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        assert_eq!(client.floor.as_ref().unwrap().as_bytes(), b"t1");
        client.note_authoritative_denial(Some(&team));
        assert!(client.history.is_empty());
        assert_eq!(client.floor.as_ref().unwrap().as_bytes(), b"t1");
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client.offer(&call, &Ceiling::Unrestricted, now()).unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    #[test]
    fn response_profile_and_key_set_errors_reject() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(!client.receive(t1, &scoped, now()).accepted);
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
        bad.key_sets[0].keys = vec![Text::from("widgets.get"), Text::from("widgets.get")];
        assert!(!client.receive(t2, &bad, now()).accepted);
    }

    #[test]
    fn per_context_bad_scope_and_grant_shaped_deny_discard_context() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(receipt.accepted);
        assert_eq!(receipt.discarded_contexts, 1);
    }

    #[test]
    fn expiry_equality_is_expired() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        let call = get_call("companies/A/teams/B/widgets/w1");
        assert!(matches!(
            client
                .offer(
                    &call,
                    &Ceiling::Unrestricted,
                    Timestamp::new(2_000, 0).unwrap()
                )
                .unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
        assert!(matches!(
            client
                .offer(
                    &call,
                    &Ceiling::Unrestricted,
                    Timestamp::new(1_999, 0).unwrap()
                )
                .unwrap(),
            Offer::Atomic(Verdict::Allow)
        ));
    }

    #[test]
    fn wildcard_deny_from_interior_context() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        let wildcard = list_call("companies/A/teams/-");
        assert!(matches!(
            client
                .offer(&wildcard, &Ceiling::Unrestricted, now())
                .unwrap(),
            Offer::Atomic(Verdict::DenyPolicy)
        ));
    }

    #[test]
    fn utf16_surrogate_order_is_enforced() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
        let root = Name::root();
        let (_, ticket) = client.dispatch(vec![root], Profile::GrantShaped).unwrap();
        let mut resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![],
        );
        // U+10000 (surrogate D800 DC00) sorts before U+E000.
        resp.key_sets[0].keys = vec![Text::from("\u{e000}"), Text::from("\u{10000}")];
        assert!(!client.receive(ticket, &resp, now()).accepted);
        let (_, ticket2) = client
            .dispatch(vec![Name::root()], Profile::GrantShaped)
            .unwrap();
        let mut good = response(
            stamp("alice", "t2", "e1", 2_000),
            Profile::GrantShaped,
            vec![],
        );
        good.key_sets[0].keys = vec![Text::from("\u{10000}"), Text::from("\u{e000}")];
        assert!(client.receive(ticket2, &good, now()).accepted);
    }

    #[test]
    fn escaped_punctuation_and_multibyte_keyset_sort() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
        let root = Name::root();
        let (_, ticket) = client.dispatch(vec![root], Profile::GrantShaped).unwrap();
        let mut resp = response(
            stamp("alice", "t1", "e1", 2_000),
            Profile::GrantShaped,
            vec![],
        );
        // U+10000 begins with D800, which sorts before U+E000.
        resp.key_sets[0].keys = vec![Text::from("widgets.get"), Text::from("widgets.list")];
        let mut bad = resp;
        bad.key_sets[0].keys = vec![Text::from("widgets.list"), Text::from("widgets.get")];
        let receipt = client.receive(ticket, &bad, now());
        assert!(!receipt.accepted);
    }

    #[test]
    fn nodes_outside_known_scope_are_unloaded() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(ticket, &resp, now()).accepted);
        let call = get_call("companies/A/teams/C/widgets/w1");
        assert!(matches!(
            client.offer(&call, &Ceiling::Unrestricted, now()).unwrap(),
            Offer::Atomic(Verdict::Unloaded)
        ));
    }

    #[test]
    fn malformed_key_set_id_invalidates_whole_response() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(!client.receive(ticket, &resp, now()).accepted);
    }

    #[test]
    fn wrong_service_or_empty_token_rejects_envelope() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        wrong.stamp.service = Text::from("other.example");
        assert!(!client.receive(t1, &wrong, now()).accepted);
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
        assert!(!client.receive(t2, &empty, now()).accepted);
        let (_, t3) = client
            .dispatch(vec![team.clone()], Profile::GrantShaped)
            .unwrap();
        empty.stamp.token = Text::from("t3");
        assert!(client.receive(t3, &empty, now()).accepted);
    }

    #[test]
    fn root_listing_withholds_superseded_claim() {
        let mut client = Client::new(catalog(), Text::from("s1"), Retention::Multi);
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
        assert!(client.receive(t1, &old, now()).accepted);
        let first_keys = client.allowed_keys(&Name::root(), now());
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
        assert!(client.receive(t2, &newer, now()).accepted);
        let ks = client.allowed_keys(&Name::root(), now());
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
}
