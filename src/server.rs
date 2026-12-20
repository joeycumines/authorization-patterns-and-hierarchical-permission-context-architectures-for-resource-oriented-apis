//! Registration, the interceptor and the handler boundary (§§4.2–4.4).
//! Client snapshots never enter this module.

use crate::alias;
use crate::context::Projection;
use crate::descriptor::{Binding, Catalog, Disposition, Method, Standard, Target};
use crate::policy::{
    self, Ceiling, Decision, ErrorPolicy, Evaluation, Facts, Grant, PolicyError, Preview, Rule,
};
use crate::request::{self, Address, Call, Check};
use crate::store::{Boundary, Policy};
use crate::{Name, Pattern, Text};

impl Caller {
    pub fn new(principal: &str, subject_context: &str) -> Self {
        Self {
            principal: Text::from(principal),
            subject_context: Text::from(subject_context),
            credential: Ceiling::Unrestricted,
            grants: Vec::new(),
        }
    }
}

/// Authenticated input, supplied on each call. `subject_context` identifies
/// the principal, session, delegation and credential ceiling together.
pub struct Caller {
    pub principal: Text,
    pub subject_context: Text,
    pub credential: Ceiling,
    pub grants: Vec<Grant>,
}

pub struct Handlers {
    pub policies: Vec<Text>,
    pub item_filters: Vec<Text>,
    pub wildcard_gets: Vec<Text>,
    pub partial_batches: Vec<Text>,
    pub predicates: Vec<Text>,
}

impl Handlers {
    pub fn none() -> Self {
        Self {
            policies: Vec::new(),
            item_filters: Vec::new(),
            wildcard_gets: Vec::new(),
            partial_batches: Vec::new(),
            predicates: Vec::new(),
        }
    }
}

pub struct Server {
    pub(crate) catalog: Catalog,
    pub(crate) policy: Policy,
    pub(crate) projection: Projection,
    pub(crate) handlers: Handlers,
    pub(crate) errors: ErrorPolicy,
}

pub use crate::alias::Alias;

pub struct Observation {
    pub name: Name,
    pub revision: Text,
    pub row: Presence,
}

/// A row found outside the addressed collection is not a member, even if
/// the same physical entity is visible by another path.
pub enum Presence {
    Absent,
    NonMember,
    Member(Facts),
}

pub type Existence = Presence;

pub enum Obligation {
    Predicate { key: Text, target: Name },
    Resolve { key: Text, candidates: Pattern },
    FilterParents { key: Text, candidates: Pattern },
    FilterItems { key: Text },
    PartialBatch,
    HandlerPolicy(Text),
    DeploymentPolicy,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    PermissionDenied,
    InvalidArgument,
    NotFound,
    AlreadyExists,
    Unimplemented,
    Unavailable,
    FailedPrecondition,
    Aborted,
    ServerFault,
}

pub type StatusCode = Code;

/// All fields are observable. In particular the resource stays empty on
/// root denials; it cannot be populated from a resolved alias.
#[derive(Clone)]
pub struct Status {
    pub code: Code,
    pub message: Text,
    pub reason: Text,
    pub domain: Text,
    pub permission: Text,
    pub resource: Text,
}

impl core::fmt::Debug for Status {
    // Debug logging should not inadvertently include caller-supplied names.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.code.fmt(f)
    }
}

impl Status {
    fn error(domain: &Text, code: Code, reason: &str, message: &str) -> Self {
        Self {
            code,
            message: Text::from(message),
            reason: Text::from(reason),
            domain: domain.clone(),
            permission: Text::from(""),
            resource: Text::from(""),
        }
    }

    fn fault(domain: &Text) -> Self {
        Self::error(
            domain,
            Code::ServerFault,
            "AUTHORIZATION_ERROR",
            "Authorization unavailable.",
        )
    }

    fn denied_diagnostic(domain: &Text, key: &Text, resource: &Text) -> Self {
        let message = Text::from("Permission '").join("", key);
        let message = if resource.is_empty() {
            message.join(
                "",
                &Text::from("' denied (or the resource might not exist)."),
            )
        } else {
            message
                .join("' denied on resource '", resource)
                .join("", &Text::from("' (or it might not exist)."))
        };
        Self {
            code: Code::PermissionDenied,
            message,
            reason: Text::from("PERMISSION_DENIED"),
            domain: domain.clone(),
            permission: key.clone(),
            resource: resource.clone(),
        }
    }

    fn denied(domain: &Text, key: &Text, supplied: &Text) -> Self {
        Self::denied_diagnostic(domain, key, &supplied.diagnostic())
    }

    fn with_permission(&self, key: &Text) -> Self {
        Self::denied_diagnostic(&self.domain, key, &self.resource)
    }

    pub fn invalid_argument(domain: &Text) -> Self {
        Self::error(
            domain,
            Code::InvalidArgument,
            "INVALID_ARGUMENT",
            "Invalid argument.",
        )
    }

    pub fn not_found(domain: &Text) -> Self {
        Self::error(domain, Code::NotFound, "NOT_FOUND", "Resource not found.")
    }

    pub fn already_exists(domain: &Text) -> Self {
        Self::error(
            domain,
            Code::AlreadyExists,
            "ALREADY_EXISTS",
            "Resource already exists.",
        )
    }

    pub fn failed_precondition(domain: &Text) -> Self {
        Self::error(
            domain,
            Code::FailedPrecondition,
            "FAILED_PRECONDITION",
            "Failed precondition.",
        )
    }

    pub fn aborted(domain: &Text) -> Self {
        Self::error(domain, Code::Aborted, "ABORTED", "Operation aborted.")
    }

    pub fn unimplemented(domain: &Text) -> Self {
        Self::error(
            domain,
            Code::Unimplemented,
            "UNIMPLEMENTED",
            "Method not implemented.",
        )
    }

    pub fn unavailable(domain: &Text) -> Self {
        Self::error(
            domain,
            Code::Unavailable,
            "UNAVAILABLE",
            "Service unavailable.",
        )
    }
}

/// Internal metadata traveling in `Read` without enlarging its public shape.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReadKind {
    Read,
    Write,
    Delete,
    OpenStream,
    List,
}

/// The interceptor has not authorized a write. The handler still needs
/// membership, collision, validation and transaction checks.
#[must_use]
pub struct Proceed {
    obligations: Vec<Obligation>,
    next: Step,
}

impl Proceed {
    pub fn obligations(&self) -> &[Obligation] {
        &self.obligations
    }

    pub fn begin(self) -> Step {
        self.next
    }
}

#[must_use]
pub enum Step {
    Read(Read),
    Complete(Outcome),
}

/// A single-use request for membership and, only if necessary, row facts.
/// Return one coherent observation at the requested revision.
#[must_use]
pub struct Read {
    /// The row to observe.
    name: Name,
    /// What the method acts on. It differs when a requirement on another
    /// request field is the one that needs a row.
    effect: Name,
    /// Every requirement already holds without row facts.
    settled: bool,
    revision: Text,
    subject: Text,
    predicates: Vec<Text>,
    evaluations: Vec<Evaluation>,
    rules: Vec<Rule>,
    errors: ErrorPolicy,
    /// The key that needs the row, beside `extra_keys` on the same target.
    key: Text,
    denial: Status,
    /// Every failure reports `denial` as it stands.
    opaque: bool,
    disclose_missing: bool,
    kind: ReadKind,
    allow_missing: bool,
    validate_only: bool,
    invalid: bool,
    extra_keys: Vec<Text>,
}

pub enum Effect {
    NoChange,
    Read(Name),
    List(Name),
    ListRange(Pattern),
    Write(Name),
    Delete(Name),
    OpenStream,
}

pub struct Outcome {
    effects: Vec<Effect>,
    failed_requests: Vec<(usize, Status)>,
}

impl Outcome {
    fn one(effect: Effect) -> Self {
        let mut effects = Vec::new();
        effects.push(effect);
        Self {
            effects,
            failed_requests: Vec::new(),
        }
    }

    pub fn effects(&self) -> &[Effect] {
        &self.effects
    }

    pub fn failed_requests(&self) -> &[(usize, Status)] {
        &self.failed_requests
    }
}

fn failed_extra(
    rules: &[Rule],
    extra_keys: &[Text],
    target: &Name,
    facts: &Facts,
    errors: ErrorPolicy,
) -> Option<Text> {
    for extra in extra_keys.iter() {
        if policy::decide(rules, extra, target, facts, errors) != Decision::Allow {
            return Some(extra.clone());
        }
    }
    None
}

fn finish_absent_allow(
    kind: ReadKind,
    validate_only: bool,
    invalid: bool,
    domain: &Text,
    target: &Name,
) -> Result<Outcome, Status> {
    if invalid {
        return Err(Status::invalid_argument(domain));
    }
    if validate_only || kind == ReadKind::Delete {
        return Ok(Outcome::one(Effect::NoChange));
    }
    finish_allow(kind, validate_only, invalid, domain, target)
}

fn finish_allow(
    kind: ReadKind,
    validate_only: bool,
    invalid: bool,
    domain: &Text,
    target: &Name,
) -> Result<Outcome, Status> {
    if invalid {
        return Err(Status::invalid_argument(domain));
    }
    if validate_only {
        return Ok(Outcome::one(Effect::NoChange));
    }
    let effect = match kind {
        ReadKind::Write => Effect::Write(target.clone()),
        ReadKind::Delete => Effect::Delete(target.clone()),
        ReadKind::OpenStream => Effect::OpenStream,
        ReadKind::List => Effect::List(target.clone()),
        ReadKind::Read => Effect::Read(target.clone()),
    };
    Ok(Outcome::one(effect))
}

impl Read {
    pub fn target(&self) -> &Name {
        &self.name
    }

    pub fn revision(&self) -> &Text {
        &self.revision
    }

    pub fn subject_context(&self) -> &Text {
        &self.subject
    }

    pub fn predicates(&self) -> &[Text] {
        &self.predicates
    }

    pub fn evaluations(&self) -> &[Evaluation] {
        &self.evaluations
    }

    fn refuse(&self, key: &Text) -> Status {
        if self.opaque {
            self.denial.clone()
        } else {
            self.denial.with_permission(key)
        }
    }

    pub fn finish(self, observation: Observation) -> Result<Outcome, Status> {
        if observation.revision != self.revision || observation.name != self.name {
            return Err(Status::fault(&self.denial.domain));
        }
        match observation.row {
            Presence::Absent | Presence::NonMember => {
                let unknown = Facts::unknown();
                let primary_ok = self.settled
                    || policy::decide(&self.rules, &self.key, &self.name, &unknown, self.errors)
                        == Decision::Allow;
                let extra_fail = failed_extra(
                    &self.rules,
                    &self.extra_keys,
                    &self.name,
                    &unknown,
                    self.errors,
                );
                let all_ok = primary_ok && extra_fail.is_none();
                if self.kind == ReadKind::Write && self.allow_missing {
                    if all_ok {
                        return finish_absent_allow(
                            self.kind,
                            self.validate_only,
                            self.invalid,
                            &self.denial.domain,
                            &self.effect,
                        );
                    }
                    if let Some(key) = extra_fail {
                        return Err(self.refuse(&key));
                    }
                    return Err(self.denial);
                }
                if self.kind == ReadKind::Delete && self.allow_missing {
                    if all_ok || self.disclose_missing {
                        return finish_absent_allow(
                            self.kind,
                            self.validate_only,
                            self.invalid,
                            &self.denial.domain,
                            &self.effect,
                        );
                    }
                    if let Some(key) = extra_fail {
                        return Err(self.refuse(&key));
                    }
                    return Err(self.denial);
                }
                if self.disclose_missing {
                    Err(Status::not_found(&self.denial.domain))
                } else if let Some(key) = extra_fail {
                    Err(self.refuse(&key))
                } else {
                    Err(self.denial)
                }
            }
            Presence::Member(facts) => {
                let primary_ok = self.settled
                    || policy::decide(&self.rules, &self.key, &self.name, &facts, self.errors)
                        == Decision::Allow;
                if !primary_ok {
                    return Err(self.denial);
                }
                let extra = failed_extra(
                    &self.rules,
                    &self.extra_keys,
                    &self.name,
                    &facts,
                    self.errors,
                );
                if let Some(key) = extra {
                    return Err(self.refuse(&key));
                }
                finish_allow(
                    self.kind,
                    self.validate_only,
                    self.invalid,
                    &self.denial.domain,
                    &self.effect,
                )
            }
        }
    }
}

fn contains(values: &[Text], name: &Text) -> bool {
    for value in values {
        if *value == *name {
            return true;
        }
    }
    false
}

fn universal(rules: &[Rule], key: &Text, pattern: &Pattern) -> bool {
    let mut permitted = false;
    for rule in rules {
        if rule.selects(key) && pattern.reaches(&rule.scope) {
            if rule.effect == policy::Effect::Forbid {
                return false;
            }
            if !rule.is_hidden(key)
                && !rule.may_error
                && rule.predicate.is_none()
                && pattern.covered_by(&rule.scope)
            {
                permitted = true;
            }
        }
    }
    permitted
}

fn can_disclose(rules: &[Rule], list: &Method, target: &Name, errors: ErrorPolicy) -> bool {
    if list.requirements.is_empty() {
        return false;
    }
    let parent = target.parent();
    let mut checked = false;
    for requirement in list.requirements.iter() {
        if requirement.condition.is_some() {
            continue;
        }
        checked = true;
        let site = match requirement.binding.target {
            Target::Root => Name::root(),
            _ => parent.clone(),
        };
        if !site.is_root() && !in_domain(&requirement.binding.target_patterns(), &site) {
            return false;
        }
        let view = policy::preview(rules, &requirement.permission.key, &site, errors);
        if !matches!(view, Preview::Allowed) {
            return false;
        }
    }
    checked
}

fn in_domain(patterns: &[Pattern], name: &Name) -> bool {
    for pattern in patterns {
        if pattern.matches(name) {
            return true;
        }
    }
    false
}

fn search_filter_check(method: &Method, check: &Check) -> bool {
    if method.item_filter.is_none() {
        return false;
    }
    if check.target.is_resource() {
        return false;
    }
    matches!(check.address, Address::Wildcard(_))
}

/// A disclosable forbid that settles every matching parent. A private one
/// would reveal itself by refusing up front (§4.3).
fn campaign_forbid_covers(
    rules: &[Rule],
    key: &Text,
    pattern: &Pattern,
    errors: ErrorPolicy,
) -> bool {
    for rule in rules {
        if rule.selects(key)
            && rule.effect == policy::Effect::Forbid
            && !rule.is_hidden(key)
            && rule.predicate.is_none()
            && (!rule.may_error || errors == ErrorPolicy::FailClosed)
            && pattern.covered_by(&rule.scope)
        {
            return true;
        }
    }
    false
}

fn scopes_touch(left: &Pattern, right: &Name) -> bool {
    let mut i = 0;
    while i < left.atoms.len() && i < right.segments().len() {
        if let crate::Atom::Literal(value) = &left.atoms[i] {
            if *value != right.segments()[i] {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Whether a wildcard needs a proof over every match that private rules the
/// deployment permits could falsify. The refusal is the same whether or not
/// such a rule exists (§3.6).
fn is_withheld(method: &Method, check: &Check, boundaries: &[Boundary]) -> bool {
    let Address::Wildcard(pattern) = &check.address else {
        return false;
    };
    if search_filter_check(method, check) || check.target.is_resource() {
        return false;
    }
    policy::private_below(boundaries, &check.permission.key, pattern)
}

fn method_check_preview(
    method: &Method,
    check: &Check,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Preview {
    if let Address::Wildcard(pattern) = &check.address {
        if search_filter_check(method, check) {
            if campaign_forbid_covers(rules, &check.permission.key, pattern, errors) {
                return Preview::Refuse;
            }
            return Preview::Pending;
        }
        if check.target.is_resource() {
            return Preview::Pending;
        }
        if !universal(rules, &check.permission.key, pattern) {
            return Preview::Refuse;
        }
        return Preview::Allowed;
    }
    match &check.address {
        Address::Concrete(target) => policy::preview(rules, &check.permission.key, target, errors),
        _ => Preview::Refuse,
    }
}

fn check_denial(domain: &Text, check: &Check) -> Status {
    // A name that was resolved is echoed whole, so that the status never
    // shows where or at what depth it resolved (§4.3).
    if !check.indirect
        && let Target::ParentOf(_) = &check.target
        && let Ok(name) = Name::parse(check.supplied.as_bytes())
        && let Ok(prefix) = Text::parse(&name.parent().to_bytes())
    {
        return Status::denied_diagnostic(domain, &check.reported, &prefix);
    }
    Status::denied(domain, &check.reported, &check.supplied)
}

pub(crate) fn method_key(method: &Method) -> Text {
    let mut fallback = Text::from("");
    let mut has_fallback = false;
    let mut chosen = Text::from("");
    let mut has_chosen = false;
    for requirement in method.requirements.iter() {
        if !has_fallback {
            fallback = requirement.permission.key.clone();
            has_fallback = true;
        }
        if !has_chosen && requirement.condition.is_none() {
            chosen = requirement.permission.key.clone();
            has_chosen = true;
        }
    }
    if has_chosen {
        chosen
    } else if has_fallback {
        fallback
    } else {
        Text::from("")
    }
}

fn first_credential_denial(checks: &[Check], caller: &Caller, domain: &Text) -> Option<Status> {
    for check in checks {
        if !caller.credential.permits(&check.permission) {
            return Some(check_denial(domain, check));
        }
    }
    None
}

/// The first bound check that policy refuses without reading a row. An
/// unbindable one is left for the caller to settle.
fn first_bound_denial(
    method: &Method,
    checks: &[Check],
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
    domain: &Text,
) -> Option<Status> {
    for check in checks {
        if matches!(check.address, Address::Unbound) {
            continue;
        }
        if is_withheld(method, check, boundaries)
            || matches!(
                method_check_preview(method, check, rules, errors),
                Preview::Refuse
            )
        {
            return Some(check_denial(domain, check));
        }
    }
    None
}

fn first_static_denial(
    method: &Method,
    checks: &[Check],
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
    domain: &Text,
) -> Option<Status> {
    for check in checks {
        if matches!(check.address, Address::Unbound)
            || is_withheld(method, check, boundaries)
            || matches!(
                method_check_preview(method, check, rules, errors),
                Preview::Refuse
            )
        {
            return Some(check_denial(domain, check));
        }
    }
    None
}

fn pending_index(
    method: &Method,
    checks: &[Check],
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Option<usize> {
    pending_index_after(method, checks, 0, rules, errors)
}

fn pending_index_after(
    method: &Method,
    checks: &[Check],
    start: usize,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Option<usize> {
    let mut index = start;
    while index < checks.len() {
        if matches!(
            method_check_preview(method, &checks[index], rules, errors),
            Preview::Pending
        ) {
            return Some(index);
        }
        index += 1;
    }
    None
}

fn pattern_same(left: &Pattern, right: &Pattern) -> bool {
    if left.atoms.len() != right.atoms.len() {
        return false;
    }
    let mut i = 0;
    while i < left.atoms.len() {
        match (&left.atoms[i], &right.atoms[i]) {
            (crate::Atom::Literal(a), crate::Atom::Literal(b)) => {
                if a != b {
                    return false;
                }
            }
            (crate::Atom::Id(_), crate::Atom::Id(_)) => {}
            _ => return false,
        }
        i += 1;
    }
    true
}

fn same_target(left: &Address, right: &Address) -> bool {
    match (left, right) {
        (Address::Concrete(a), Address::Concrete(b)) => a == b,
        (Address::Wildcard(a), Address::Wildcard(b)) => pattern_same(a, b),
        _ => false,
    }
}

fn all_pending_share_target(
    method: &Method,
    plan: &request::Plan,
    chosen: usize,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> bool {
    let reference = &plan.operation[chosen].address;
    for check in plan.operation.iter() {
        if matches!(
            method_check_preview(method, check, rules, errors),
            Preview::Pending
        ) && !same_target(reference, &check.address)
        {
            return false;
        }
    }
    true
}

fn extra_pending_keys(
    method: &Method,
    plan: &request::Plan,
    chosen: usize,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Vec<Text> {
    let mut keys = Vec::new();
    let reference = &plan.operation[chosen].address;
    let mut index = 0;
    while index < plan.operation.len() {
        if index != chosen
            && same_target(reference, &plan.operation[index].address)
            && matches!(
                method_check_preview(method, &plan.operation[index], rules, errors),
                Preview::Pending
            )
        {
            keys.push(plan.operation[index].permission.key.clone());
        }
        index += 1;
    }
    keys
}

fn rpc_short(rpc: &Text) -> Text {
    let bytes = rpc.as_bytes();
    let mut index = 0;
    let mut start = 0;
    while index < bytes.len() {
        if bytes[index] == b'/' {
            start = index + 1;
        }
        index += 1;
    }
    let mut index = start;
    let mut tail = Vec::new();
    while index < bytes.len() {
        tail.push(bytes[index]);
        index += 1;
    }
    match Text::parse(&tail) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn contains_rpc(method: &Method, values: &[Text]) -> bool {
    if contains(values, &method.rpc) {
        return true;
    }
    contains(values, &rpc_short(&method.rpc))
}

fn is_batch(method: &Method, plan: &request::Plan) -> bool {
    !plan.items.is_empty() || method.batch.is_some()
}

fn is_partial(method: &Method, plan: &request::Plan) -> bool {
    if !plan.partial {
        return false;
    }
    match &method.batch {
        Some(batch) => !matches!(batch.partial, crate::descriptor::PartialSuccess::Never),
        None => false,
    }
}

/// An atomic refusal names the batch's parent as supplied, never an item.
fn batch_denial(domain: &Text, plan: &request::Plan, key: &Text) -> Status {
    match &plan.parent {
        Some(check) => Status::denied(domain, key, &check.supplied),
        None => Status::denied(domain, key, &Text::from("")),
    }
}

/// Whether a binding can only name the service root or a child of it.
fn binds_at_root(binding: &Binding) -> bool {
    for pattern in binding.patterns.iter() {
        let at_root = match binding.target {
            Target::Root => true,
            Target::Parent(_) => pattern.atoms.is_empty(),
            Target::Resource(_) | Target::ParentOf(_) => pattern.parent().atoms.is_empty(),
        };
        if !at_root {
            return false;
        }
    }
    true
}

/// Whether the caller's grants settle `key` one way for every candidate,
/// whatever private rules exist.
fn holds_everywhere(
    rules: &[Rule],
    boundaries: &[Boundary],
    key: &Text,
    candidates: &[Pattern],
) -> bool {
    for range in candidates {
        if !universal(rules, key, range) || policy::private_below(boundaries, key, range) {
            return false;
        }
    }
    !candidates.is_empty()
}

fn denied_everywhere(
    rules: &[Rule],
    key: &Text,
    candidates: &[Pattern],
    errors: ErrorPolicy,
) -> bool {
    for range in candidates {
        if !campaign_forbid_covers(rules, key, range, errors) {
            return false;
        }
    }
    !candidates.is_empty()
}

/// Whether a served read observes every name a range matches, so that the
/// absence of one tells the caller nothing new (§4.3).
fn observes_range(
    method: &Method,
    range: &Pattern,
    rules: &[Rule],
    boundaries: &[Boundary],
) -> bool {
    let mut proved = false;
    for requirement in method.requirements.iter() {
        if requirement.condition.is_some() {
            continue;
        }
        let key = &requirement.permission.key;
        let site = match &requirement.binding.target {
            Target::Root => Pattern { atoms: Vec::new() },
            Target::Resource(_) => range.clone(),
            Target::Parent(_) | Target::ParentOf(_) => range.parent(),
        };
        if !binds_range(&requirement.binding, &site)
            || !universal(rules, key, &site)
            || policy::private_below(boundaries, key, &site)
        {
            return false;
        }
        proved = true;
    }
    proved
}

fn binds_range(binding: &Binding, site: &Pattern) -> bool {
    for pattern in binding.target_patterns().iter() {
        if pattern.overlaps(site) {
            return true;
        }
    }
    binding.target.is_root()
}

/// Whether every item the method could take has the service root as its
/// parent: it is root-bound or names a top-level resource.
fn items_at_root(method: &Method) -> bool {
    if let Some(address) = &method.address {
        return address.binding.per_item && binds_at_root(&address.binding);
    }
    let mut seen = false;
    for requirement in method.requirements.iter() {
        if requirement.binding.per_item {
            if !binds_at_root(&requirement.binding) {
                return false;
            }
            seen = true;
        }
    }
    seen
}

/// Where a batch's items all live: its parent, or the service root when they
/// can live nowhere else. A malformed parent bounds nothing.
fn batch_region(method: &Method, plan: &request::Plan) -> Option<Pattern> {
    match &plan.parent {
        Some(check) => match &check.address {
            Address::Concrete(name) => Some(Pattern::exactly(name)),
            Address::Wildcard(pattern) => Some(pattern.clone()),
            Address::Missing(_) | Address::Unbound => None,
        },
        None if items_at_root(method) => Some(Pattern { atoms: Vec::new() }),
        None => None,
    }
}

/// Whether a key holds at the region and at everything below it, whatever
/// private rules the deployment permits there.
fn holds_below(rules: &[Rule], boundaries: &[Boundary], key: &Text, region: &Pattern) -> bool {
    for rule in rules {
        if rule.effect == policy::Effect::Forbid
            && rule.selects(key)
            && scopes_touch(region, &rule.scope)
        {
            return false;
        }
    }
    universal(rules, key, region) && !policy::private_below(boundaries, key, region)
}

/// An item that cannot be bound is reported as malformed only to a caller who
/// holds every key it would require throughout the batch's region (§4.3).
fn may_report_unbindable(
    region: &Option<Pattern>,
    item: &request::Item,
    rules: &[Rule],
    boundaries: &[Boundary],
) -> bool {
    let Some(region) = region else {
        return false;
    };
    for check in item.checks.iter() {
        let key = &check.permission.key;
        let holds = if check.target.is_root() {
            universal(rules, key, &Pattern { atoms: Vec::new() })
        } else {
            holds_below(rules, boundaries, key, region)
        };
        if !holds {
            return false;
        }
    }
    !item.checks.is_empty() || item.address.is_some()
}

fn item_target(item: &request::Item) -> Option<Name> {
    if let Some(Address::Concrete(name)) = &item.address {
        return Some(name.clone());
    }
    for check in item.checks.iter() {
        if let Address::Concrete(name) = &check.address {
            return Some(name.clone());
        }
    }
    None
}

fn item_effect(method: &Method, item: &request::Item) -> Option<Effect> {
    let Some(target) = item_target(item) else {
        return None;
    };
    match read_kind(method) {
        ReadKind::Read => Some(Effect::Read(target)),
        ReadKind::Write => Some(Effect::Write(target)),
        ReadKind::Delete => Some(Effect::Delete(target)),
        ReadKind::List => Some(Effect::List(target)),
        ReadKind::OpenStream => None,
    }
}

fn item_unbound(item: &request::Item) -> bool {
    if item.is_unnamed() {
        return true;
    }
    for check in item.checks.iter() {
        if matches!(check.address, Address::Unbound) {
            return true;
        }
    }
    false
}

/// Why an item is denied on the targets it binds, as its singular method
/// would report it. Nothing resolves an item's open predicate later.
fn item_denial(
    method: &Method,
    item: &request::Item,
    caller: &Caller,
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
    domain: &Text,
) -> Option<Status> {
    if let Some(status) = first_credential_denial(&item.checks, caller, domain) {
        return Some(status);
    }
    if let Some(status) =
        first_bound_denial(method, &item.checks, rules, boundaries, errors, domain)
    {
        return Some(status);
    }
    match pending_index(method, &item.checks, rules, errors) {
        Some(open) => Some(check_denial(domain, &item.checks[open])),
        None => None,
    }
}

/// The status of one item, in the order of §4.3: authorization of what it
/// binds, then whether it binds at all, then its validity.
fn item_status(
    catalog: &Catalog,
    method: &Method,
    region: &Option<Pattern>,
    item: &request::Item,
    caller: &Caller,
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
    domain: &Text,
    key: &Text,
) -> Option<Status> {
    if has_missing(&item.checks) {
        if let Some(status) = first_credential_denial(&item.checks, caller, domain) {
            return Some(status);
        }
        if let Some(status) = miss_denial(
            catalog,
            method,
            &item.checks,
            rules,
            boundaries,
            errors,
            domain,
        ) {
            return Some(status);
        }
        return Some(Status::not_found(domain));
    }
    if let Some(status) = item_denial(method, item, caller, rules, boundaries, errors, domain) {
        return Some(status);
    }
    if item_unbound(item) {
        if may_report_unbindable(region, item, rules, boundaries) {
            return Some(Status::invalid_argument(domain));
        }
        for check in item.checks.iter() {
            if matches!(check.address, Address::Unbound) {
                return Some(check_denial(domain, check));
            }
        }
        return Some(Status::denied(domain, key, &Text::from("")));
    }
    if item.invalid {
        return Some(Status::invalid_argument(domain));
    }
    None
}

/// Every item must pass. A denial anywhere outranks a malformed item, and
/// neither says which item it was.
fn atomic_batch_outcome(
    method: &Method,
    statuses: &[Option<Status>],
    plan: &request::Plan,
    domain: &Text,
    key: &Text,
) -> Result<Outcome, Status> {
    let mut malformed = plan.invalid;
    let mut missing = false;
    let mut index = 0;
    while index < statuses.len() {
        if let Some(status) = &statuses[index] {
            match status.code {
                Code::PermissionDenied => return Err(batch_denial(domain, plan, key)),
                Code::NotFound => missing = true,
                _ => malformed = true,
            }
        }
        index += 1;
    }
    if malformed {
        return Err(Status::invalid_argument(domain));
    }
    if missing {
        return Err(Status::not_found(domain));
    }
    Ok(Outcome {
        effects: batch_effects(method, &plan.items),
        failed_requests: Vec::new(),
    })
}

fn batch_effects(method: &Method, items: &[request::Item]) -> Vec<Effect> {
    let mut effects = Vec::new();
    for item in items.iter() {
        if let Some(effect) = item_effect(method, item) {
            effects.push(effect);
        }
    }
    effects
}

/// Each failure is reported at its request index.
fn partial_batch_outcome(
    method: &Method,
    statuses: &[Option<Status>],
    plan: &request::Plan,
    domain: &Text,
) -> Result<Outcome, Status> {
    let mut effects = Vec::new();
    let mut failed = Vec::new();
    let mut index = 0;
    while index < statuses.len() {
        match &statuses[index] {
            Some(status) => failed.push((index, status.clone())),
            None => {
                if let Some(effect) = item_effect(method, &plan.items[index]) {
                    effects.push(effect);
                }
            }
        }
        index += 1;
    }
    if failed.len() == plan.items.len() {
        return Err(Status::aborted(domain));
    }
    if plan.invalid {
        return Err(Status::invalid_argument(domain));
    }
    Ok(Outcome {
        effects,
        failed_requests: failed,
    })
}

/// The batch steps of §4.3.
fn authorize_batch(
    catalog: &Catalog,
    method: &Method,
    plan: &request::Plan,
    caller: &Caller,
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
    handlers: &Handlers,
    domain: &Text,
) -> Result<Proceed, Status> {
    let key = method_key(method);
    if let Some(status) = first_credential_denial(&plan.operation, caller, domain) {
        return Err(status);
    }
    if let Some(status) =
        first_static_denial(method, &plan.operation, rules, boundaries, errors, domain)
    {
        return Err(status);
    }
    if pending_index(method, &plan.operation, rules, errors).is_some() {
        return Err(batch_denial(domain, plan, &key));
    }
    let partial = is_partial(method, plan);
    if partial && !contains_rpc(method, &handlers.partial_batches) {
        return Err(batch_denial(domain, plan, &key));
    }
    let region = batch_region(method, plan);
    if plan.items.is_empty() {
        let disclose = match &plan.blank {
            Some(blank) => may_report_unbindable(&region, blank, rules, boundaries),
            None => false,
        };
        if disclose {
            return Err(Status::invalid_argument(domain));
        }
        return Err(batch_denial(domain, plan, &key));
    }
    let mut statuses = Vec::new();
    for item in plan.items.iter() {
        statuses.push(item_status(
            catalog, method, &region, item, caller, rules, boundaries, errors, domain, &key,
        ));
    }
    let mut obligations = Vec::new();
    let outcome = if partial {
        obligations.push(Obligation::PartialBatch);
        partial_batch_outcome(method, &statuses, plan, domain)?
    } else {
        atomic_batch_outcome(method, &statuses, plan, domain, &key)?
    };
    Ok(Proceed {
        obligations,
        next: Step::Complete(outcome),
    })
}

fn wildcard_get(method: &Method) -> bool {
    for requirement in method.requirements.iter() {
        if matches!(requirement.binding.target, Target::Resource(_))
            && !requirement.binding.wildcard_variables.is_empty()
        {
            return true;
        }
    }
    false
}

impl Server {
    /// Simple deployment: one current policy and additive, error-free grants.
    pub fn new(catalog: Catalog, policy: Policy) -> Result<Self, PolicyError> {
        Self::register(
            catalog,
            policy,
            Projection::Direct,
            Handlers::none(),
            ErrorPolicy::FailClosed,
        )
    }

    pub fn register(
        catalog: Catalog,
        policy: Policy,
        projection: Projection,
        handlers: Handlers,
        errors: ErrorPolicy,
    ) -> Result<Self, PolicyError> {
        if let Err(error) = policy::validate(&catalog, &policy, &projection) {
            return Err(error);
        }
        for method in catalog.methods() {
            if let Disposition::HandlerPolicy(name) = &method.disposition {
                if !contains(&handlers.policies, name) {
                    return Err(PolicyError::MissingHandler);
                }
            }
        }
        Ok(Self {
            catalog,
            policy,
            projection,
            handlers,
            errors,
        })
    }

    pub fn register_with_handlers(
        catalog: Catalog,
        policy: Policy,
        projection: Projection,
        handlers: Handlers,
        errors: ErrorPolicy,
    ) -> Result<Self, PolicyError> {
        let server = match Self::register(catalog, policy, projection, handlers, errors) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        if let Err(error) = server.deployable() {
            return Err(error);
        }
        Ok(server)
    }

    fn deployable(&self) -> Result<(), PolicyError> {
        for method in self.catalog.methods() {
            if matches!(method.disposition, Disposition::Undeclared) {
                return Err(PolicyError::MissingHandler);
            }
            if method.item_filter.is_some() && !contains_rpc(method, &self.handlers.item_filters) {
                return Err(PolicyError::MissingHandler);
            }
            if let Some(batch) = &method.batch {
                if !matches!(batch.partial, crate::descriptor::PartialSuccess::Never)
                    && !contains_rpc(method, &self.handlers.partial_batches)
                {
                    return Err(PolicyError::MissingHandler);
                }
            }
            if wildcard_get(method) && !contains_rpc(method, &self.handlers.wildcard_gets) {
                return Err(PolicyError::MissingHandler);
            }
        }
        Ok(())
    }

    /// Where private rules may sit. Direct deployments cannot hold any.
    fn boundaries(&self) -> &[Boundary] {
        match self.projection {
            Projection::Direct => &[],
            Projection::Indexed { .. } => &self.policy.boundaries,
        }
    }

    pub fn catalog(&self) -> &Catalog {
        &self.catalog
    }

    /// Project coherent permission contexts from policy alone (§§3.5–3.8).
    pub fn query_permission_contexts(
        &self,
        caller: &Caller,
        query: &crate::context::Query,
        snapshot: &crate::context::Snapshot,
        aliases: &[Alias],
    ) -> Result<crate::context::Response, crate::context::ContextError> {
        let Ok(rules) =
            policy::effective_grants(&self.catalog, &self.policy, caller, &self.projection)
        else {
            // A bad query is the caller's error even while the server is at fault.
            crate::context::validate_query(&self.catalog, query, aliases)?;
            return Err(crate::context::ContextError::Fault);
        };
        let etag = self.catalog.etag();
        crate::context::project(
            &self.catalog,
            &rules,
            query,
            snapshot,
            &etag,
            &caller.subject_context,
            aliases,
            &self.projection,
            self.boundaries(),
        )
    }

    /// The status of a request whose indirect name resolved to nothing.
    fn zero_match(
        &self,
        method: &Method,
        plan: &request::Plan,
        rules: &[Rule],
        domain: &Text,
    ) -> Result<Proceed, Status> {
        if let Some(status) = miss_denial(
            &self.catalog,
            method,
            &plan.operation,
            rules,
            self.boundaries(),
            self.errors,
            domain,
        ) {
            return Err(status);
        }
        if method.item_filter.is_some() {
            return Err(check_denial(domain, &plan.operation[0]));
        }
        if plan.allow_missing && read_kind(method) == ReadKind::Delete {
            return Ok(complete(Vec::new(), Effect::NoChange));
        }
        Err(Status::not_found(domain))
    }

    fn may_report_missing(&self, rules: &[Rule], check: &Check, target: &Name) -> bool {
        for method in self.catalog.methods() {
            if let Some(address) = &method.address {
                if address.operation == Standard::List
                    && address.resource_type == check.permission.resource_type
                    && can_disclose(rules, method, target, self.errors)
                {
                    return true;
                }
            }
        }
        false
    }

    /// `revision` is the host's coherent snapshot of policy and application
    /// data. No row observation can be supplied before a returned read demand.
    pub fn authorize(
        &self,
        caller: &Caller,
        call: &Call,
        revision: &str,
    ) -> Result<Proceed, Status> {
        self.authorize_with_aliases(caller, call, revision, &[])
    }

    /// Authorize with host-supplied symbolic-alias resolutions (§3.4). Aliases
    /// are resolved before policy evaluation and keying while denials echo
    /// the supplied spelling. Malformed canonical resolutions fail closed.
    pub fn authorize_with_aliases(
        &self,
        caller: &Caller,
        call: &Call,
        revision: &str,
        aliases: &[Alias],
    ) -> Result<Proceed, Status> {
        let domain = match &self.catalog.service {
            Some(service) => service.clone(),
            None => Text::from(""),
        };
        if !alias::valid_for_catalog(&self.catalog, aliases) {
            return Err(Status::fault(&domain));
        }
        let empty = Text::from("");
        let Some(method) = self.catalog.lookup(call.rpc.as_bytes()) else {
            return Err(Status::denied(&domain, &empty, &empty));
        };
        match &method.disposition {
            Disposition::Unimplemented => return Err(Status::unimplemented(&domain)),
            Disposition::Undeclared => return Err(Status::denied(&domain, &empty, &empty)),
            Disposition::HandlerPolicy(name) => {
                if !contains(&self.handlers.policies, name) {
                    return Err(Status::denied(&domain, &empty, &empty));
                }
                let mut obligations = Vec::new();
                obligations.push(Obligation::HandlerPolicy(name.clone()));
                return Ok(Proceed {
                    obligations,
                    next: Step::Complete(Outcome::one(Effect::NoChange)),
                });
            }
            Disposition::Requirements => {}
        }
        let key = method_key(method);
        if method.requirements.is_empty() {
            return Err(Status::denied(&domain, &key, &empty));
        }
        #[allow(clippy::needless_as_bytes)]
        if revision.as_bytes().is_empty() {
            return Err(Status::fault(&domain));
        }
        let Ok(rules) =
            policy::effective_grants(&self.catalog, &self.policy, caller, &self.projection)
        else {
            return Err(Status::fault(&domain));
        };
        let Ok(plan) =
            request::bind_with_aliases(&self.catalog.schema, method, &call.body, aliases)
        else {
            return Err(Status::denied(&domain, &key, &empty));
        };
        if is_batch(method, &plan) {
            return authorize_batch(
                &self.catalog,
                method,
                &plan,
                caller,
                &rules,
                self.boundaries(),
                self.errors,
                &self.handlers,
                &domain,
            );
        }
        if plan.operation.is_empty() {
            return Err(Status::denied(&domain, &key, &empty));
        }
        if method.item_filter.is_some() && !contains_rpc(method, &self.handlers.item_filters) {
            return Err(check_denial(&domain, &plan.operation[0]));
        }
        if let Some(status) = first_credential_denial(&plan.operation, caller, &domain) {
            return Err(status);
        }
        if has_missing(&plan.operation) {
            return self.zero_match(method, &plan, &rules, &domain);
        }
        if let Some(status) = first_static_denial(
            method,
            &plan.operation,
            &rules,
            self.boundaries(),
            self.errors,
            &domain,
        ) {
            return Err(status);
        }
        let Some(chosen) = pending_index(method, &plan.operation, &rules, self.errors) else {
            return self.authorize_settled(method, &plan, rules, caller, revision, &domain);
        };
        let check = &plan.operation[chosen];
        if let Address::Wildcard(pattern) = &check.address {
            // A wildcard has no single row to read, so nothing could settle a
            // second open requirement, and its obligation would be lost.
            if let Some(open) =
                pending_index_after(method, &plan.operation, chosen + 1, &rules, self.errors)
            {
                return Err(check_denial(&domain, &plan.operation[open]));
            }
            return self.authorize_pending_wildcard(method, check, chosen, pattern, &domain);
        }
        if !all_pending_share_target(method, &plan, chosen, &rules, self.errors) {
            return Err(check_denial(&domain, check));
        }
        let target = match &check.address {
            Address::Concrete(name) => name.clone(),
            _ => return Err(check_denial(&domain, check)),
        };
        let extra = extra_pending_keys(method, &plan, chosen, &rules, self.errors);
        let denial = check_denial(&domain, check);
        let disclose_missing = self.may_report_missing(&rules, check, &target);
        let mut read = Read {
            revision: Text::from(revision),
            subject: caller.subject_context.clone(),
            name: target.clone(),
            effect: acted_on(&plan, &target),
            settled: false,
            rules,
            errors: self.errors,
            key: check.permission.key.clone(),
            denial,
            opaque: reports_update_only(&plan, check),
            predicates: Vec::new(),
            evaluations: Vec::new(),
            disclose_missing,
            kind: pending_kind(method),
            allow_missing: plan.allow_missing,
            validate_only: plan.validate_only,
            invalid: is_malformed(&plan),
            extra_keys: extra,
        };
        let mut obligations = Vec::new();
        if !read.require_facts(&self.handlers) {
            return Err(read.denial);
        }
        obligations.push(Obligation::Predicate {
            key: check.permission.key.clone(),
            target,
        });
        maybe_push_item_filter(&mut obligations, &method.item_filter);
        Ok(Proceed {
            obligations,
            next: Step::Read(read),
        })
    }

    fn authorize_pending_wildcard(
        &self,
        method: &Method,
        check: &Check,
        chosen: usize,
        pattern: &Pattern,
        domain: &Text,
    ) -> Result<Proceed, Status> {
        if search_filter_check(method, check) && chosen == 0 {
            let mut obligations = Vec::new();
            obligations.push(Obligation::FilterParents {
                key: check.permission.key.clone(),
                candidates: pattern.clone(),
            });
            maybe_push_item_filter(&mut obligations, &method.item_filter);
            return Ok(Proceed {
                obligations,
                next: Step::Complete(Outcome::one(Effect::ListRange(pattern.clone()))),
            });
        }
        if check.target.is_resource() {
            if !contains_rpc(method, &self.handlers.wildcard_gets) {
                return Err(check_denial(domain, check));
            }
            let mut obligations = Vec::new();
            obligations.push(Obligation::Resolve {
                key: check.permission.key.clone(),
                candidates: pattern.clone(),
            });
            return Ok(Proceed {
                obligations,
                next: Step::Complete(Outcome::one(Effect::NoChange)),
            });
        }
        Err(check_denial(domain, check))
    }

    /// Every requirement holds. What remains is the handler's filter, and the
    /// row itself where the method acts on one.
    fn authorize_settled(
        &self,
        method: &Method,
        plan: &request::Plan,
        rules: Vec<Rule>,
        caller: &Caller,
        revision: &str,
        domain: &Text,
    ) -> Result<Proceed, Status> {
        let mut obligations = Vec::new();
        maybe_push_item_filter(&mut obligations, &method.item_filter);
        if method.server_streaming {
            return Ok(complete(obligations, Effect::OpenStream));
        }
        // The caller holds the key at every match, so the range needs no row.
        if let Some(range) = first_range(&plan.operation) {
            return Ok(complete(obligations, Effect::ListRange(range)));
        }
        if method.item_filter.is_some() {
            return Ok(complete(obligations, Effect::NoChange));
        }
        let source = &plan.operation[0];
        let address = match &plan.target {
            Some(address) => address,
            None => &source.address,
        };
        // A name no permission depends on is still validated, after them all.
        let Address::Concrete(target) = address else {
            return Err(Status::invalid_argument(domain));
        };
        let kind = read_kind(method);
        if kind == ReadKind::List {
            return Ok(complete(obligations, Effect::List(target.clone())));
        }
        Ok(Proceed {
            obligations,
            next: Step::Read(Read {
                revision: Text::from(revision),
                subject: caller.subject_context.clone(),
                name: target.clone(),
                effect: target.clone(),
                settled: true,
                rules,
                errors: self.errors,
                key: source.permission.key.clone(),
                denial: check_denial(domain, source),
                opaque: source.reported != source.permission.key,
                predicates: Vec::new(),
                evaluations: Vec::new(),
                disclose_missing: true,
                kind,
                allow_missing: plan.allow_missing,
                validate_only: plan.validate_only,
                invalid: plan.invalid,
                extra_keys: Vec::new(),
            }),
        })
    }
}

/// Whether a served Get or List observes every candidate of one range.
fn range_observable(
    catalog: &Catalog,
    range: &Pattern,
    rules: &[Rule],
    boundaries: &[Boundary],
) -> bool {
    for method in catalog.methods() {
        if (method.is_standard(Standard::Get) || method.is_standard(Standard::List))
            && reads_range(catalog, method, range)
            && observes_range(method, range, rules, boundaries)
        {
            return true;
        }
    }
    false
}

fn all_observable(
    catalog: &Catalog,
    ranges: &[Pattern],
    rules: &[Rule],
    boundaries: &[Boundary],
) -> bool {
    for range in ranges {
        if !range.atoms.is_empty() && !range_observable(catalog, range, rules, boundaries) {
            return false;
        }
    }
    !ranges.is_empty()
}

/// Whether one check leaves the caller free to learn that an indirect name
/// resolved to nothing (§4.3).
fn discloses_miss(
    catalog: &Catalog,
    method: &Method,
    check: &Check,
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
) -> bool {
    let key = &check.permission.key;
    let Address::Missing(ranges) = &check.address else {
        if is_withheld(method, check, boundaries) {
            return false;
        }
        return matches!(
            method_check_preview(method, check, rules, errors),
            Preview::Allowed
        );
    };
    if denied_everywhere(rules, key, ranges, errors) {
        return false;
    }
    if holds_everywhere(rules, boundaries, key, ranges) {
        return true;
    }
    all_observable(catalog, ranges, rules, boundaries)
}

/// The first check that forbids reporting the miss, if any does.
fn miss_denial(
    catalog: &Catalog,
    method: &Method,
    checks: &[Check],
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
    domain: &Text,
) -> Option<Status> {
    for check in checks {
        if !discloses_miss(catalog, method, check, rules, boundaries, errors) {
            return Some(check_denial(domain, check));
        }
    }
    None
}

fn has_missing(checks: &[Check]) -> bool {
    for check in checks {
        if let Address::Missing(_) = &check.address {
            return true;
        }
    }
    false
}

/// Whether a Get or List returns resources this range could name.
fn reads_range(catalog: &Catalog, method: &Method, range: &Pattern) -> bool {
    let Some(address) = &method.address else {
        return false;
    };
    for resource in catalog.resources.iter() {
        if resource.resource_type == address.resource_type {
            return overlaps_any(&resource.patterns, range);
        }
    }
    false
}

fn overlaps_any(patterns: &[Pattern], range: &Pattern) -> bool {
    for pattern in patterns {
        if pattern.overlaps(range) {
            return true;
        }
    }
    false
}

/// What a singular method acts on, when a requirement on another request
/// field is the one that needs `row`.
fn acted_on(plan: &request::Plan, row: &Name) -> Name {
    match &plan.target {
        Some(Address::Concrete(name)) => name.clone(),
        _ => row.clone(),
    }
}

/// An upsert through an indirect name names its update in every refusal.
fn reports_update_only(plan: &request::Plan, check: &Check) -> bool {
    if plan.allow_missing {
        return check.indirect;
    }
    false
}

fn pending_kind(method: &Method) -> ReadKind {
    if method.server_streaming {
        return ReadKind::OpenStream;
    }
    read_kind(method)
}

/// Whether the request is refused once every permission holds.
fn is_malformed(plan: &request::Plan) -> bool {
    if plan.invalid {
        return true;
    }
    match &plan.target {
        Some(Address::Unbound) => true,
        _ => false,
    }
}

fn complete(obligations: Vec<Obligation>, effect: Effect) -> Proceed {
    Proceed {
        obligations,
        next: Step::Complete(Outcome::one(effect)),
    }
}

fn maybe_push_item_filter(
    obligations: &mut Vec<Obligation>,
    filter: &Option<crate::descriptor::Permission>,
) {
    if let Some(perm) = filter {
        obligations.push(Obligation::FilterItems {
            key: perm.key.clone(),
        });
    }
}

fn has_delete_requirement(requirements: &[crate::descriptor::Requirement]) -> bool {
    let mut i = 0;
    while i < requirements.len() {
        if requirements[i].permission.class == crate::descriptor::AccessClass::Delete {
            return true;
        }
        i += 1;
    }
    false
}

fn has_write_requirement(requirements: &[crate::descriptor::Requirement]) -> bool {
    let mut i = 0;
    while i < requirements.len() {
        let class = requirements[i].permission.class;
        if class == crate::descriptor::AccessClass::Create
            || class == crate::descriptor::AccessClass::Update
            || class == crate::descriptor::AccessClass::Admin
            || class == crate::descriptor::AccessClass::Execute
        {
            return true;
        }
        i += 1;
    }
    false
}

fn custom_read_kind(method: &Method) -> ReadKind {
    if method.server_streaming {
        return ReadKind::OpenStream;
    }
    if has_delete_requirement(&method.requirements) {
        return ReadKind::Delete;
    }
    if has_write_requirement(&method.requirements) {
        return ReadKind::Write;
    }
    ReadKind::Read
}

fn read_kind(method: &Method) -> ReadKind {
    match &method.address {
        Some(address) => read_kind_for(address.operation),
        None => custom_read_kind(method),
    }
}

fn read_kind_for(operation: Standard) -> ReadKind {
    match operation {
        Standard::Get | Standard::BatchGet => ReadKind::Read,
        Standard::Create | Standard::Update | Standard::BatchCreate | Standard::BatchUpdate => {
            ReadKind::Write
        }
        Standard::Delete | Standard::BatchDelete => ReadKind::Delete,
        Standard::List => ReadKind::List,
    }
}

fn first_range(checks: &[Check]) -> Option<Pattern> {
    for check in checks {
        if let Address::Wildcard(range) = &check.address {
            return Some(range.clone());
        }
    }
    None
}

fn rule_selects_any(rule: &Rule, keys: &[Text]) -> bool {
    for key in keys.iter() {
        if rule.selects(key) {
            return true;
        }
    }
    false
}

fn collect_keys(key: &Text, extra_keys: &[Text]) -> Vec<Text> {
    let mut keys = Vec::new();
    keys.push(key.clone());
    for extra in extra_keys.iter() {
        if !contains(&keys, extra) {
            keys.push(extra.clone());
        }
    }
    keys
}

impl Read {
    fn require_facts(&mut self, handlers: &Handlers) -> bool {
        let keys = collect_keys(&self.key, &self.extra_keys);
        for rule in self.rules.iter() {
            if !rule.scope.covers(&self.name) || !rule_selects_any(rule, &keys) {
                continue;
            }
            if let Some(predicate) = &rule.predicate {
                if !contains(&handlers.predicates, predicate) {
                    return false;
                }
                if !contains(&self.predicates, predicate) {
                    self.predicates.push(predicate.clone());
                }
            }
            if rule.may_error {
                self.evaluations.push(Evaluation {
                    source: rule.source,
                    scope: rule.scope.clone(),
                    predicate: rule.predicate.clone(),
                    effect: rule.effect,
                });
            }
        }
        true
    }
}
