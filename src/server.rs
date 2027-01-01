//! Registration, the interceptor and the handler boundary (§§4.2–4.4).
//! Client snapshots never enter this module.

use crate::alias;
use crate::context::{self, ContextError, Projection, Query, Response, Snapshot};
use crate::descriptor::{AccessClass, Binding, Catalog, Disposition, Method, Standard, Target};
use crate::domain::in_domain;
use crate::policy::{
    self, Alert, Ceiling, ErrorPolicy, Evaluation, Facts, Grant, PolicyError, Preview, Rule,
    ScopedCeiling,
};
use crate::policy::{Boundary, Policy};
use crate::request::{self, Address, Call, Check};
use crate::{Name, Pattern};
use alloc::string::String;
use alloc::vec::Vec;

pub mod cache;
mod digest;
mod etag;
mod manifest;
pub use etag::descriptor_etag;

/// Verified by the host, never decoded from an application request.
pub struct CallerIdentity<'a> {
    /// Principal against which direct and group assignments are resolved.
    pub subject: &'a str,
    /// Opaque identifier for the principal, session, delegation and consent.
    pub subject_context_id: &'a str,
}

/// How an authenticated mapping relates to the subject's stored assignments.
pub enum ResolvedGrants {
    /// Only the supplied grants. Role definitions and site limits still apply.
    Replace(Vec<Grant>),
    /// Include stored assignments as well.
    Supplement(Vec<Grant>),
}

impl Caller {
    /// Start with stored assignments and no delegation ceiling.
    pub fn new(identity: CallerIdentity<'_>) -> Result<Self, PolicyError> {
        if identity.subject.is_empty() || identity.subject_context_id.is_empty() {
            return Err(PolicyError::InvalidSubject);
        }
        Ok(Self {
            principal: String::from(identity.subject),
            subject_context: String::from(identity.subject_context_id),
            credential: Ceiling::Unrestricted,
            sites: Vec::new(),
            grants: ResolvedGrants::Supplement(Vec::new()),
        })
    }

    /// Apply independent credential consent before site ceilings.
    #[must_use]
    pub fn with_ceiling(mut self, ceiling: Ceiling) -> Self {
        self.credential = ceiling;
        self
    }

    /// Apply what limits this session at certain scopes, such as the plan of a
    /// tenant, as if the policy stored it too (§3.3). An invalid one, or one
    /// below a permit that it would take a key from, fails every call. Which
    /// scopes the caller can name still depends on the policy alone (§3.6).
    #[must_use]
    pub fn with_scoped_ceilings(mut self, ceilings: Vec<ScopedCeiling>) -> Self {
        self.sites = ceilings;
        self
    }

    /// Supply scoped grants derived by the host from verified claims.
    #[must_use]
    pub fn with_grants(mut self, grants: ResolvedGrants) -> Self {
        self.grants = grants;
        self
    }
}

/// Authenticated input, supplied on each call. `subject_context` identifies
/// the principal, session, delegation and credential ceiling together.
pub struct Caller {
    principal: String,
    subject_context: String,
    credential: Ceiling,
    sites: Vec<ScopedCeiling>,
    grants: ResolvedGrants,
}

pub struct Handlers {
    /// RPCs without declarations that the deployment protects itself.
    pub deployment: Vec<String>,
    pub policies: Vec<String>,
    pub item_filters: Vec<String>,
    pub wildcard_gets: Vec<String>,
    pub partial_batches: Vec<String>,
    pub predicates: Vec<String>,
}

impl Handlers {
    pub fn none() -> Self {
        Self {
            deployment: Vec::new(),
            policies: Vec::new(),
            item_filters: Vec::new(),
            wildcard_gets: Vec::new(),
            partial_batches: Vec::new(),
            predicates: Vec::new(),
        }
    }
}

pub struct Server {
    descriptor_etag: String,
    domain: String,
    store: crate::store::Store,
    handlers: Handlers,
    errors: ErrorPolicy,
}

/// One immutable, checked authority for this caller and transaction.
/// It cannot outlive the server's current policy revision.
#[must_use = "route operator alerts even when no protected operation follows"]
pub struct Pin<'a> {
    server: &'a Server,
    authority: Authority,
}

struct Authority {
    rules: Vec<Rule>,
    alerts: Vec<Alert>,
    subject: String,
    principal: String,
    credential: Ceiling,
    /// What the session adds to the policy. See [`cache`].
    session: String,
    revision: String,
}

mod point;
pub use point::{Demand, Point, PointRead, ReadCheck, ServedRead};
mod flow;
mod named;
pub use named::{NamedCall, PolicyOutcome, ReportSpelling};
mod verdict;
pub use flow::{Evidence, Pending, Ready, Step};

/// A context reply for the client and separate operator-only diagnostics.
/// Only the response goes through the wire codecs.
#[must_use = "forward the response to the client and alerts to the operator"]
pub struct QueryOutput {
    response: Response,
    alerts: Vec<Alert>,
    /// What its proofs depend on. See [`cache`].
    basis: String,
    /// The contexts that were not taken from a cache.
    computed: Vec<usize>,
    proof_expiry: crate::freshness::Timestamp,
}

impl QueryOutput {
    /// The caller-visible snapshot.
    pub fn response(&self) -> &Response {
        &self.response
    }

    /// Operator-only policy diagnostics.
    pub fn alerts(&self) -> &[Alert] {
        &self.alerts
    }

    /// Split the wire reply and the confidential diagnostics without copies.
    pub fn into_parts(self) -> (Response, Vec<Alert>) {
        (self.response, self.alerts)
    }
}

/// A failed context query. Never attach the alerts to an RPC status.
pub struct QueryError {
    /// Why this snapshot could not be served.
    pub kind: ContextError,
    /// Confidential policy diagnostics encountered before the failure.
    pub alerts: Vec<Alert>,
}

impl core::fmt::Debug for QueryError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.kind.fmt(f)
    }
}

impl core::fmt::Display for QueryError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.kind, f)
    }
}

impl core::error::Error for QueryError {}

pub use crate::alias::{Alias, Visibility};

pub struct Observation {
    pub name: Name,
    pub revision: String,
    pub row: Presence,
}

/// A row found outside the addressed collection is not a member, even if
/// the same physical entity is visible by another path.
pub enum Presence {
    Absent,
    NonMember,
    Member(Facts),
}

/// A check that the handler must enforce at the query or commit boundary.
/// Unknown obligations must fail closed.
#[non_exhaustive]
pub enum Obligation {
    /// Read one canonical row. The engine shares it across all matching fields.
    Read(Demand),
    Resolve {
        key: String,
        candidates: Pattern,
    },
    FilterParents {
        key: String,
        candidates: Pattern,
    },
    FilterItems {
        key: String,
        patterns: Vec<Pattern>,
    },
    /// Supply the outcome of the destination lookup, including at commit.
    Destination {
        parent: Name,
        id: String,
        patterns: Vec<Pattern>,
        item: Option<usize>,
    },
    /// The operation of a batch is authorized. Look up the indirect prefixes
    /// in the names of its items at the pinned revision, and go on with
    /// [`Pin::resolve_batch`]. Until then, the checks on items in the
    /// [`request::Plan`] take every name as it is written.
    BatchAliases,
    /// Report late item failures at the original request indices.
    PartialBatch,
    HandlerPolicy(String),
    DeploymentPolicy(String),
}

/// RPC result code. All but [`Code::ServerFault`] are gRPC codes by name. The
/// permission and resource of a denial are in its [`Status`].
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
    /// The policy, the descriptors or the host's evidence is at fault, never
    /// the caller. Send it as `INTERNAL`.
    ServerFault,
}

// Only a permission denial carries per-request wire data. Other errors
// borrow their fixed diagnostics and cannot carry a permission or resource.
#[derive(Clone, PartialEq, Eq)]
enum Refusal {
    Denied {
        message: String,
        permission: String,
        resource: String,
    },
    InvalidArgument,
    NotFound,
    AlreadyExists,
    Unimplemented,
    Unavailable,
    FailedPrecondition,
    Aborted,
    ServerFault,
}

// A partial batch contains singular errors, never a tree of nested batches.
#[derive(Clone, PartialEq, Eq)]
struct ItemFailure {
    index: usize,
    domain: String,
    refusal: Refusal,
}

#[derive(Clone)]
enum Failure {
    Single(Refusal),
    AllFailed {
        message: String,
        items: Vec<ItemFailure>,
    },
}

/// A sealed RPC refusal. Forward the wire fields to the caller and
/// [`Status::alerts`] only to the operator.
///
/// No handler constructor accepts a `Code`. In particular, an application
/// cannot turn a different error into an authorization denial:
/// ```compile_fail
/// use authz::server::{Code, Status};
/// let mut status = Status::not_found("widgets.example");
/// status.code = Code::PermissionDenied;
/// ```
#[derive(Clone)]
pub struct Status {
    failure: Failure,
    domain: String,
    alerts: Vec<Alert>,
}

impl core::fmt::Debug for Status {
    // Debug logging should not inadvertently include caller-supplied names.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.code().fmt(f)
    }
}

impl core::fmt::Display for Status {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.message())
    }
}

impl core::error::Error for Status {}

impl Status {
    fn refusal(&self) -> &Refusal {
        match &self.failure {
            Failure::Single(refusal) => refusal,
            Failure::AllFailed { .. } => &Refusal::Aborted,
        }
    }

    /// The gRPC status code.
    pub fn code(&self) -> Code {
        match self.refusal() {
            Refusal::Denied { .. } => Code::PermissionDenied,
            Refusal::InvalidArgument => Code::InvalidArgument,
            Refusal::NotFound => Code::NotFound,
            Refusal::AlreadyExists => Code::AlreadyExists,
            Refusal::Unimplemented => Code::Unimplemented,
            Refusal::Unavailable => Code::Unavailable,
            Refusal::FailedPrecondition => Code::FailedPrecondition,
            Refusal::Aborted => Code::Aborted,
            Refusal::ServerFault => Code::ServerFault,
        }
    }

    /// Caller-safe message. Indirect names are never replaced with a resolution.
    pub fn message(&self) -> &str {
        if let Failure::AllFailed { message, .. } = &self.failure {
            return message;
        }
        match self.refusal() {
            Refusal::Denied { message, .. } => message,
            Refusal::InvalidArgument => "Invalid argument.",
            Refusal::NotFound => "Resource not found.",
            Refusal::AlreadyExists => "Resource already exists.",
            Refusal::Unimplemented => "Method not implemented.",
            Refusal::Unavailable => "Service unavailable.",
            Refusal::FailedPrecondition => "Failed precondition.",
            Refusal::Aborted => "Operation aborted.",
            Refusal::ServerFault => "Authorization unavailable.",
        }
    }

    /// Stable `google.rpc.ErrorInfo.reason`.
    pub fn reason(&self) -> &'static str {
        match self.refusal() {
            Refusal::Denied { .. } => "PERMISSION_DENIED",
            Refusal::InvalidArgument => "INVALID_ARGUMENT",
            Refusal::NotFound => "NOT_FOUND",
            Refusal::AlreadyExists => "ALREADY_EXISTS",
            Refusal::Unimplemented => "UNIMPLEMENTED",
            Refusal::Unavailable => "UNAVAILABLE",
            Refusal::FailedPrecondition => "FAILED_PRECONDITION",
            Refusal::Aborted => "ABORTED",
            Refusal::ServerFault => "AUTHORIZATION_ERROR",
        }
    }

    /// The value of `google.rpc.ErrorInfo.domain`. See [`Server::domain`].
    pub fn domain(&self) -> &str {
        &self.domain
    }

    /// Diagnostic permission. Empty when there is no key to report.
    pub fn permission(&self) -> &str {
        match self.refusal() {
            Refusal::Denied { permission, .. } => permission,
            _ => "",
        }
    }

    /// Supplied name or prefix, as it is in the message: escaped, and at most
    /// 1,024 bytes. Send the empty value too, so metadata keys stay stable
    /// across root and resource denials.
    pub fn resource(&self) -> &str {
        match self.refusal() {
            Refusal::Denied { resource, .. } => resource,
            _ => "",
        }
    }

    /// Confidential diagnostics, excluded from every wire field.
    pub fn alerts(&self) -> &[Alert] {
        &self.alerts
    }

    /// Compare all caller-observable fields, excluding operator diagnostics.
    pub fn wire_eq(&self, other: &Self) -> bool {
        if self.domain != other.domain {
            return false;
        }
        match (&self.failure, &other.failure) {
            (Failure::Single(a), Failure::Single(b)) => a == b,
            (
                Failure::AllFailed {
                    message: left,
                    items: a,
                },
                Failure::AllFailed {
                    message: right,
                    items: b,
                },
            ) => {
                if left != right || a.len() != b.len() {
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
            _ => false,
        }
    }

    /// The singular statuses to include in `failed_requests` alongside an
    /// all-failed operation's `ABORTED`. Empty for every other refusal.
    pub fn failed_requests(&self) -> Vec<(usize, Status)> {
        let mut failures = Vec::new();
        if let Failure::AllFailed { items, .. } = &self.failure {
            for item in items.iter() {
                failures.push((item.index, Self::error(&item.domain, item.refusal.clone())));
            }
        }
        failures
    }

    fn all_failed(domain: &str, message: &str, statuses: &[Option<Status>]) -> Self {
        let mut failures = Vec::new();
        let mut i = 0;
        while i < statuses.len() {
            if let Some(status) = &statuses[i] {
                failures.push(ItemFailure {
                    index: i,
                    domain: status.domain.clone(),
                    refusal: status.refusal().clone(),
                });
            }
            i += 1;
        }
        Self {
            failure: Failure::AllFailed {
                message: String::from(message),
                items: failures,
            },
            domain: String::from(domain),
            alerts: Vec::new(),
        }
    }

    fn error(domain: &str, refusal: Refusal) -> Self {
        Self {
            failure: Failure::Single(refusal),
            domain: String::from(domain),
            alerts: Vec::new(),
        }
    }

    fn fault(domain: &str) -> Self {
        Self::error(domain, Refusal::ServerFault)
    }

    fn denied_diagnostic(domain: &str, key: &str, resource: &str) -> Self {
        let mut message = String::from("Permission ");
        if !key.is_empty() {
            message.push_str("'");
            message.push_str(key);
            message.push_str("' ");
        }
        message.push_str("denied ");
        if resource.is_empty() {
            message.push_str("(or the resource might not exist).");
        } else {
            message.push_str("on resource '");
            message.push_str(resource);
            message.push_str("' (or it might not exist).");
        }
        Self::error(
            domain,
            Refusal::Denied {
                message,
                permission: String::from(key),
                resource: String::from(resource),
            },
        )
    }

    fn denied(domain: &str, key: &str, supplied: &str) -> Self {
        Self::denied_diagnostic(domain, key, &crate::name::diagnostic(supplied))
    }

    pub fn invalid_argument(domain: &str) -> Self {
        Self::error(domain, Refusal::InvalidArgument)
    }

    pub fn not_found(domain: &str) -> Self {
        Self::error(domain, Refusal::NotFound)
    }

    pub fn already_exists(domain: &str) -> Self {
        Self::error(domain, Refusal::AlreadyExists)
    }

    pub fn failed_precondition(domain: &str) -> Self {
        Self::error(domain, Refusal::FailedPrecondition)
    }

    pub fn aborted(domain: &str) -> Self {
        Self::error(domain, Refusal::Aborted)
    }

    pub fn unimplemented(domain: &str) -> Self {
        Self::error(domain, Refusal::Unimplemented)
    }

    pub fn unavailable(domain: &str) -> Self {
        Self::error(domain, Refusal::Unavailable)
    }
}

/// Which effect a successful membership check can release.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReadKind {
    Read,
    Write,
    Delete,
    OpenStream,
    List,
}

/// Effects permitted only by a [`Ready`] result. The host performs them.
///
/// The library asks the host about a collision before it releases a Create, or
/// the first destination of a custom method, also for each item of a batch and
/// for a stream. Any other destination has its permissions checked, but the handler
/// must check its name and answer a collision as §4.3 requires. That includes
/// one whose permission is checked on the parent of a name in the request.
///
/// The effect names the strongest change to an existing resource, and that
/// first destination. A custom method that changes more than one has the
/// permissions for each checked, and its handler knows which they are.
#[derive(Clone)]
pub enum Effect {
    NoChange,
    Read(Name),
    List(Name),
    ListRange(Pattern),
    Write(Name),
    Delete(Name),
    /// One atomic operation. Neither half grants a standalone write.
    Move {
        source: Name,
        destination: Name,
    },
    /// One atomic operation of a method with independent targets: a change to
    /// `target`, and a new resource elsewhere.
    WriteAndCreate {
        target: Name,
        created: Name,
    },
    /// The same, where the method deletes `target`.
    DeleteAndCreate {
        target: Name,
        created: Name,
    },
    OpenStream,
}

/// Whether the rules allow `key` at every name the pattern matches. A private
/// rule counts like any other; where one may sit below the pattern, the
/// caller must refuse the proof whatever this says (§3.6).
fn universal(rules: &[Rule], key: &String, pattern: &Pattern) -> bool {
    let mut permitted = false;
    for rule in rules {
        if rule.selects(key) && pattern.reaches(&rule.scope) {
            if rule.effect == policy::Effect::Forbid {
                return false;
            }
            if !rule.may_error && rule.predicate.is_none() && pattern.covered_by(&rule.scope) {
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
        if !requirement.binding.target.is_root()
            && !in_domain(&requirement.binding.target_patterns(), &site)
        {
            return false;
        }
        let view = policy::preview(rules, &requirement.permission.key, &site, errors);
        if !matches!(view, Preview::Allowed) {
            return false;
        }
    }
    checked
}

fn search_filter_check(method: &Method, check: &Check) -> bool {
    if method.item_filter.is_none()
        || method.requirements.is_empty()
        || !method.requirements[0].binding.target.is_same(&check.target)
        || method.requirements[0].permission.key != check.permission.key
    {
        return false;
    }
    if check.target.is_resource() {
        return false;
    }
    matches!(check.address, Address::Wildcard(_))
}

/// An unconditional forbid that refuses `key` at every name the pattern matches.
fn forbids_throughout(rule: &Rule, key: &String, pattern: &Pattern, errors: ErrorPolicy) -> bool {
    rule.selects(key)
        && rule.effect == policy::Effect::Forbid
        && rule.predicate.is_none()
        && (!rule.may_error || errors == ErrorPolicy::FailClosed)
        && pattern.covered_by(&rule.scope)
}

/// A disclosable forbid that settles every matching parent. A private one
/// would reveal itself by refusing up front (§4.3).
fn campaign_forbid_covers(
    rules: &[Rule],
    key: &String,
    pattern: &Pattern,
    errors: ErrorPolicy,
) -> bool {
    for rule in rules {
        if !rule.hidden && forbids_throughout(rule, key, pattern, errors) {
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
fn is_withheld(method: &Method, check: &Check, address: &Address, boundaries: &[Boundary]) -> bool {
    let Address::Wildcard(pattern) = address else {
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
    address: &Address,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Preview {
    if let Address::Wildcard(pattern) = address {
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
    match address {
        Address::Concrete(target) => policy::preview(rules, &check.permission.key, target, errors),
        _ => Preview::Refuse,
    }
}

fn check_denial(domain: &String, check: &Check) -> Status {
    // A name that was resolved is echoed whole, so that the status never
    // shows where or at what depth it resolved (§4.3).
    if !check.indirect
        && let Target::ParentOf(_) = &check.target
        && let Ok(name) = Name::parse(&check.supplied)
    {
        return Status::denied(domain, &check.reported, &name.parent().into_string());
    }
    Status::denied(domain, &check.reported, &check.supplied)
}

/// A predicate in a supplied grant may not have existed at registration.
/// Check support before scheduling a read or accepting bulk evidence.
fn supported(rules: &[Rule], key: &String, target: &Name, predicates: &[String]) -> bool {
    for rule in rules {
        if rule.scope.covers(target)
            && rule.selects(key)
            && let Some(predicate) = &rule.predicate
            && !predicates.contains(predicate)
        {
            return false;
        }
    }
    true
}

/// The first denial that the request and the policy settle before any lookup
/// (§4.3). Evaluate all reasons for each requirement together. A ceiling on a
/// later key must not displace an earlier, already certain denial. A hidden
/// target counts as not found, so nothing here depends on it.
fn first_static_denial(
    server: &Server,
    method: &Method,
    checks: &[Check],
    caller: &Authority,
    domain: &String,
    item: bool,
) -> Option<Status> {
    for check in checks {
        if matches!(check.absent(), Address::Unbound) && item {
            // The universal parent check settles unbindable batch items.
            if !caller.credential.permits(&check.permission) {
                return Some(check_denial(domain, check));
            }
            continue;
        }
        if is_denied(server, method, check, caller) {
            return Some(check_denial(domain, check));
        }
    }
    None
}

fn is_denied(server: &Server, method: &Method, check: &Check, caller: &Authority) -> bool {
    if !caller.credential.permits(&check.permission) {
        return true;
    }
    let boundaries = server.boundaries();
    let key = &check.permission.key;
    let address = check.absent();
    if let Address::Missing(ranges) = address {
        // An absence the caller may not learn of is refused later, after
        // every denial that needs no lookup.
        return denied_everywhere(&caller.rules, boundaries, key, ranges, server.errors);
    }
    if let Address::Wildcard(range) = address
        && check.target.is_resource()
        && denied_range(&caller.rules, boundaries, key, range, server.errors)
    {
        return true;
    }
    if is_withheld(method, check, address, boundaries) {
        return true;
    }
    match method_check_preview(method, check, address, &caller.rules, server.errors) {
        Preview::Refuse => true,
        Preview::Allowed => false,
        Preview::Pending => match address {
            Address::Concrete(name) => {
                !supported(&caller.rules, key, name, &server.handlers.predicates)
            }
            _ => false,
        },
    }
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
fn batch_denial(domain: &String, plan: &request::Plan, key: &String) -> Status {
    match &plan.parent {
        Some(check) => Status::denied(domain, key, &check.supplied),
        None => Status::denied(domain, key, ""),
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
    key: &String,
    candidates: &[Pattern],
) -> bool {
    for range in candidates {
        if !universal(rules, key, range) || policy::private_below(boundaries, key, range) {
            return false;
        }
    }
    !candidates.is_empty()
}

/// A disclosable covering forbid is decisive. A private one, or the absence
/// of any possible permit, is decisive only where no private rule may sit
/// below the range.
fn denied_range(
    rules: &[Rule],
    boundaries: &[Boundary],
    key: &String,
    range: &Pattern,
    errors: ErrorPolicy,
) -> bool {
    if campaign_forbid_covers(rules, key, range, errors) {
        return true;
    }
    if policy::private_below(boundaries, key, range) {
        return false;
    }
    let mut possible = false;
    for rule in rules {
        if forbids_throughout(rule, key, range, errors) {
            return true;
        }
        if rule.effect == policy::Effect::Permit && rule.selects(key) && range.reaches(&rule.scope)
        {
            possible = true;
        }
    }
    !possible
}

fn denied_everywhere(
    rules: &[Rule],
    boundaries: &[Boundary],
    key: &String,
    candidates: &[Pattern],
    errors: ErrorPolicy,
) -> bool {
    for range in candidates {
        if !denied_range(rules, boundaries, key, range, errors) {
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
        Some(check) => match check.absent() {
            Address::Concrete(name) => Some(Pattern::exactly(name)),
            Address::Wildcard(pattern) => Some(pattern.clone()),
            Address::Missing(_) | Address::Unknown | Address::Unbound => None,
        },
        None if items_at_root(method) => Some(Pattern { atoms: Vec::new() }),
        None => None,
    }
}

/// Whether a key holds at the region and at everything below it, whatever
/// private rules the deployment permits there.
fn holds_below(rules: &[Rule], boundaries: &[Boundary], key: &String, region: &Pattern) -> bool {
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
    if !item.checks.is_empty()
        && let Address::Concrete(name) = &item.checks[action_check(&item.checks)].address
    {
        return Some(name.clone());
    }
    None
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

/// The status of one item, in the order of §4.3: authorization of what it
/// binds, then whether it binds at all, then its validity.
fn item_status(
    server: &Server,
    method: &Method,
    region: &Option<Pattern>,
    item: &request::Item,
    caller: &Authority,
    domain: &String,
    key: &String,
) -> Option<Status> {
    if let Some(status) = first_static_denial(server, method, &item.checks, caller, domain, true) {
        return Some(status);
    }
    if item_unbound(item) {
        if may_report_unbindable(region, item, &caller.rules, server.boundaries()) {
            return Some(Status::invalid_argument(domain));
        }
        for check in item.checks.iter() {
            if matches!(check.address, Address::Unbound) {
                return Some(check_denial(domain, check));
            }
        }
        return Some(Status::denied(domain, key, ""));
    }
    if item_missing(method, item) {
        return Some(Status::not_found(domain));
    }
    if item.invalid {
        return Some(Status::invalid_argument(domain));
    }
    None
}

/// Whether the item fails because a name of it leads nowhere.
fn item_missing(method: &Method, item: &request::Item) -> bool {
    if item.allow_missing {
        return flow::misses_another(method, &item.checks);
    }
    flow::names_nothing(&item.address, &item.checks)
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

fn usual_domain(catalog: &Catalog) -> String {
    match &catalog.service {
        Some(name) => name.clone(),
        None => String::new(),
    }
}

impl Server {
    /// One current policy, direct additive projection, no custom handlers.
    pub fn new(catalog: Catalog, policy: Policy) -> Result<Self, PolicyError> {
        let store = crate::store::Store::new(catalog, policy, Projection::Direct)?;
        Self::register(store, Handlers::none(), ErrorPolicy::FailClosed)
    }

    /// Install a validated policy only if every static obligation is covered.
    pub fn register(
        store: crate::store::Store,
        handlers: Handlers,
        errors: ErrorPolicy,
    ) -> Result<Self, PolicyError> {
        let server = Self {
            descriptor_etag: descriptor_etag(store.catalog()),
            domain: usual_domain(store.catalog()),
            store,
            handlers,
            errors,
        };
        server.deployable()?;
        server.check_predicates(&server.store.policy)?;
        Ok(server)
    }

    /// The active policy, catalog and local publication revision.
    pub fn store(&self) -> &crate::store::Store {
        &self.store
    }

    /// Publish a complete edit. Missing predicate handlers, invalid policy
    /// and exhausted revisions all leave the active state unchanged.
    pub fn replace_policy(&mut self, policy: Policy) -> Result<u64, PolicyError> {
        self.check_predicates(&policy)?;
        self.store.replace(policy)
    }

    fn check_predicates(&self, policy: &Policy) -> Result<(), PolicyError> {
        for assignment in policy.bindings.iter() {
            if let Some(predicate) = &assignment.grant.predicate
                && !self.handlers.predicates.contains(predicate)
            {
                return Err(PolicyError::MissingHandler);
            }
        }
        Ok(())
    }

    fn deployable(&self) -> Result<(), PolicyError> {
        for method in self.store.catalog.methods() {
            if let Disposition::HandlerPolicy(name) = &method.disposition
                && !self.handlers.policies.contains(name)
            {
                return Err(PolicyError::MissingHandler);
            }
            if matches!(method.disposition, Disposition::Undeclared)
                && !self.handlers.deployment.contains(&method.rpc)
            {
                return Err(PolicyError::MissingHandler);
            }
            if method.item_filter.is_some() && !self.handlers.item_filters.contains(&method.rpc) {
                return Err(PolicyError::MissingHandler);
            }
            if let Some(batch) = &method.batch {
                if !matches!(batch.partial, crate::descriptor::PartialSuccess::Never)
                    && !self.handlers.partial_batches.contains(&method.rpc)
                {
                    return Err(PolicyError::MissingHandler);
                }
            }
            if wildcard_get(method) && !self.handlers.wildcard_gets.contains(&method.rpc) {
                return Err(PolicyError::MissingHandler);
            }
        }
        Ok(())
    }

    fn compile(&self, caller: &Caller, revision: &str) -> Result<Authority, Status> {
        let mut alerts = Vec::new();
        let result = match &caller.grants {
            ResolvedGrants::Supplement(grants) => policy::effective_grants(
                &self.store.catalog,
                &self.store.policy,
                &caller.principal,
                &caller.credential,
                &caller.sites,
                grants,
                self.store.projection.is_direct(),
                &mut alerts,
            ),
            ResolvedGrants::Replace(grants) => policy::effective_grants(
                &self.store.catalog,
                &self.store.policy.without_assignments(),
                &caller.principal,
                &caller.credential,
                &caller.sites,
                grants,
                self.store.projection.is_direct(),
                &mut alerts,
            ),
        };
        match result {
            Ok(rules) => Ok(Authority {
                rules,
                alerts,
                revision: String::from(revision),
                subject: caller.subject_context.clone(),
                principal: caller.principal.clone(),
                credential: caller.credential.clone(),
                session: cache::session(caller),
            }),
            Err(_) => {
                let mut status = Status::fault(self.domain());
                status.alerts = alerts;
                Err(status)
            }
        }
    }

    /// Report errors under this domain. AIP-193 asks for one that is globally
    /// unique. The default is the API service name, which a service of nothing
    /// but handler policies does not need to have.
    #[must_use]
    pub fn with_error_domain(mut self, domain: &str) -> Self {
        self.domain = String::from(domain);
        self
    }

    /// The `google.rpc.ErrorInfo.domain` of every status of this server.
    pub fn domain(&self) -> &str {
        &self.domain
    }

    /// Compile effective grants once for enforcement, named policies and
    /// projection. `revision` identifies the host's coherent read transaction,
    /// not an untrusted client snapshot token.
    pub fn pin(&self, caller: &Caller, revision: &str) -> Result<Pin<'_>, Status> {
        if revision.is_empty() {
            return Err(Status::failed_precondition(self.domain()));
        }
        Ok(Pin {
            server: self,
            authority: self.compile(caller, revision)?,
        })
    }

    /// Where private rules may sit. Direct deployments cannot hold any.
    fn boundaries(&self) -> &[Boundary] {
        match self.store.projection {
            Projection::Direct => &[],
            Projection::Declarations | Projection::Indexed { .. } => &self.store.policy.boundaries,
        }
    }

    /// Use the same tag when serving these descriptors over HTTP.
    pub fn descriptor_etag(&self) -> &str {
        &self.descriptor_etag
    }

    /// [`Catalog::manifest`] of this deployment, for its own application.
    pub fn manifest(&self) -> Option<Vec<u8>> {
        manifest::write(self.store.catalog(), &self.descriptor_etag)
    }

    /// Serve a direct query without an application row transaction. For
    /// indirect anchors or several operations on one authority, use [`Self::pin`].
    pub fn query_permission_contexts(
        &self,
        caller: &Caller,
        query: &Query,
        snapshot: &Snapshot,
    ) -> Result<QueryOutput, QueryError> {
        match self.compile(caller, "") {
            Ok(authority) => self.project(
                &authority,
                query,
                snapshot,
                &[],
                String::new(),
                &[],
                snapshot.proof_expiry,
            ),
            Err(status) => {
                let kind = match context::validate_query(&self.store.catalog, query, &[]) {
                    Err(error) => error,
                    Ok(_) => ContextError::Fault,
                };
                Err(QueryError {
                    kind,
                    alerts: status.alerts,
                })
            }
        }
    }

    fn project(
        &self,
        authority: &Authority,
        query: &Query,
        snapshot: &Snapshot,
        aliases: &[Alias],
        basis: String,
        proofs: &[cache::SharedProof],
        now: crate::freshness::Timestamp,
    ) -> Result<QueryOutput, QueryError> {
        let alerts = authority.alerts.clone();
        match context::project(
            &self.store.catalog,
            &authority.rules,
            query,
            snapshot,
            &self.descriptor_etag,
            &authority.subject,
            aliases,
            &self.store.projection,
            self.boundaries(),
            &basis,
            proofs,
            now,
        ) {
            Ok((response, computed)) => Ok(QueryOutput {
                response,
                alerts,
                basis,
                computed,
                proof_expiry: snapshot.proof_expiry,
            }),
            Err(kind) => Err(QueryError { kind, alerts }),
        }
    }

    fn may_disclose_zero(&self, auth: &Authority, check: &Check, ranges: &[Pattern]) -> bool {
        may_disclose_zero(
            &self.store.catalog,
            &auth.rules,
            self.boundaries(),
            self.errors,
            &check.permission.key,
            ranges,
        )
    }

    /// Whether the caller can list the collection this name would be in, and so
    /// could see that it holds no such row (§4.3).
    fn may_report_missing(&self, rules: &[Rule], target: &Name) -> bool {
        for method in self.store.catalog.methods() {
            if lists(&self.store.catalog, method, target)
                && can_disclose(rules, method, target, self.errors)
            {
                return true;
            }
        }
        false
    }

    /// Authorize a read-free call. Use [`Self::pin`] when the handler needs
    /// to supply row observations at a specific revision.
    pub fn authorize(&self, caller: &Caller, call: Call<'_>) -> Result<Step, Status> {
        let authority = self.compile(caller, "")?;
        self.enforce(&authority, call, &[], false)
    }

    fn enforce(
        &self,
        authority: &Authority,
        call: Call<'_>,
        aliases: &[Alias],
        phased: bool,
    ) -> Result<Step, Status> {
        match self.dispatch(authority, call, aliases, phased) {
            Ok(step) => Ok(step),
            Err(mut status) => {
                status.alerts = authority.alerts.clone();
                Err(status)
            }
        }
    }

    fn dispatch(
        &self,
        caller: &Authority,
        call: Call<'_>,
        aliases: &[Alias],
        phased: bool,
    ) -> Result<Step, Status> {
        let domain = String::from(self.domain());
        if !alias::Aliases::Verified(aliases).valid_for_catalog(&self.store.catalog) {
            return Err(Status::fault(&domain));
        }
        let empty = String::new();
        let Some(method) = self.store.catalog.method(call.rpc) else {
            return Err(Status::denied(&domain, &empty, &empty));
        };
        match &method.disposition {
            Disposition::Unimplemented => return Err(Status::unimplemented(&domain)),
            Disposition::Undeclared => {
                return Pending::policy(
                    caller,
                    &domain,
                    Obligation::DeploymentPolicy(method.rpc.clone()),
                );
            }
            Disposition::HandlerPolicy(name) => {
                return Pending::policy(caller, &domain, Obligation::HandlerPolicy(name.clone()));
            }
            Disposition::Requirements => {}
        }
        let key = method.primary_key();
        if method.requirements.is_empty() {
            return Err(Status::denied(&domain, &key, &empty));
        }
        let Ok(plan) = request::bind_with_aliases(
            &self.store.catalog,
            method,
            call,
            alias::Aliases::Verified(aliases),
        ) else {
            return Err(Status::denied(&domain, &key, &empty));
        };
        let deferred = flow::Deferred::of(phased, &plan, self, caller, call, aliases);
        Pending::prepare(self, caller, method, plan, deferred)
    }
}

/// Whether a Get or List can reveal that a wildcard matched no resource.
fn range_observable(
    catalog: &Catalog,
    range: &Pattern,
    rules: &[Rule],
    boundaries: &[Boundary],
) -> bool {
    for method in catalog.methods() {
        if reads_range(catalog, method, range) && observes_range(method, range, rules, boundaries) {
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

fn may_disclose_zero(
    catalog: &Catalog,
    rules: &[Rule],
    boundaries: &[Boundary],
    errors: ErrorPolicy,
    key: &String,
    ranges: &[Pattern],
) -> bool {
    if denied_everywhere(rules, boundaries, key, ranges, errors) {
        return false;
    }
    if holds_everywhere(rules, boundaries, key, ranges) {
        return true;
    }
    all_observable(catalog, ranges, rules, boundaries)
}

fn has_missing(checks: &[Check]) -> bool {
    for check in checks {
        if check.missing {
            return true;
        }
    }
    false
}

/// Whether a List returns the resource of this name. For a check on a parent
/// that is the parent's own type, not the type the permission is for.
fn lists(catalog: &Catalog, method: &Method, name: &Name) -> bool {
    let Some(address) = &method.address else {
        return false;
    };
    if !method.observes(&address.resource_type, Standard::List) {
        return false;
    }
    for resource in catalog.resources.iter() {
        if resource.resource_type == address.resource_type {
            return in_domain(&resource.patterns, name);
        }
    }
    false
}

/// Whether a Get or List returns resources this range could name.
fn reads_range(catalog: &Catalog, method: &Method, range: &Pattern) -> bool {
    let Some(address) = &method.address else {
        return false;
    };
    if !method.observes(&address.resource_type, Standard::Get)
        && !method.observes(&address.resource_type, Standard::List)
    {
        return false;
    }
    for resource in catalog.resources.iter() {
        if resource.resource_type == address.resource_type {
            return crate::domain::overlaps_any(&resource.patterns, range);
        }
    }
    false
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

/// The descriptor effect describes every possible invocation, for consent.
/// Storage effects instead follow this invocation's active checks, in any
/// order. The action is the strongest change to something that already
/// exists. Without one it is the creation. In a move it is the source.
fn action_check(checks: &[Check]) -> usize {
    // Called only on a nonempty set of active requirements.
    let mut selected = 0;
    let mut priority = action_priority(&checks[0], checks);
    let mut i = 1;
    while i < checks.len() {
        let rank = action_priority(&checks[i], checks);
        if rank > priority {
            selected = i;
            priority = rank;
        }
        i += 1;
    }
    selected
}

fn action_priority(check: &Check, checks: &[Check]) -> u8 {
    match check.permission.class {
        AccessClass::Read => 0,
        AccessClass::Create => 2,
        AccessClass::Delete => 5,
        AccessClass::Update => {
            if guards_creation(check, checks) {
                1
            } else {
                4
            }
        }
        AccessClass::Admin | AccessClass::Execute => {
            if guards_creation(check, checks) {
                1
            } else {
                3
            }
        }
    }
}

/// Whether a check only adds a permission to a creation: it is for the type
/// created, on the target the creation is checked on (§4.5). An update of a
/// named resource is not one. Beside its creation it makes an upsert. A hidden
/// target must not decide what kind of call this is, so its name counts here
/// as unknown (§4.3).
fn guards_creation(check: &Check, checks: &[Check]) -> bool {
    if updates_named(check) {
        return false;
    }
    for creation in checks {
        if creation.permission.class == AccessClass::Create
            && creation.permission.resource_type == check.permission.resource_type
            && same_place(creation.absent(), check.absent())
        {
            return true;
        }
    }
    false
}

fn updates_named(check: &Check) -> bool {
    check.permission.class == AccessClass::Update && check.target.is_resource()
}

fn same_place(left: &Address, right: &Address) -> bool {
    match (left, right) {
        (Address::Concrete(left), Address::Concrete(right)) => *left == *right,
        _ => false,
    }
}

/// Whether the requirements of a custom method make its update an upsert
/// (§4.2): they also ask for a creation of the resource it names, checked on
/// that name or on its parent.
fn declares_upsert(checks: &[Check]) -> bool {
    if checks.is_empty() {
        return false;
    }
    let action = &checks[action_check(checks)];
    if action.permission.class != AccessClass::Update || !action.target.is_resource() {
        return false;
    }
    for check in checks {
        if check.permission.class == AccessClass::Create
            && check.permission.resource_type == action.permission.resource_type
            && check.target.same_field(&action.target)
        {
            return true;
        }
    }
    false
}

fn read_kind(method: &Method, checks: &[Check]) -> ReadKind {
    match &method.address {
        Some(address) => read_kind_for(address.operation),
        None => declared_kind(method, checks),
    }
}

/// Only the shape of a batch method says what it does to each item. Beside any
/// other, the item's own permission does.
fn item_kind(method: &Method, checks: &[Check]) -> ReadKind {
    match item_operation(method) {
        Some(operation) => read_kind_for(operation),
        None => declared_kind(method, checks),
    }
}

fn item_operation(method: &Method) -> Option<Standard> {
    match &method.address {
        Some(address) if address.binding.per_item => Some(address.operation),
        _ => None,
    }
}

fn declared_kind(method: &Method, checks: &[Check]) -> ReadKind {
    if method.server_streaming {
        return ReadKind::OpenStream;
    }
    if checks.is_empty() || method.effect() == crate::descriptor::MethodEffect::ReadOnly {
        return ReadKind::Read;
    }
    match checks[action_check(checks)].permission.class {
        AccessClass::Read => ReadKind::Read,
        AccessClass::Delete => ReadKind::Delete,
        _ => ReadKind::Write,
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
