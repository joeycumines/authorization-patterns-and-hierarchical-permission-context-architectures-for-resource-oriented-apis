//! Registration, the interceptor and the handler boundary (§§4.2–4.4).
//! Client snapshots never enter this module.

use crate::alias;
use crate::context::Projection;
use crate::descriptor::{Catalog, Disposition, Method, Standard};
use crate::policy::{
    self, Ceiling, Decision, ErrorPolicy, Evaluation, Facts, Grant, PolicyError, Preview, Rule,
};
use crate::request::{self, Address, Call, Check};
use crate::store::Policy;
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
    #[allow(dead_code)]
    NoChange,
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
    name: Name,
    revision: Text,
    subject: Text,
    predicates: Vec<Text>,
    evaluations: Vec<Evaluation>,
    rules: Vec<Rule>,
    errors: ErrorPolicy,
    denial: Status,
    disclose_missing: bool,
    kind: ReadKind,
    allow_missing: bool,
    validate_only: bool,
    invalid: bool,
    extra_keys: Vec<Text>,
}

pub enum Effect {
    #[allow(dead_code)]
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
        ReadKind::NoChange => Effect::NoChange,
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

    pub fn finish(self, observation: Observation) -> Result<Outcome, Status> {
        if observation.revision != self.revision || observation.name != self.name {
            return Err(Status::fault(&self.denial.domain));
        }
        match observation.row {
            Presence::Absent | Presence::NonMember => {
                let unknown = Facts::unknown();
                let primary_ok = policy::decide(
                    &self.rules,
                    &self.denial.permission,
                    &self.name,
                    &unknown,
                    self.errors,
                ) == Decision::Allow;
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
                            &self.name,
                        );
                    }
                    if let Some(key) = extra_fail {
                        return Err(self.denial.with_permission(&key));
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
                            &self.name,
                        );
                    }
                    if let Some(key) = extra_fail {
                        return Err(self.denial.with_permission(&key));
                    }
                    return Err(self.denial);
                }
                if self.disclose_missing {
                    Err(Status::not_found(&self.denial.domain))
                } else if let Some(key) = extra_fail {
                    Err(self.denial.with_permission(&key))
                } else {
                    Err(self.denial)
                }
            }
            Presence::Member(facts) => {
                let decision = policy::decide(
                    &self.rules,
                    &self.denial.permission,
                    &self.name,
                    &facts,
                    self.errors,
                );
                if decision != Decision::Allow {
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
                    return Err(self.denial.with_permission(&key));
                }
                finish_allow(
                    self.kind,
                    self.validate_only,
                    self.invalid,
                    &self.denial.domain,
                    &self.name,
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
            if !rule.private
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
            crate::descriptor::Target::Root => Name::root(),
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

fn check_preview(check: &Check, rules: &[Rule], errors: ErrorPolicy) -> Preview {
    match &check.address {
        Address::Concrete(target) => policy::preview(rules, &check.permission.key, target, errors),
        Address::Wildcard(pattern) => {
            if universal(rules, &check.permission.key, pattern) {
                Preview::Allowed
            } else {
                Preview::Refuse
            }
        }
        Address::Unbound => Preview::Refuse,
    }
}

fn search_filter_check(method: &Method, check: &Check) -> bool {
    if method.item_filter.is_none() {
        return false;
    }
    if matches!(check.target, crate::descriptor::Target::Resource(_)) {
        return false;
    }
    matches!(check.address, Address::Wildcard(_))
}

fn campaign_forbid_covers(
    rules: &[Rule],
    key: &Text,
    pattern: &Pattern,
    errors: ErrorPolicy,
) -> bool {
    for rule in rules {
        if rule.selects(key)
            && rule.effect == policy::Effect::Forbid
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

fn private_touches(rules: &[Rule], check: &Check) -> bool {
    if !matches!(check.address, Address::Wildcard(_)) {
        return false;
    }
    let pattern = match &check.address {
        Address::Wildcard(value) => value,
        _ => return false,
    };
    for rule in rules.iter() {
        if rule.private && rule.selects(&check.permission.key) && scopes_touch(pattern, &rule.scope)
        {
            return true;
        }
    }
    false
}

fn method_check_preview(
    method: &Method,
    check: &Check,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Preview {
    if let Address::Wildcard(pattern) = &check.address {
        if private_touches(rules, check) {
            return Preview::Pending;
        }
        if search_filter_check(method, check) {
            if campaign_forbid_covers(rules, &check.permission.key, pattern, errors) {
                return Preview::Refuse;
            }
            return Preview::Pending;
        }
        if matches!(check.target, crate::descriptor::Target::Resource(_)) {
            return Preview::Pending;
        }
        if !universal(rules, &check.permission.key, pattern) {
            return Preview::Refuse;
        }
        return Preview::Allowed;
    }
    check_preview(check, rules, errors)
}

fn check_denial(domain: &Text, check: &Check) -> Status {
    if matches!(check.target, crate::descriptor::Target::ParentOf(_)) {
        if let Ok(name) = Name::parse(check.supplied.as_bytes()) {
            let parent = name.parent();
            let bytes = parent.to_bytes();
            if bytes.is_empty() {
                return Status::denied_diagnostic(domain, &check.permission.key, &Text::from(""));
            }
            if let Ok(prefix) = Text::parse(&bytes) {
                return Status::denied_diagnostic(domain, &check.permission.key, &prefix);
            }
        }
    }
    Status::denied(domain, &check.permission.key, &check.supplied)
}

fn method_key(method: &Method) -> Text {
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

fn first_bound_credential_denial(
    plan: &request::Plan,
    caller: &Caller,
    domain: &Text,
) -> Option<Status> {
    for check in plan.operation.iter() {
        if !caller.credential.permits(&check.permission) {
            return Some(check_denial(domain, check));
        }
    }
    None
}

fn first_static_denial(
    method: &Method,
    plan: &request::Plan,
    rules: &[Rule],
    errors: ErrorPolicy,
    domain: &Text,
) -> Option<Status> {
    for check in plan.operation.iter() {
        if matches!(check.address, Address::Unbound) {
            return Some(check_denial(domain, check));
        }
        if matches!(
            method_check_preview(method, check, rules, errors),
            Preview::Refuse
        ) {
            return Some(check_denial(domain, check));
        }
    }
    None
}

fn pending_index(
    method: &Method,
    plan: &request::Plan,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Option<usize> {
    pending_index_after(method, plan, 0, rules, errors)
}

fn pending_index_after(
    method: &Method,
    plan: &request::Plan,
    start: usize,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> Option<usize> {
    let mut index = start;
    while index < plan.operation.len() {
        if matches!(
            method_check_preview(method, &plan.operation[index], rules, errors),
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
    !plan.items.is_empty() || plan.partial || method.batch.is_some()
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

fn batch_primary_key(method: &Method) -> Text {
    method_key(method)
}

fn pattern_diagnostic(pattern: &Pattern) -> Text {
    let mut joined = Text::from("");
    let mut i = 0;
    while i < pattern.atoms.len() {
        let part = match &pattern.atoms[i] {
            crate::Atom::Literal(value) => value.clone(),
            crate::Atom::Id(_) => Text::from("-"),
        };
        if i > 0 {
            joined = joined.join("/", &part);
        } else {
            joined = part;
        }
        i += 1;
    }
    joined
}

fn batch_denial(domain: &Text, plan: &request::Plan, key: &Text) -> Status {
    let parent = match &plan.parent {
        Some(Address::Concrete(name)) => match Text::parse(&name.to_bytes()) {
            Ok(value) => value,
            Err(_) => Text::from(""),
        },
        Some(Address::Wildcard(pattern)) => pattern_diagnostic(pattern),
        _ => Text::from(""),
    };
    Status::denied(domain, key, &parent)
}

fn universal_parent_ok(
    method: &Method,
    plan: &request::Plan,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> bool {
    let parent = match &plan.parent {
        Some(Address::Concrete(name)) => name.clone(),
        Some(Address::Wildcard(_)) => Name::root(),
        _ => Name::root(),
    };
    for requirement in method.requirements.iter() {
        let site = match requirement.binding.target {
            crate::descriptor::Target::Root => Name::root(),
            _ => parent.clone(),
        };
        let view = policy::preview(rules, &requirement.permission.key, &site, errors);
        if !matches!(view, Preview::Allowed) {
            return false;
        }
    }
    true
}

fn item_target(item: &request::Item) -> Option<Name> {
    for check in item.checks.iter() {
        if let Address::Concrete(name) = &check.address {
            return Some(name.clone());
        }
    }
    match &item.address {
        Address::Concrete(name) => Some(name.clone()),
        _ => None,
    }
}

fn operation_of_item(method: &Method, item: &request::Item) -> Option<Standard> {
    let address = match &method.address {
        Some(value) => value,
        None => return None,
    };
    let _ = item;
    Some(address.operation)
}

fn item_effect(method: &Method, item: &request::Item) -> Option<Effect> {
    let target = match item_target(item) {
        Some(value) => value,
        None => return None,
    };
    let operation = operation_of_item(method, item);
    match operation {
        Some(Standard::Get) | Some(Standard::BatchGet) => Some(Effect::Read(target)),
        Some(Standard::Create)
        | Some(Standard::Update)
        | Some(Standard::BatchCreate)
        | Some(Standard::BatchUpdate) => Some(Effect::Write(target)),
        Some(Standard::Delete) | Some(Standard::BatchDelete) => Some(Effect::Delete(target)),
        Some(Standard::List) => Some(Effect::List(target)),
        None => None,
    }
}

fn item_has_refusal(item: &request::Item, rules: &[Rule], errors: ErrorPolicy) -> bool {
    for check in item.checks.iter() {
        if matches!(check.address, Address::Unbound) {
            return true;
        }
        if matches!(check_preview(check, rules, errors), Preview::Refuse) {
            return true;
        }
    }
    false
}

fn item_has_pending(item: &request::Item, rules: &[Rule], errors: ErrorPolicy) -> bool {
    for check in item.checks.iter() {
        if matches!(check_preview(check, rules, errors), Preview::Pending) {
            return true;
        }
    }
    false
}

fn item_allowed_static(item: &request::Item, rules: &[Rule], errors: ErrorPolicy) -> bool {
    for check in item.checks.iter() {
        if !matches!(check_preview(check, rules, errors), Preview::Allowed) {
            return false;
        }
    }
    true
}

fn item_supplied(item: &request::Item) -> Text {
    for check in item.checks.iter() {
        if !check.supplied.is_empty() {
            return check.supplied.clone();
        }
    }
    Text::from("")
}

fn batch_item_denial(domain: &Text, item: &request::Item, key: &Text) -> Status {
    let supplied = item_supplied(item);
    Status::denied(domain, key, &supplied)
}

fn batch_outer_gate(
    method: &Method,
    plan: &request::Plan,
    caller: &Caller,
    rules: &[Rule],
    errors: ErrorPolicy,
    domain: &Text,
    key: &Text,
) -> Result<(), Status> {
    for check in plan.operation.iter() {
        if matches!(check.address, Address::Unbound) {
            return Err(check_denial(domain, check));
        }
        if !caller.credential.permits(&check.permission) {
            return Err(check_denial(domain, check));
        }
        match method_check_preview(method, check, rules, errors) {
            Preview::Refuse => return Err(check_denial(domain, check)),
            Preview::Pending => return Err(batch_denial(domain, plan, key)),
            Preview::Allowed => {}
        }
    }
    Ok(())
}

fn item_unbound(item: &request::Item) -> bool {
    for check in item.checks.iter() {
        if matches!(check.address, Address::Unbound) {
            return true;
        }
    }
    false
}

fn item_credential_denied(item: &request::Item, caller: &Caller) -> bool {
    for check in item.checks.iter() {
        if !caller.credential.permits(&check.permission) {
            return true;
        }
    }
    false
}

fn batch_scan_static(
    items: &[request::Item],
    caller: &Caller,
    rules: &[Rule],
    errors: ErrorPolicy,
) -> (bool, bool, bool) {
    let mut refused = false;
    let mut pending = false;
    let mut unbound = false;
    for item in items.iter() {
        if item_unbound(item) {
            unbound = true;
        }
        if item_credential_denied(item, caller) || item_has_refusal(item, rules, errors) {
            refused = true;
        }
        if item_has_pending(item, rules, errors) {
            pending = true;
        }
    }
    (refused, pending, unbound)
}

fn batch_all_authorized(items: &[request::Item], rules: &[Rule], errors: ErrorPolicy) -> bool {
    for item in items.iter() {
        if !item_allowed_static(item, rules, errors) {
            return false;
        }
    }
    true
}

fn atomic_batch_effects(
    method: &Method,
    plan: &request::Plan,
    rules: &[Rule],
    errors: ErrorPolicy,
    domain: &Text,
    key: &Text,
) -> Result<Vec<Effect>, Status> {
    let mut effects = Vec::new();
    for item in plan.items.iter() {
        if item.invalid {
            return Err(Status::invalid_argument(domain));
        }
        if !item_allowed_static(item, rules, errors) {
            return Err(batch_denial(domain, plan, key));
        }
        if let Some(effect) = item_effect(method, item) {
            effects.push(effect);
        }
    }
    Ok(effects)
}

fn partial_batch_outcome(
    method: &Method,
    plan: &request::Plan,
    caller: &Caller,
    rules: &[Rule],
    errors: ErrorPolicy,
    domain: &Text,
    key: &Text,
) -> Result<Outcome, Status> {
    let mut effects = Vec::new();
    let mut failed = Vec::new();
    let universal = universal_parent_ok(method, plan, rules, errors);
    let mut index = 0;
    while index < plan.items.len() {
        let item = &plan.items[index];
        let status = if item.invalid {
            Some(Status::invalid_argument(domain))
        } else if item_unbound(item) {
            if universal {
                Some(Status::invalid_argument(domain))
            } else {
                Some(batch_item_denial(domain, item, key))
            }
        } else if item_credential_denied(item, caller) || !item_allowed_static(item, rules, errors)
        {
            Some(batch_item_denial(domain, item, key))
        } else {
            None
        };
        match status {
            Some(code) => failed.push((index, code)),
            None => {
                if let Some(effect) = item_effect(method, item) {
                    effects.push(effect);
                }
            }
        }
        index += 1;
    }
    if !plan.items.is_empty() && failed.len() == plan.items.len() {
        return Err(Status::aborted(domain));
    }
    Ok(Outcome {
        effects,
        failed_requests: failed,
    })
}

fn authorize_batch(
    method: &Method,
    plan: &request::Plan,
    caller: &Caller,
    rules: &[Rule],
    errors: ErrorPolicy,
    handlers: &Handlers,
    domain: &Text,
) -> Result<Proceed, Status> {
    let key = batch_primary_key(method);
    if let Err(status) = batch_outer_gate(method, plan, caller, rules, errors, domain, &key) {
        return Err(status);
    }
    let partial = is_partial(method, plan);
    if partial && !contains_rpc(method, &handlers.partial_batches) {
        return Err(batch_denial(domain, plan, &key));
    }
    if plan.items.is_empty() {
        if universal_parent_ok(method, plan, rules, errors) {
            return Err(Status::invalid_argument(domain));
        }
        return Err(batch_denial(domain, plan, &key));
    }
    if !partial {
        let (refused, pending, unbound) = batch_scan_static(&plan.items, caller, rules, errors);
        if refused || pending {
            return Err(batch_denial(domain, plan, &key));
        }
        if unbound {
            if universal_parent_ok(method, plan, rules, errors) {
                return Err(Status::invalid_argument(domain));
            }
            return Err(batch_denial(domain, plan, &key));
        }
        if plan.invalid {
            if !batch_all_authorized(&plan.items, rules, errors) {
                return Err(batch_denial(domain, plan, &key));
            }
            return Err(Status::invalid_argument(domain));
        }
        for item in plan.items.iter() {
            if item.invalid {
                if !batch_all_authorized(&plan.items, rules, errors) {
                    return Err(batch_denial(domain, plan, &key));
                }
                return Err(Status::invalid_argument(domain));
            }
        }
        let effects = match atomic_batch_effects(method, plan, rules, errors, domain, &key) {
            Ok(value) => value,
            Err(status) => return Err(status),
        };
        return Ok(Proceed {
            obligations: Vec::new(),
            next: Step::Complete(Outcome {
                effects,
                failed_requests: Vec::new(),
            }),
        });
    }
    let outcome = match partial_batch_outcome(method, plan, caller, rules, errors, domain, &key) {
        Ok(value) => value,
        Err(status) => return Err(status),
    };
    let mut obligations = Vec::new();
    obligations.push(Obligation::PartialBatch);
    Ok(Proceed {
        obligations,
        next: Step::Complete(outcome),
    })
}

fn wildcard_get(method: &Method) -> bool {
    for requirement in method.requirements.iter() {
        if matches!(
            requirement.binding.target,
            crate::descriptor::Target::Resource(_)
        ) && !requirement.binding.wildcard_variables.is_empty()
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
        let rules =
            match policy::effective_grants(&self.catalog, &self.policy, caller, &self.projection) {
                Ok(rules) => rules,
                Err(_) => return Err(crate::context::ContextError::InvalidQuery),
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
            self.errors,
        )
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
        if is_batch(method, &plan) || is_partial(method, &plan) {
            return authorize_batch(
                method,
                &plan,
                caller,
                &rules,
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
        if let Some(status) = first_bound_credential_denial(&plan, caller, &domain) {
            return Err(status);
        }
        if let Some(status) = first_static_denial(method, &plan, &rules, self.errors, &domain) {
            return Err(status);
        }
        let Some(chosen) = pending_index(method, &plan, &rules, self.errors) else {
            return self.authorize_without_pending(method, &plan, rules, caller, revision, &domain);
        };
        let check = &plan.operation[chosen];
        if let Address::Wildcard(pattern) = &check.address {
            // A wildcard has no single row to read, so nothing could settle a
            // second open requirement, and its obligation would be lost.
            if let Some(open) = pending_index_after(method, &plan, chosen + 1, &rules, self.errors)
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
        let kind = read_kind_for_maybe_custom(method);
        let extra = extra_pending_keys(method, &plan, chosen, &rules, self.errors);
        let denial = check_denial(&domain, check);
        let disclose_missing = self.may_report_missing(&rules, check, &target);
        let mut read = Read {
            revision: Text::from(revision),
            subject: caller.subject_context.clone(),
            name: target.clone(),
            rules,
            errors: self.errors,
            denial,
            predicates: Vec::new(),
            evaluations: Vec::new(),
            disclose_missing,
            kind,
            allow_missing: plan.allow_missing,
            validate_only: plan.validate_only,
            invalid: plan.invalid,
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
        if matches!(check.target, crate::descriptor::Target::Resource(_)) {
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

    fn authorize_without_pending(
        &self,
        method: &Method,
        plan: &request::Plan,
        rules: Vec<Rule>,
        caller: &Caller,
        revision: &str,
        domain: &Text,
    ) -> Result<Proceed, Status> {
        let Some(address) = &method.address else {
            return self
                .authorize_custom_without_pending(method, plan, rules, caller, revision, domain);
        };
        let source = &plan.operation[0];
        let kind = read_kind_for(address.operation);
        if method.server_streaming {
            return Ok(Proceed {
                obligations: Vec::new(),
                next: Step::Complete(Outcome::one(Effect::OpenStream)),
            });
        }
        if address.operation == Standard::List {
            return authorize_list_without_pending(method, source, domain);
        }
        if let Address::Wildcard(pattern) = &source.address {
            return self.authorize_wildcard_without_pending(method, source, pattern, domain);
        }
        let target = match &source.address {
            Address::Concrete(name) => name.clone(),
            Address::Wildcard(_) => return Err(check_denial(domain, source)),
            Address::Unbound => return Err(check_denial(domain, source)),
        };
        let read = Read {
            revision: Text::from(revision),
            subject: caller.subject_context.clone(),
            name: target,
            rules,
            errors: self.errors,
            denial: check_denial(domain, source),
            predicates: Vec::new(),
            evaluations: Vec::new(),
            disclose_missing: true,
            kind,
            allow_missing: plan.allow_missing,
            validate_only: plan.validate_only,
            invalid: plan.invalid,
            extra_keys: Vec::new(),
        };
        Ok(Proceed {
            obligations: Vec::new(),
            next: Step::Read(read),
        })
    }

    fn authorize_custom_without_pending(
        &self,
        method: &Method,
        plan: &request::Plan,
        rules: Vec<Rule>,
        caller: &Caller,
        revision: &str,
        domain: &Text,
    ) -> Result<Proceed, Status> {
        if method.server_streaming {
            return Ok(Proceed {
                obligations: Vec::new(),
                next: Step::Complete(Outcome::one(Effect::OpenStream)),
            });
        }
        if plan.operation.is_empty() {
            return Err(Status::denied(domain, &method_key(method), &Text::from("")));
        }
        let source = &plan.operation[0];
        if let Address::Wildcard(pattern) = &source.address {
            if method.item_filter.is_some() {
                let mut obligations = Vec::new();
                obligations.push(Obligation::FilterParents {
                    key: source.permission.key.clone(),
                    candidates: pattern.clone(),
                });
                maybe_push_item_filter(&mut obligations, &method.item_filter);
                return Ok(Proceed {
                    obligations,
                    next: Step::Complete(Outcome::one(Effect::ListRange(pattern.clone()))),
                });
            }
            if matches!(source.target, crate::descriptor::Target::Resource(_)) {
                let mut obligations = Vec::new();
                obligations.push(Obligation::Resolve {
                    key: source.permission.key.clone(),
                    candidates: pattern.clone(),
                });
                return Ok(Proceed {
                    obligations,
                    next: Step::Complete(Outcome::one(Effect::NoChange)),
                });
            }
            return Err(check_denial(domain, source));
        }
        let Address::Concrete(target_name) = &source.address else {
            return Err(check_denial(domain, source));
        };
        let target = target_name.clone();
        let mut obligations = Vec::new();
        maybe_push_item_filter(&mut obligations, &method.item_filter);
        if method.item_filter.is_some()
            && matches!(
                source.target,
                crate::descriptor::Target::Parent(_) | crate::descriptor::Target::Root
            )
        {
            return Ok(Proceed {
                obligations,
                next: Step::Complete(Outcome::one(Effect::NoChange)),
            });
        }
        let read = Read {
            revision: Text::from(revision),
            subject: caller.subject_context.clone(),
            name: target,
            rules,
            errors: self.errors,
            denial: check_denial(domain, source),
            predicates: Vec::new(),
            evaluations: Vec::new(),
            disclose_missing: true,
            kind: custom_read_kind(method),
            allow_missing: plan.allow_missing,
            validate_only: plan.validate_only,
            invalid: plan.invalid,
            extra_keys: Vec::new(),
        };
        Ok(Proceed {
            obligations,
            next: Step::Read(read),
        })
    }

    fn authorize_wildcard_without_pending(
        &self,
        method: &Method,
        source: &Check,
        pattern: &Pattern,
        domain: &Text,
    ) -> Result<Proceed, Status> {
        let allow_wildcard = matches!(source.target, crate::descriptor::Target::Resource(_));
        if !allow_wildcard || !contains_rpc(method, &self.handlers.wildcard_gets) {
            return Err(check_denial(domain, source));
        }
        let mut obligations = Vec::new();
        obligations.push(Obligation::Resolve {
            key: source.permission.key.clone(),
            candidates: pattern.clone(),
        });
        if let Some(filter) = &method.item_filter {
            obligations.push(Obligation::FilterItems {
                key: filter.key.clone(),
            });
        }
        Ok(Proceed {
            obligations,
            next: Step::Complete(Outcome::one(Effect::NoChange)),
        })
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

fn read_kind_for_method(server_streaming: bool, operation: Standard) -> ReadKind {
    if server_streaming {
        ReadKind::OpenStream
    } else {
        read_kind_for(operation)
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

fn read_kind_for_maybe_custom(method: &Method) -> ReadKind {
    if let Some(address) = &method.address {
        return read_kind_for_method(method.server_streaming, address.operation);
    }
    custom_read_kind(method)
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

fn authorize_list_without_pending(
    method: &Method,
    source: &Check,
    domain: &Text,
) -> Result<Proceed, Status> {
    let mut obligations = Vec::new();
    let effect = match &source.address {
        Address::Concrete(parent) => Effect::List(parent.clone()),
        Address::Wildcard(range) => {
            if method.item_filter.is_some() {
                obligations.push(Obligation::FilterParents {
                    key: source.permission.key.clone(),
                    candidates: range.clone(),
                });
            }
            Effect::ListRange(range.clone())
        }
        Address::Unbound => return Err(check_denial(domain, source)),
    };
    if let Some(filter) = &method.item_filter {
        obligations.push(Obligation::FilterItems {
            key: filter.key.clone(),
        });
    }
    Ok(Proceed {
        obligations,
        next: Step::Complete(Outcome::one(effect)),
    })
}

fn rule_selects_any(rule: &Rule, keys: &[Text]) -> bool {
    for key in keys.iter() {
        if rule.selects(key) {
            return true;
        }
    }
    false
}

fn collect_keys(denial: &Status, extra_keys: &[Text]) -> Vec<Text> {
    let mut keys = Vec::new();
    keys.push(denial.permission.clone());
    for extra in extra_keys.iter() {
        if !contains(&keys, extra) {
            keys.push(extra.clone());
        }
    }
    keys
}

impl Read {
    fn require_facts(&mut self, handlers: &Handlers) -> bool {
        let keys = collect_keys(&self.denial, &self.extra_keys);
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
