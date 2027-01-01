//! Public values of the crate in their text form. A type whose fields are
//! public is matched in full, so a new field does not compile until it is
//! listed here. A type with a checked constructor is read back through it.

use super::objects::{Fresh, Objects};
use super::val::{Val, con, fixture};
use authz::client::{
    AliasHint, ClientError, Delivery, Features, Offer, Receipt, RefreshAction, Rejection,
    Retention, Unavailable, Verdict,
};
use authz::context::{
    Context, ContextError, Group, KeySet, Kind, Profile, Projection, Query, Response, Scope,
    Snapshot, Stamp,
};
use authz::descriptor::{
    AccessClass, Api, AuthzExtensions, Diagnostic, Disposition, Idempotency, MethodEffect, Module,
    ModuleRpc, PartialSuccess, Place, RegistrationError, Standard, Target,
};
use authz::freshness::{FenceError, ReplicaState, Revision, SnapshotToken, SourceError, Timestamp};
use authz::policy::{
    Action, AlertKind, Assignment, Boundary, CapabilityDiff, Ceiling, Change, Decision,
    EffectChange, ErrorPolicy, Fault, KeyChange, KeyPart, Limit, Membership, MethodChange,
    MethodPart, Policy, PolicyError, Recipient, ResourceChange, ResourcePart, ResourceType, Role,
    RoleChange, ScopedCeiling, Selection, Selector, SelectorIssue, ServiceChange, VisibleParent,
};
use authz::request::{Address, EncodedCall, Encoding, GatewayError, GatewayRequest, HttpMethod};
use authz::server::{
    Alias, Code, Evidence, Handlers, Obligation, Observation, PolicyOutcome, Presence, QueryError,
    ResolvedGrants, Visibility,
};
use authz::{Atom, Name, NameError, Pattern, PatternError, Region, RegionError};

/// A value that a call returns. An owned object moves into a new slot; a
/// borrowed one is written as what its accessors show.
pub trait Enc {
    fn enc(self, fresh: &mut Fresh) -> Val;
}

/// A value that a call takes. An owned object leaves its slot unless it can
/// be cloned.
pub trait Dec: Sized {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String>;
}

pub fn unexpected<T>(kind: &str, value: &Val) -> Result<T, String> {
    // The text form is ASCII, apart from the names of constructors.
    let found: String = value.to_string().chars().take(80).collect();
    Err(format!("{found} is not a value of {kind}"))
}

macro_rules! numbers {
    ($($type:ty),*) => {$(
        impl Enc for $type {
            fn enc(self, _: &mut Fresh) -> Val {
                Val::Num(self as i128)
            }
        }
        impl Enc for &$type {
            fn enc(self, _: &mut Fresh) -> Val {
                Val::Num(*self as i128)
            }
        }
        impl Dec for $type {
            fn dec(value: &Val, _: &mut Objects) -> Result<Self, String> {
                match value {
                    Val::Num(number) => Self::try_from(*number).map_err(|error| error.to_string()),
                    _ => unexpected(stringify!($type), value),
                }
            }
        }
    )*};
}
numbers!(u32, i32, u64, i64, usize);

impl Enc for bool {
    fn enc(self, _: &mut Fresh) -> Val {
        con(if self { "true" } else { "false" }, [])
    }
}
impl Enc for &bool {
    fn enc(self, fresh: &mut Fresh) -> Val {
        (*self).enc(fresh)
    }
}
impl Dec for bool {
    fn dec(value: &Val, _: &mut Objects) -> Result<Self, String> {
        match value {
            Val::Con(name, _) if name == "true" => Ok(true),
            Val::Con(name, _) if name == "false" => Ok(false),
            _ => unexpected("bool", value),
        }
    }
}

impl Enc for () {
    fn enc(self, _: &mut Fresh) -> Val {
        con("unit", [])
    }
}

impl Enc for &[u8] {
    fn enc(self, _: &mut Fresh) -> Val {
        Val::Bytes(self.to_vec())
    }
}
impl Enc for Vec<u8> {
    fn enc(self, _: &mut Fresh) -> Val {
        Val::Bytes(self)
    }
}
impl Enc for &Vec<u8> {
    fn enc(self, fresh: &mut Fresh) -> Val {
        self.as_slice().enc(fresh)
    }
}
/// Bytes, the fixture that holds them, `cat` of several or `repeat` of one.
pub struct Body(pub Vec<u8>);

impl Dec for Vec<u8> {
    fn dec(value: &Val, _: &mut Objects) -> Result<Self, String> {
        Body::read(value)
    }
}
impl Body {
    fn read(value: &Val) -> Result<Vec<u8>, String> {
        if let Some(parts) = value.args("cat") {
            let parts = parts.iter().map(Self::read);
            return Ok(parts.collect::<Result<Vec<_>, String>>()?.concat());
        }
        if let Some([Val::Num(count), part]) = value.args("repeat") {
            let count = usize::try_from(*count).map_err(|error| error.to_string())?;
            return Ok(Self::read(part)?.repeat(count));
        }
        match value {
            Val::Bytes(bytes) => Ok(bytes.clone()),
            Val::File(name) => match fixture(name) {
                Some((_, bytes)) => Ok(bytes.to_vec()),
                None => unexpected("a fixture", value),
            },
            _ => unexpected("bytes", value),
        }
    }
}
impl Dec for Body {
    fn dec(value: &Val, _: &mut Objects) -> Result<Self, String> {
        Self::read(value).map(Self)
    }
}

impl Enc for &str {
    fn enc(self, fresh: &mut Fresh) -> Val {
        self.as_bytes().enc(fresh)
    }
}
impl Enc for &&str {
    fn enc(self, fresh: &mut Fresh) -> Val {
        (*self).enc(fresh)
    }
}
impl Enc for String {
    fn enc(self, fresh: &mut Fresh) -> Val {
        self.as_str().enc(fresh)
    }
}
impl Enc for &String {
    fn enc(self, fresh: &mut Fresh) -> Val {
        self.as_str().enc(fresh)
    }
}
impl Dec for String {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        String::from_utf8(Body::dec(value, objects)?.0).map_err(|error| error.to_string())
    }
}

impl<T: Enc> Enc for Option<T> {
    fn enc(self, fresh: &mut Fresh) -> Val {
        match self {
            None => con("none", []),
            Some(value) => con("some", [value.enc(fresh)]),
        }
    }
}
impl<'a, T> Enc for &'a Option<T>
where
    &'a T: Enc,
{
    fn enc(self, fresh: &mut Fresh) -> Val {
        self.as_ref().enc(fresh)
    }
}
impl<T: Dec> Dec for Option<T> {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        match (value.args("none"), value.args("some")) {
            (Some([]), _) => Ok(None),
            (_, Some([value])) => Ok(Some(T::dec(value, objects)?)),
            _ => unexpected("Option", value),
        }
    }
}

impl<T: Enc, E: Enc> Enc for Result<T, E> {
    fn enc(self, fresh: &mut Fresh) -> Val {
        match self {
            Ok(value) => con("Ok", [value.enc(fresh)]),
            Err(error) => con("Err", [error.enc(fresh)]),
        }
    }
}

impl<A: Enc, B: Enc> Enc for (A, B) {
    fn enc(self, fresh: &mut Fresh) -> Val {
        let first = self.0.enc(fresh);
        con("pair", [first, self.1.enc(fresh)])
    }
}
impl<'a, A, B> Enc for &'a (A, B)
where
    &'a A: Enc,
    &'a B: Enc,
{
    fn enc(self, fresh: &mut Fresh) -> Val {
        (&self.0, &self.1).enc(fresh)
    }
}
impl<A: Dec, B: Dec> Dec for (A, B) {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        match value.args("pair") {
            Some([first, second]) => Ok((A::dec(first, objects)?, B::dec(second, objects)?)),
            _ => unexpected("a pair", value),
        }
    }
}

impl<'a, T> Enc for &'a [T]
where
    &'a T: Enc,
{
    fn enc(self, fresh: &mut Fresh) -> Val {
        Val::List(self.iter().map(|item| item.enc(fresh)).collect())
    }
}
impl<'a, T> Enc for &'a Vec<T>
where
    &'a T: Enc,
{
    fn enc(self, fresh: &mut Fresh) -> Val {
        self.as_slice().enc(fresh)
    }
}
impl<T: Enc> Enc for Vec<T> {
    fn enc(self, fresh: &mut Fresh) -> Val {
        Val::List(self.into_iter().map(|item| item.enc(fresh)).collect())
    }
}
impl<T: Dec> Dec for Vec<T> {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        match value {
            Val::List(items) => items.iter().map(|item| T::dec(item, objects)).collect(),
            _ => unexpected("a list", value),
        }
    }
}

/// Write one value on its own, for the arguments of a call.
pub fn val(value: impl Enc) -> Val {
    let mut fresh = Fresh::after(0);
    let value = value.enc(&mut fresh);
    assert!(fresh.is_empty(), "an object is not an argument by value");
    value
}

macro_rules! values {
    ($($(#[$out:ident])? $type:ident { $($($path:ident)::+ { $($field:tt : $name:ident),* }),* $(,)? })*) => {
        $(
            impl Enc for &$type {
                fn enc(self, _fresh: &mut Fresh) -> Val {
                    match self {
                        $($($path)::+ { $($field: $name),* } => {
                            con(last(stringify!($($path)::+)), vec![$($name.enc(_fresh)),*])
                        })*
                        // Only an enumeration that is open to callers gets here.
                        #[allow(unreachable_patterns)]
                        _ => panic!(concat!("a variant of ", stringify!($type), " has no text form")),
                    }
                }
            }
            // An owned part moves out, so an object in it gets a slot.
            impl Enc for $type {
                fn enc(self, _fresh: &mut Fresh) -> Val {
                    match self {
                        $($($path)::+ { $($field: $name),* } => {
                            con(last(stringify!($($path)::+)), vec![$($name.enc(_fresh)),*])
                        })*
                        #[allow(unreachable_patterns)]
                        _ => panic!(concat!("a variant of ", stringify!($type), " has no text form")),
                    }
                }
            }
            values!(@dec $($out)? $type { $($($path)::+ { $($field : $name),* }),* });
        )*
    };
    (@dec output $($rest:tt)*) => {};
    (@dec $type:ident { $($($path:ident)::+ { $($field:tt : $name:ident),* }),* }) => {
        impl Dec for $type {
            fn dec(value: &Val, _objects: &mut Objects) -> Result<Self, String> {
                let Val::Con(name, args) = value else {
                    return unexpected(stringify!($type), value);
                };
                match (name.as_str(), args.as_slice()) {
                    $((name, [$($name),*]) if name == last(stringify!($($path)::+)) => {
                        Ok($($path)::+ { $($field: Dec::dec($name, _objects)?),* })
                    })*
                    _ => unexpected(stringify!($type), value),
                }
            }
        }
    };
}

fn last(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path).trim()
}

values! {
    NameError {
        NameError::TooLong {}, NameError::TooManySegments {}, NameError::InvalidUtf8 {},
        NameError::InvalidSegment {},
    }
    PatternError {
        PatternError::InvalidSegment {}, PatternError::RepeatedVariable {},
        PatternError::TooLong {},
    }
    RegionError { RegionError::InvalidHole {} }
    Atom { Atom::Literal { 0: a }, Atom::Id { 0: a } }

    Visibility { Visibility::OwnResource {}, Visibility::Readable {}, Visibility::Hidden {} }
    Alias {
        Alias::Resolved { supplied: a, target: b, visibility: c },
        Alias::Missing { supplied: a },
    }
    AliasHint {
        AliasHint::Resolved { supplied: a, target: b }, AliasHint::InPlace { 0: a },
        AliasHint::Unknown { 0: a },
    }

    AccessClass {
        AccessClass::Read {}, AccessClass::Create {}, AccessClass::Update {},
        AccessClass::Delete {}, AccessClass::Admin {}, AccessClass::Execute {},
    }
    MethodEffect {
        MethodEffect::ReadOnly {}, MethodEffect::Mutating {}, MethodEffect::Destructive {},
        MethodEffect::Unknown {},
    }
    PartialSuccess {
        PartialSuccess::Never {}, PartialSuccess::Always {}, PartialSuccess::RequestSelected {},
    }
    Disposition {
        Disposition::Requirements {}, Disposition::HandlerPolicy { 0: a },
        Disposition::Unimplemented {}, Disposition::Undeclared {},
    }
    Target {
        Target::Root {}, Target::Resource { 0: a }, Target::Parent { 0: a },
        Target::ParentOf { 0: a },
    }
    Standard {
        Standard::Get {}, Standard::List {}, Standard::Create {}, Standard::Update {},
        Standard::Delete {}, Standard::BatchGet {}, Standard::BatchCreate {},
        Standard::BatchUpdate {}, Standard::BatchDelete {},
    }
    AuthzExtensions { AuthzExtensions { method: a, service: b, field: c } }
    RegistrationError {
        RegistrationError::TooLarge {}, RegistrationError::TooManyFields {},
        RegistrationError::TooDeep {}, RegistrationError::MalformedDescriptor {},
        RegistrationError::InvalidUtf8 {}, RegistrationError::InvalidMetamodel {},
        RegistrationError::UnsupportedProto2 {}, RegistrationError::UnsupportedEdition {},
        RegistrationError::InvalidFeature {}, RegistrationError::InvalidIdentifier {},
        RegistrationError::DuplicateSymbol {}, RegistrationError::InvalidImport {},
        RegistrationError::UnresolvedType {}, RegistrationError::InvalidField {},
        RegistrationError::DuplicateOption {}, RegistrationError::MissingService {},
        RegistrationError::InvalidServiceName {}, RegistrationError::InvalidResource {},
        RegistrationError::InvalidPattern {}, RegistrationError::ConflictingPatterns {},
        RegistrationError::ConflictingPlural {}, RegistrationError::MissingDeclaration {},
        RegistrationError::AmbiguousDeclaration {}, RegistrationError::InvalidMethodShape {},
        RegistrationError::InvalidReference {}, RegistrationError::InvalidExtension {},
        RegistrationError::InvalidWildcard {}, RegistrationError::ConflictingPermission {},
        RegistrationError::TooManyResources {}, RegistrationError::TooManyPatterns {},
        RegistrationError::ConflictingResource {},
    }
    Place { Place { file: a, path: b } }
    Diagnostic { Diagnostic { error: a, place: b } }
    Module { Module { apis: a, orphans: b, rpcs: c } }
    Api { Api { api_service: a, services: b } }
    ModuleRpc { ModuleRpc { rpc: a, declared: b, idempotency: c, place: d } }
    Idempotency {
        Idempotency::Unknown {}, Idempotency::NoSideEffects {}, Idempotency::Idempotent {},
        Idempotency::Other { 0: a },
    }

    Profile { Profile::GrantShaped {}, Profile::ScopedClaims {} }
    Kind { Kind::Allow {}, Kind::Deny {}, Kind::Conditional {} }
    Projection {
        Projection::Declarations {}, Projection::Direct {},
        Projection::Indexed { maximum: a, descendant_budget: b },
    }
    Query { Query { service: a, anchors: b, maximum: c, floor: d } }
    Snapshot { Snapshot { source: a, proof_expiry: b, session_expiry: c } }
    Stamp { Stamp { service: a, descriptor_etag: b, subject: c, token: d, expires: e } }
    KeySet { KeySet { id: a, keys: b } }
    Scope { Scope::Root {}, Scope::Resource { 0: a }, Scope::Collection { 0: a } }
    Group { Group { scope: a, key_set: b, kind: c, holes: d } }
    Context { Context { anchor: a, requested_anchors: b, claims: c, descendants_omitted: d } }
    Response { Response { stamp: a, profile: b, key_sets: c, contexts: d, discarded: e } }
    ContextError {
        ContextError::Disabled {}, ContextError::InvalidQuery {}, ContextError::Fault {},
        ContextError::InvalidSnapshot {}, ContextError::Unavailable {},
        ContextError::MalformedWire {},
        ContextError::TooLarge {}, ContextError::InvalidUtf8 {},
        ContextError::UnknownProfile {}, ContextError::InvalidContext {},
    }

    ReplicaState {
        ReplicaState::Active {}, ReplicaState::FloorUnplaceable {}, ReplicaState::Retired {},
    }
    SourceError {
        SourceError::EmptyToken {}, SourceError::InvalidRevision {}, SourceError::InvalidEpoch {},
    }
    FenceError { FenceError::InvalidFloor {}, FenceError::Unavailable {} }

    Unavailable { Unavailable::Unimplemented {}, Unavailable::Ceiling {}, Unavailable::Effect {} }
    Verdict {
        Verdict::Allow {}, Verdict::DenyPolicy {}, Verdict::DenyCeiling {},
        Verdict::Conditional {}, Verdict::Unloaded {}, Verdict::Defer {},
    }
    Offer { Offer::Atomic { 0: a }, Offer::Partial { operation: a, items: b } }
    ClientError {
        ClientError::Descriptors { 0: a }, ClientError::NoService {},
        ClientError::EmptySession {}, ClientError::EmptyEtag {},
        ClientError::SingleRequiresRoot {}, ClientError::EmptyAnchors {},
        ClientError::TooManyAnchors {}, ClientError::DuplicateAnchor {},
        ClientError::InvalidAnchor {}, ClientError::GenerationExhausted {},
    }
    RefreshAction { RefreshAction::None {}, RefreshAction::RefreshDescriptors {} }
    Rejection {
        Rejection::Malformed {}, Rejection::WrongService {}, Rejection::WrongProfile {},
        Rejection::Expired {}, Rejection::StaleFloor {},
    }
    Receipt {
        Receipt::Ignored {}, Receipt::Unchanged {}, Receipt::Cleared { 0: a }, Receipt::Incomplete { discarded: a },
        Receipt::Rejected { 0: a }, Receipt::Accepted { refresh: a, discarded: b },
    }
    Retention { Retention::Single {}, Retention::Multi {} }
    Delivery {
        Delivery::RawBytes { encoding: a, bytes: b }, Delivery::Typed { 0: a },
        Delivery::Malformed {}, Delivery::TransportError {}, Delivery::Cancelled {},
    }
    Features { Features::Core {}, Features::FieldGuards {} }

    AlertKind {
        AlertKind::PrivateRule {}, AlertKind::NonUniqueResource {},
        AlertKind::BroaderThanCeiling {},
    }
    ErrorPolicy { ErrorPolicy::FailClosed {}, ErrorPolicy::SkipErrors {} }
    authz_policy_Effect {
        authz::policy::Effect::Permit {}, authz::policy::Effect::Forbid {},
    }
    Fault { Fault::Succeeded {}, Fault::Failed {} }
    Action { Action::Class { 0: a }, Action::Operation { 0: a } }
    ResourceType { ResourceType::Any {}, ResourceType::Exact { 0: a } }
    Selector { Selector { resource: a, action: b } }
    Limit { Limit { resource: a, class: b } }
    Ceiling { Ceiling::Unrestricted {}, Ceiling::Restricted { 0: a } }
    ScopedCeiling { ScopedCeiling { scope: a, ceiling: b } }
    Selection { Selection::Roles { 0: a }, Selection::Selectors { 0: a } }
    Decision { Decision::Allow {}, Decision::Deny {} }
    Recipient { Recipient::Subject { 0: a }, Recipient::Group { 0: a } }
    Role { Role { name: a, selectors: b } }
    Assignment { Assignment { recipient: a, grant: b } }
    Membership { Membership { group: a, subject: b } }
    Boundary { Boundary { key: a, level: b } }
    VisibleParent { VisibleParent { subject: a, scope: b } }
    Policy {
        Policy {
            roles: a, bindings: b, memberships: c, boundaries: d, visible_parents: e,
            ceilings: f, as_written_types: g
        },
    }
    PolicyError {
        PolicyError::MissingHandler {}, PolicyError::Capacity {}, PolicyError::InvalidSubject {},
        PolicyError::InvalidRole {}, PolicyError::InvalidScope {},
        PolicyError::InvalidResourceType {}, PolicyError::InvalidOperation {},
        PolicyError::EmptySelection {}, PolicyError::InvalidPredicate {},
        PolicyError::BroaderThanCeiling {}, PolicyError::NotAdditive {},
        PolicyError::InvalidPrivacy {},
    }
    SelectorIssue {
        SelectorIssue::EmptySelection {}, SelectorIssue::Invalid { index: a, reason: b },
    }
    RoleChange {
        RoleChange { role: a, gained: b, lost: c, opened: d, closed: e, issues: f },
    }
    EffectChange { EffectChange { rpc: a, before: b, after: c } }
    CapabilityDiff {
        CapabilityDiff {
            service: a, roles: b, effects: c, methods: d, keys: e, resources: f
        },
    }
    ServiceChange { ServiceChange { before: a, after: b } }
    MethodChange { MethodChange { rpc: a, change: b, parts: c } }
    KeyChange { KeyChange { key: a, change: b, parts: c } }
    ResourceChange { ResourceChange { resource_type: a, change: b, parts: c } }
    Change { Change::Added {}, Change::Removed {}, Change::Edited {} }
    MethodPart {
        MethodPart::Disposition {}, MethodPart::Signature {}, MethodPart::Shape {},
        MethodPart::Permissions {}, MethodPart::Targets {}, MethodPart::Patterns {},
        MethodPart::Conditions {}, MethodPart::Wildcards {}, MethodPart::ItemFilter {},
        MethodPart::Batch {}, MethodPart::Guards {},
    }
    KeyPart {
        KeyPart::ResourceType {}, KeyPart::Class {}, KeyPart::ExplicitGrantOnly {},
        KeyPart::Patterns {},
    }
    ResourcePart { ResourcePart::Plural {}, ResourcePart::Patterns {} }

    Encoding { Encoding::Protobuf {}, Encoding::ProtoJson {} }
    #[output]
    EncodedCall { EncodedCall { rpc: a, encoding: b, body: c } }
    #[output]
    GatewayRequest { GatewayRequest { call: a, metadata: b } }
    Address {
        Address::Unbound {}, Address::Concrete { 0: a }, Address::Wildcard { 0: a },
        Address::Missing { 0: a }, Address::Unknown {},
    }
    HttpMethod {
        HttpMethod::Get {}, HttpMethod::Post {}, HttpMethod::Put {}, HttpMethod::Patch {},
        HttpMethod::Delete {},
    }
    GatewayError {
        GatewayError::UnknownMethod {}, GatewayError::InvalidTemplate {},
        GatewayError::InvalidBodyMapping {}, GatewayError::NoRoute {},
        GatewayError::InvalidMetadata {}, GatewayError::InvalidQuery {},
        GatewayError::UnknownField {}, GatewayError::ConflictingField {},
        GatewayError::MalformedBody {}, GatewayError::TooLarge {},
    }

    Code {
        Code::PermissionDenied {}, Code::InvalidArgument {}, Code::NotFound {},
        Code::AlreadyExists {}, Code::Unimplemented {}, Code::Unavailable {},
        Code::FailedPrecondition {}, Code::Aborted {}, Code::ServerFault {},
    }
    authz_server_Effect {
        authz::server::Effect::NoChange {}, authz::server::Effect::Read { 0: a },
        authz::server::Effect::List { 0: a }, authz::server::Effect::ListRange { 0: a },
        authz::server::Effect::Write { 0: a }, authz::server::Effect::Delete { 0: a },
        authz::server::Effect::Move { source: a, destination: b },
        authz::server::Effect::WriteAndCreate { target: a, created: b },
        authz::server::Effect::DeleteAndCreate { target: a, created: b },
        authz::server::Effect::OpenStream {},
    }
    ResolvedGrants { ResolvedGrants::Replace { 0: a }, ResolvedGrants::Supplement { 0: a } }
    Handlers {
        Handlers {
            deployment: a, policies: b, item_filters: c, wildcard_gets: d, partial_batches: e,
            predicates: f
        },
    }
    Presence { Presence::Absent {}, Presence::NonMember {}, Presence::Member { 0: a } }
    Observation { Observation { name: a, revision: b, row: c } }
    #[output]
    Obligation {
        Obligation::Read { 0: a }, Obligation::Resolve { key: a, candidates: b },
        Obligation::FilterParents { key: a, candidates: b },
        Obligation::FilterItems { key: a, patterns: b },
        Obligation::Destination { parent: a, id: b, patterns: c, item: d },
        Obligation::BatchAliases {}, Obligation::PartialBatch {}, Obligation::HandlerPolicy { 0: a },
        Obligation::DeploymentPolicy { 0: a },
    }
    Evidence {
        Evidence::Row { 0: a }, Evidence::Policy { name: a, revision: b, outcome: c },
        Evidence::Matches { revision: a, rows: b }, Evidence::Parents { revision: a, rows: b },
        Evidence::Items { revision: a, rows: b }, Evidence::Destination { 0: a },
        Evidence::Batch { revision: a, failures: b },
    }
    PolicyOutcome {
        PolicyOutcome::Allowed {}, PolicyOutcome::Denied { permission: a, resource: b },
    }
    #[output]
    QueryError { QueryError { kind: a, alerts: b } }
}

/// Without alerts, which only a policy can raise.
impl Dec for QueryError {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        match value.args("QueryError") {
            Some([kind, Val::List(alerts)]) if alerts.is_empty() => Ok(Self {
                kind: Dec::dec(kind, objects)?,
                alerts: Vec::new(),
            }),
            _ => unexpected("QueryError", value),
        }
    }
}

// The crate has two public types of this name.
#[allow(non_camel_case_types)]
type authz_policy_Effect = authz::policy::Effect;
#[allow(non_camel_case_types)]
type authz_server_Effect = authz::server::Effect;

/// A value written through its accessors and read through its constructor.
macro_rules! checked {
    ($($type:ident($self:ident) => [$($part:expr),*], |$($name:ident),*| $build:expr;)*) => {$(
        impl Enc for &$type {
            fn enc($self, fresh: &mut Fresh) -> Val {
                con(stringify!($type), vec![$($part.enc(fresh)),*])
            }
        }
        impl Enc for $type {
            fn enc(self, fresh: &mut Fresh) -> Val {
                (&self).enc(fresh)
            }
        }
        impl Dec for $type {
            fn dec(value: &Val, _objects: &mut Objects) -> Result<Self, String> {
                let Some([$($name),*]) = value.args(stringify!($type)) else {
                    return unexpected(stringify!($type), value);
                };
                $(let $name = Dec::dec($name, _objects)?;)*
                match $build {
                    Some(built) if val(&built) == *value => Ok(built),
                    _ => unexpected(stringify!($type), value),
                }
            }
        }
    )*};
}

checked! {
    Name(self) => [self.as_str(), self.segments()], |path, segments| {
        let path: String = path;
        let _segments: Vec<String> = segments;
        if path.is_empty() { Some(Name::root()) } else { Name::parse(&path).ok() }
    };
    Pattern(self) => [self.atoms()], |atoms| {
        let parts: Vec<String> = Vec::<Atom>::into_iter(atoms).map(|atom| match atom {
            Atom::Literal(literal) => literal,
            Atom::Id(id) => format!("{{{id}}}"),
        }).collect();
        Pattern::parse(&parts.join("/")).ok()
    };
    Region(self) => [self.scope(), self.holes()], |scope, holes| Region::new(scope, holes).ok();
    Timestamp(self) => [self.seconds(), self.nanos()], |seconds, nanos| {
        Timestamp::new(seconds, nanos)
    };
    Revision(self) => [self.authority(), self.epoch(), self.counter()],
        |authority, epoch, counter| {
            let authority: String = authority;
            Revision::new(&authority, epoch, counter).ok()
        };
}

impl Enc for &SnapshotToken {
    fn enc(self, fresh: &mut Fresh) -> Val {
        self.as_str().enc(fresh)
    }
}
impl Enc for SnapshotToken {
    fn enc(self, fresh: &mut Fresh) -> Val {
        (&self).enc(fresh)
    }
}
impl Dec for SnapshotToken {
    fn dec(value: &Val, objects: &mut Objects) -> Result<Self, String> {
        Self::new(&String::dec(value, objects)?).map_err(|error| format!("{error:?}"))
    }
}
