//! The service interpretation (§4.2). Only registration constructs a catalog.
//! Method bindings retain their source fields even when several methods
//! contribute patterns to the same permission key.

use crate::{Name, Pattern};
use alloc::string::String;
use alloc::vec::Vec;

mod extensions;
mod field_guards;
pub use extensions::AuthzExtensions;
pub(crate) mod geometry;
mod record;
mod register;
pub(crate) use register::id_field_name;
pub(crate) use register::same_texts;
pub use register::{Api, Diagnostic, Idempotency, Module, ModuleRpc, Place};
pub(crate) mod schema;
pub(crate) use schema::Schema;

fn push_unique_text(out: &mut Vec<String>, value: &String) -> bool {
    if out.contains(value) {
        return false;
    }
    out.push(value.clone());
    true
}

fn qualified(package: &str, member: &str) -> String {
    if package.is_empty() {
        return String::from(member);
    }
    let mut symbol = String::from(package);
    symbol.push_str(".");
    symbol.push_str(member);
    symbol
}

pub(crate) fn service_member(service: &str, member: &str) -> String {
    let mut symbol = String::from(service);
    symbol.push_str("/");
    symbol.push_str(member);
    symbol
}

/// Why a `FileDescriptorSet` could not form a trusted service catalog.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum RegistrationError {
    TooLarge,
    TooManyFields,
    TooDeep,
    MalformedDescriptor,
    InvalidUtf8,
    InvalidMetamodel,
    /// A required field, a group or a default value.
    UnsupportedProto2,
    UnsupportedEdition,
    InvalidFeature,
    InvalidIdentifier,
    DuplicateSymbol,
    InvalidImport,
    UnresolvedType,
    InvalidField,
    DuplicateOption,
    MissingService,
    InvalidServiceName,
    InvalidResource,
    InvalidPattern,
    ConflictingPatterns,
    /// Two files define a referenced type differently.
    ConflictingResource,
    ConflictingPlural,
    MissingDeclaration,
    AmbiguousDeclaration,
    InvalidMethodShape,
    InvalidReference,
    InvalidExtension,
    InvalidWildcard,
    ConflictingPermission,
    TooManyResources,
    TooManyPatterns,
}

impl core::fmt::Display for RegistrationError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::TooLarge => "descriptor set exceeds the byte limit",
            Self::TooManyFields => "message declares too many fields",
            Self::TooDeep => "descriptor nesting exceeds 64 levels",
            Self::MalformedDescriptor => "malformed protobuf descriptor",
            Self::InvalidUtf8 => "descriptor string is not UTF-8",
            Self::InvalidMetamodel => "invalid google/protobuf/descriptor.proto",
            Self::UnsupportedProto2 => {
                "required fields, groups and default values are not supported"
            }
            Self::UnsupportedEdition => "unsupported protobuf syntax or edition",
            Self::InvalidFeature => "unsupported protobuf feature setting",
            Self::InvalidIdentifier => "invalid protobuf identifier",
            Self::DuplicateSymbol => "duplicate protobuf declaration",
            Self::InvalidImport => "duplicate, missing or cyclic import",
            Self::UnresolvedType => "missing referenced protobuf type",
            Self::InvalidField => "invalid field declaration",
            Self::DuplicateOption => "repeated singular option or imported RPC",
            Self::MissingService => "selected protobuf service was not found",
            Self::InvalidServiceName => "missing, conflicting or invalid logical API service",
            Self::InvalidResource => "invalid or duplicate resource type",
            Self::InvalidPattern => "invalid resource pattern",
            Self::ConflictingPatterns => {
                "overlapping resource patterns or singleton and collection"
            }
            Self::ConflictingResource => "files define a referenced resource type differently",
            Self::ConflictingPlural => "missing, reserved or conflicting resource plural",
            Self::MissingDeclaration => "a required RPC declaration is missing",
            Self::AmbiguousDeclaration => "expected exactly one authorization form",
            Self::InvalidMethodShape => "authorization does not match the RPC shape",
            Self::InvalidReference => "invalid permission target or resource reference",
            Self::InvalidExtension => "invalid protobuf option extension",
            Self::InvalidWildcard => "wildcard does not name an eligible parent ID",
            Self::ConflictingPermission => "inconsistent definitions of a permission key",
            Self::TooManyResources => "too many resource types in the API",
            Self::TooManyPatterns => "resource declares too many name patterns",
        })
    }
}

impl core::error::Error for RegistrationError {}

/// Role and credential selector. No class implies another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessClass {
    Read,
    Create,
    Update,
    Delete,
    Admin,
    Execute,
}

/// The strongest effect a call can have, including conditional writes.
/// This is independent of its permission class: an admin read can be read-only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodEffect {
    ReadOnly,
    Mutating,
    Destructive,
    Unknown,
}

/// How a batch reports failures. Synchronous batches are always atomic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartialSuccess {
    Never,
    Always,
    RequestSelected,
}

/// How an RPC is governed. An absent declaration never means public access.
#[derive(Clone)]
pub enum Disposition {
    Requirements,
    HandlerPolicy(String),
    Unimplemented,
    Undeclared,
}

/// An operation derived from the catalog. The key, type, class and
/// explicit-only marker are consistent across all uses of the operation.
#[derive(Clone)]
pub struct Permission {
    pub(crate) key: String,
    pub(crate) resource_type: String,
    pub(crate) operation: String,
    pub(crate) class: AccessClass,
    pub(crate) explicit_only: bool,
}

impl Permission {
    /// The service-relative key, for example `widgets.list`.
    pub fn key(&self) -> &str {
        &self.key
    }
    /// The full AIP-123 identity, for example `widgets.example/Widget`.
    pub fn resource_type(&self) -> &str {
        &self.resource_type
    }
    /// The lower-camel-case operation, for example `list`.
    pub fn operation(&self) -> &str {
        &self.operation
    }
    /// The class against which roles and ceilings are matched.
    pub fn class(&self) -> AccessClass {
        self.class
    }
    /// Whether a permit must explicitly name this operation.
    pub fn is_explicit_grant_only(&self) -> bool {
        self.explicit_only
    }
}

/// A derived parent starts with a resource name. It must be resolved or
/// widened *before* taking the parent, unlike a `child_type` reference.
#[derive(Clone)]
pub enum Target {
    Root,
    Resource(String),
    Parent(String),
    ParentOf(String),
}

impl Target {
    /// The request field that names the target. The root has none.
    pub(crate) fn path(&self) -> Option<&String> {
        match self {
            Self::Root => None,
            Self::Resource(path) | Self::Parent(path) | Self::ParentOf(path) => Some(path),
        }
    }

    pub(crate) fn is_root(&self) -> bool {
        matches!(self, Self::Root)
    }

    pub(crate) fn is_resource(&self) -> bool {
        matches!(self, Self::Resource(_))
    }

    pub(crate) fn is_same(&self, other: &Target) -> bool {
        match (self, other) {
            (Self::Root, Self::Root) => true,
            (Self::Resource(a), Self::Resource(b))
            | (Self::Parent(a), Self::Parent(b))
            | (Self::ParentOf(a), Self::ParentOf(b)) => *a == *b,
            _ => false,
        }
    }

    /// A derived parent still depends on the original request field.
    pub(crate) fn same_field(&self, other: &Target) -> bool {
        match (self.path(), other.path()) {
            (Some(left), Some(right)) => left == right,
            (None, None) => true,
            _ => false,
        }
    }
}

/// Where a permission is checked and which names may bind there.
#[derive(Clone)]
pub struct Binding {
    pub(crate) target: Target,
    pub(crate) patterns: Vec<Pattern>,
    pub(crate) per_item: bool,
    pub(crate) wildcard_variables: Vec<String>,
}

/// The prefix up to the expanded field in a validated target or condition.
/// `a.b[]` expands `a.b`. `a.b.[]` fails field-path parsing at registration.
pub(crate) fn repeated_container(path: &str) -> Option<String> {
    let bytes = path.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'[' && bytes[i + 1] == b']' {
            let (head, _) = path.split_at(i);
            return Some(String::from(head));
        }
        i += 1;
    }
    None
}

impl Binding {
    /// How to locate the target in the request.
    pub fn target(&self) -> &Target {
        &self.target
    }
    /// Patterns of the supplied name, before deriving a parent.
    pub fn patterns(&self) -> &[Pattern] {
        &self.patterns
    }
    /// Whether the requirement applies independently to each item.
    pub fn is_per_item(&self) -> bool {
        self.per_item
    }
    /// Parent ID variables that permit `-` in this request.
    pub fn wildcard_variables(&self) -> &[String] {
        &self.wildcard_variables
    }

    /// Even a root permission can be checked once per child request.
    pub(crate) fn container(&self) -> String {
        if let Some(path) = self.target.path()
            && let Some(field) = repeated_container(path)
        {
            return field;
        }
        String::from("requests")
    }

    /// Patterns of the authorization target in grant space. A `ParentOf`
    /// binding locates the supplied child name with `patterns` and checks
    /// its derived parent against the parent patterns.
    pub(crate) fn target_patterns(&self) -> Vec<Pattern> {
        if !matches!(self.target, Target::ParentOf(_)) {
            return self.patterns.clone();
        }
        crate::domain::parents(&self.patterns)
    }
}

/// One permission that must hold whenever its condition is active.
#[derive(Clone)]
pub struct Requirement {
    pub(crate) permission: Permission,
    pub(crate) binding: Binding,
    pub(crate) condition: Option<String>,
}

impl Requirement {
    /// The required operation.
    pub fn permission(&self) -> &Permission {
        &self.permission
    }
    /// The target to check.
    pub fn binding(&self) -> &Binding {
        &self.binding
    }
    /// Boolean request path that activates this check, or `None` if unconditional.
    pub fn condition(&self) -> Option<&str> {
        match &self.condition {
            Some(field) => Some(field.as_str()),
            None => None,
        }
    }
}

/// A standard AIP method shape, even when permissions are declared explicitly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Standard {
    Get,
    List,
    Create,
    Update,
    Delete,
    BatchGet,
    BatchCreate,
    BatchUpdate,
    BatchDelete,
}

impl Standard {
    /// The methods whose requests carry the resource's own fields.
    pub(crate) fn writes_fields(self) -> bool {
        matches!(
            self,
            Self::Create | Self::Update | Self::BatchCreate | Self::BatchUpdate
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) enum Write {
    Create,
    Update,
    Replace,
}

pub(crate) struct Writer {
    pub operation: Write,
    pub body: String,
    pub binding: Binding,
    pub shape: Shape,
    pub upsert_declared: bool,
}

/// The writable part of a resource. Each message type appears once, however
/// many field paths reach it: listing the paths instead doubles the work for
/// every level of a message that names the next one twice, and never ends for
/// a recursive one. Types are in breadth-first order from the resource at
/// index zero, and fields in declaration order, which is the guard order.
pub(crate) struct Shape {
    pub messages: Vec<Vec<WriteField>>,
}

/// Immutable guard metadata for one field of a writer.
pub struct WriteField {
    pub(crate) name: String,
    /// The message a write can continue into: the field's own type, or the
    /// element or map value type of a collection. An excluded field has
    /// none, because nothing below it is ever written.
    pub(crate) child: Option<usize>,
    pub(crate) collection: bool,
    pub(crate) excluded: bool,
    pub(crate) oneof: Option<String>,
    pub(crate) guard: Option<Permission>,
}

impl WriteField {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn child(&self) -> Option<usize> {
        self.child
    }
    pub fn is_collection(&self) -> bool {
        self.collection
    }
    /// Can this field participate in this method's write set? Resource
    /// identifiers still bind an Update, but neither they nor output-only
    /// fields can be changed by a mask. This does not replace validation
    /// of immutable fields or other resource-specific constraints.
    pub fn is_writable(&self) -> bool {
        !self.excluded
    }
    pub fn oneof(&self) -> Option<&str> {
        match &self.oneof {
            Some(name) => Some(name),
            None => None,
        }
    }
    pub fn guard(&self) -> Option<&Permission> {
        self.guard.as_ref()
    }
}

impl Shape {
    pub(crate) fn guards(&self) -> Vec<Permission> {
        let mut guards = Vec::new();
        for message in self.messages.iter() {
            for member in message.iter() {
                if let Some(guard) = &member.guard {
                    guards.push(guard.clone());
                }
            }
        }
        guards
    }

    pub(crate) fn member(&self, message: usize, name: &String) -> Option<&WriteField> {
        if message >= self.messages.len() {
            return None;
        }
        for member in self.messages[message].iter() {
            if member.name == *name {
                return Some(member);
            }
        }
        None
    }
}

/// Physical shape is independent of the permissions declared on the RPC.
/// A root permission on a BatchGet does not make the item names optional.
pub struct Address {
    pub(crate) operation: Standard,
    pub(crate) resource_type: String,
    pub(crate) binding: Binding,
}

impl Address {
    /// The method's standard operation.
    pub fn operation(&self) -> Standard {
        self.operation
    }
    /// The type of the resource acted on.
    pub fn resource_type(&self) -> &str {
        &self.resource_type
    }
    /// Where the resource or its parent is named.
    pub fn binding(&self) -> &Binding {
        &self.binding
    }
}

/// Whether the service root is the only parent these patterns allow.
pub(crate) fn only_root(patterns: &[Pattern]) -> bool {
    for pattern in patterns {
        if !pattern.atoms.is_empty() {
            return false;
        }
    }
    !patterns.is_empty()
}

/// What the items of one repeated request field share.
pub struct Batch {
    pub(crate) items: String,
    pub(crate) parent: Option<Binding>,
    /// Batch fields that the child request also declares. Their values count
    /// for every item (§4.2).
    pub(crate) hoisted: Vec<String>,
    pub(crate) partial: PartialSuccess,
    /// The field in which a BatchCreate item chooses its resource ID.
    pub(crate) item_id: Option<String>,
    /// The error message when no item of a partial batch succeeds. Empty for
    /// an atomic batch.
    pub(crate) all_failed: String,
}

impl Batch {
    /// The repeated field that supplies result indices.
    pub fn items_field(&self) -> &str {
        &self.items
    }
    /// Top-level parent check, when the request declares one.
    pub fn parent(&self) -> Option<&Binding> {
        self.parent.as_ref()
    }
    /// Fields that may be specified on the batch or its items. A request with
    /// two different values is invalid, but the handler must compare what two
    /// messages other than masks hold, and two floating-point numbers in JSON.
    pub fn hoisted_fields(&self) -> &[String] {
        &self.hoisted
    }
    /// Whether items may succeed separately.
    pub fn partial_success(&self) -> PartialSuccess {
        self.partial
    }
}

/// The shared interpretation of one local or imported RPC.
pub struct Method {
    pub(crate) rpc: String,
    pub(crate) input: String,
    pub(crate) disposition: Disposition,
    pub(crate) effect: MethodEffect,
    pub(crate) requirements: Vec<Requirement>,
    pub(crate) address: Option<Address>,
    pub(crate) batch: Option<Batch>,
    pub(crate) item_filter: Option<Permission>,
    pub(crate) server_streaming: bool,
    pub(crate) writer: Option<Writer>,
}

impl Method {
    /// The writable field graph for this method, rooted at element zero.
    /// Follow a field's child index rather than recursively expanding types.
    pub fn writable_fields(&self) -> &[Vec<WriteField>] {
        match &self.writer {
            Some(writer) => &writer.shape.messages,
            None => &[],
        }
    }
    /// Full `package.Service/Method` identifier, without a leading slash.
    pub fn rpc(&self) -> &str {
        &self.rpc
    }
    /// Qualified protobuf request message name.
    pub fn input_type(&self) -> &str {
        &self.input
    }
    /// Which policy governs the call.
    pub fn disposition(&self) -> &Disposition {
        &self.disposition
    }
    /// Static classification used for consent and read-only credentials.
    pub fn effect(&self) -> MethodEffect {
        self.effect
    }
    /// Declarative checks in order. For nondeclarative methods consult
    /// [`Self::disposition`]; an empty slice never proves access.
    pub fn requirements(&self) -> &[Requirement] {
        &self.requirements
    }
    /// Physical address when the RPC has a standard shape.
    pub fn address(&self) -> Option<&Address> {
        self.address.as_ref()
    }
    /// Shared batch fields, if any.
    pub fn batch(&self) -> Option<&Batch> {
        self.batch.as_ref()
    }
    /// The check a Search handler must apply before paging.
    pub fn item_filter(&self) -> Option<&Permission> {
        self.item_filter.as_ref()
    }
    /// Whether the authorization check gates opening a response stream.
    pub fn is_server_streaming(&self) -> bool {
        self.server_streaming
    }

    /// The target that a refusal is about first, and the type it is checked
    /// for (§4.3): those of the standard shape, or else of the first
    /// requirement. No access class outranks another.
    pub(crate) fn addressed(&self) -> Option<(&Target, &String)> {
        if let Some(address) = &self.address {
            return Some((&address.binding.target, &address.resource_type));
        }
        if self.requirements.is_empty() {
            return None;
        }
        let first = &self.requirements[0];
        Some((&first.binding.target, &first.permission.resource_type))
    }

    /// The permission that a refusal names if no requirement explains it, as
    /// for an unbindable call. A method may declare an independent or a
    /// conditional requirement first, and neither is the one for its address.
    pub(crate) fn primary_key(&self) -> String {
        if let Some((target, resource_type)) = self.addressed() {
            for requirement in self.requirements.iter() {
                if requirement.condition.is_none()
                    && requirement.permission.resource_type == *resource_type
                    && requirement.binding.target.is_same(target)
                {
                    return requirement.permission.key.clone();
                }
            }
        }
        if self.requirements.is_empty() {
            String::new()
        } else {
            self.requirements[0].permission.key.clone()
        }
    }

    /// Whether the RPC has this AIP shape, whatever permissions it declares.
    pub(crate) fn is_standard(&self, operation: Standard) -> bool {
        match &self.address {
            Some(address) => address.operation == operation,
            None => false,
        }
    }

    /// A hypothetical Get or List for disclosure has just the address
    /// field. It cannot borrow that name to satisfy an independent input.
    pub(crate) fn observes(&self, ty: &str, operation: Standard) -> bool {
        if !matches!(&self.disposition, Disposition::Requirements) {
            return false;
        }
        let Some(address) = &self.address else {
            return false;
        };
        if address.operation != operation || address.resource_type != ty {
            return false;
        }
        if self.item_filter.is_some() || self.batch.is_some() {
            return false;
        }
        let mut checked = false;
        for requirement in self.requirements.iter() {
            if requirement.condition.is_some() {
                continue;
            }
            if !requirement.binding.target.is_root()
                && !requirement
                    .binding
                    .target
                    .same_field(&address.binding.target)
            {
                return false;
            }
            checked = true;
        }
        checked
    }
}

/// A local or referenced resource declaration.
#[derive(Clone)]
pub struct Resource {
    pub(crate) message: String,
    pub(crate) service: String,
    pub(crate) noun: String,
    pub(crate) name_field: String,
    pub(crate) resource_type: String,
    pub(crate) plural: String,
    pub(crate) patterns: Vec<Pattern>,
}

impl Resource {
    /// The full AIP-123 type.
    pub fn resource_type(&self) -> &str {
        &self.resource_type
    }
    /// The prefix used to form permission keys.
    pub fn plural(&self) -> &str {
        &self.plural
    }
    /// Each declared pathway to a resource of this type.
    pub fn patterns(&self) -> &[Pattern] {
        &self.patterns
    }

    // An intermediate even-depth prefix denotes a parent. A final
    // singleton literal is a resource even at odd depth.
    fn has_resource_at(&self, name: &Name) -> bool {
        let depth = name.segments().len();
        for pattern in self.patterns.iter() {
            if pattern.reaches(name) && (depth == pattern.atoms.len() || depth % 2 == 0) {
                return true;
            }
        }
        false
    }

    fn has_collection_at(&self, name: &Name) -> bool {
        for pattern in self.patterns.iter() {
            if name.segments().len() < pattern.atoms.len() && pattern.reaches(name) {
                return true;
            }
        }
        false
    }
}

/// A permission and the union of all its binding domains.
pub struct Key {
    pub(crate) permission: Permission,
    pub(crate) patterns: Vec<Pattern>,
}

impl Key {
    /// The unique operation identified by this key.
    pub fn permission(&self) -> &Permission {
        &self.permission
    }
    /// Patterns at which some method may check the permission.
    pub fn patterns(&self) -> &[Pattern] {
        &self.patterns
    }
    /// Can this permission be checked at or below `scope`?
    pub fn reaches(&self, scope: &Name) -> bool {
        for pattern in self.patterns.iter() {
            if pattern.reaches(scope) {
                return true;
            }
        }
        false
    }

    /// Is `scope` structurally compatible with some binding pattern? This
    /// checks the binding hierarchy without requiring a legal completion.
    pub(crate) fn prefix_compatible(&self, scope: &Name) -> bool {
        for pattern in self.patterns.iter() {
            if pattern.prefix_compatible(scope) {
                return true;
            }
        }
        false
    }
}

/// Exactly one logical API, including its sibling services and imports.
pub struct Catalog {
    pub(crate) selected: String,
    pub(crate) service: Option<String>,
    pub(crate) resources: Vec<Resource>,
    pub(crate) methods: Vec<Method>,
    pub(crate) keys: Vec<Key>,
    pub(crate) schema: Schema,
}

impl Catalog {
    /// Fully qualified protobuf entry point, not the logical API name.
    pub fn service_symbol(&self) -> &str {
        &self.selected
    }
    /// Logical API name used by context queries. Only a pure handler-policy
    /// service with no local resources can omit this name.
    pub fn api_service(&self) -> Option<&str> {
        match &self.service {
            Some(name) => Some(name),
            None => None,
        }
    }

    /// Local resources of all siblings and the imports their methods reference.
    pub fn resources(&self) -> &[Resource] {
        &self.resources
    }

    /// Local and imported RPCs, including unimplemented ones.
    pub fn methods(&self) -> &[Method] {
        &self.methods
    }

    /// All permissions with a binding domain in this API.
    pub fn keys(&self) -> &[Key] {
        &self.keys
    }

    /// Look up an RPC by its fully qualified `package.Service/Method` path.
    pub fn method(&self, rpc: &str) -> Option<&Method> {
        for method in self.methods() {
            if method.rpc == rpc {
                return Some(method);
            }
        }
        None
    }

    /// Look up a display key such as `widgets.list`.
    pub fn key(&self, name: &str) -> Option<&Key> {
        for key in self.keys() {
            if key.permission.key == name {
                return Some(key);
            }
        }
        None
    }

    /// Local non-represented parents are resources too, but a collection
    /// prefix is not an admissible anchor or grant site.
    pub fn is_resource(&self, name: &Name) -> bool {
        if name.is_root() {
            return false;
        }
        for resource in self.resources.iter() {
            if resource.has_resource_at(name) {
                return true;
            }
        }
        false
    }

    /// A collection ends at an odd-depth literal followed by an ID slot.
    /// Registration excludes a singleton with that same spelling.
    pub fn is_collection(&self, name: &Name) -> bool {
        if name.segments().len() % 2 == 0 {
            return false;
        }
        for resource in self.resources.iter() {
            if resource.has_collection_at(name) {
                return true;
            }
        }
        false
    }
}
