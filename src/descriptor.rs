//! The service interpretation (§4.2). Only registration constructs a catalog.
//! Method bindings retain their source fields even when several methods
//! contribute patterns to the same permission key.

use crate::{Name, Pattern, Text};

pub(crate) mod geometry;
mod record;
mod register;
pub(crate) mod schema;
pub(crate) use schema::Schema;

/// Why the descriptors could not form a trusted service catalog.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegistrationError {
    TooLarge,
    TooManyFields,
    TooDeep,
    MalformedDescriptor,
    InvalidUtf8,
    InvalidMetamodel,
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
    ConflictingPlural,
    MissingDeclaration,
    AmbiguousDeclaration,
    InvalidMethodShape,
    InvalidReference,
    InvalidExtension,
    InvalidWildcard,
    ConflictingPermission,
    TooManyMethods,
    TooManyResources,
    TooManyPatterns,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessClass {
    Read,
    Create,
    Update,
    Delete,
    Admin,
    Execute,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodEffect {
    ReadOnly,
    Mutating,
    Destructive,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartialSuccess {
    Never,
    Always,
    RequestSelected,
}

#[derive(Clone)]
pub enum Disposition {
    Requirements,
    HandlerPolicy(Text),
    Unimplemented,
    Undeclared,
}

#[derive(Clone)]
pub struct Permission {
    pub key: Text,
    pub resource_type: Text,
    pub operation: Text,
    pub class: AccessClass,
    pub explicit_only: bool,
}

/// A derived parent starts with a resource name. It must be resolved or
/// widened *before* taking the parent, unlike a `child_type` reference.
#[derive(Clone)]
pub enum Target {
    Root,
    Resource(Text),
    Parent(Text),
    ParentOf(Text),
}

#[derive(Clone)]
pub struct Binding {
    pub target: Target,
    pub patterns: Vec<Pattern>,
    pub per_item: bool,
    pub wildcard_variables: Vec<Text>,
}

#[derive(Clone)]
pub struct Requirement {
    pub permission: Permission,
    pub binding: Binding,
    pub condition: Option<Text>,
}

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

/// Physical shape is independent of the permissions declared on the RPC.
/// A root permission on a BatchGet does not make the item names optional.
pub struct Address {
    pub operation: Standard,
    pub resource_type: Text,
    pub binding: Binding,
}

pub struct Batch {
    pub items: Text,
    pub parent: Option<Binding>,
    pub hoisted: Vec<Text>,
    pub partial: PartialSuccess,
}

pub struct Method {
    pub rpc: Text,
    pub input: Text,
    pub disposition: Disposition,
    pub effect: MethodEffect,
    pub requirements: Vec<Requirement>,
    pub address: Option<Address>,
    pub batch: Option<Batch>,
    pub item_filter: Option<Permission>,
    pub server_streaming: bool,
    pub(crate) writer: Option<crate::guards::Writer>,
}

#[derive(Clone)]
pub struct Resource {
    pub(crate) message: Text,
    pub(crate) service: Text,
    pub(crate) noun: Text,
    pub(crate) name_field: Text,
    pub resource_type: Text,
    pub plural: Text,
    pub patterns: Vec<Pattern>,
}

impl Resource {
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
}

pub struct Key {
    pub permission: Permission,
    pub patterns: Vec<Pattern>,
}

impl Key {
    pub fn reaches(&self, scope: &Name) -> bool {
        for pattern in self.patterns.iter() {
            if pattern.reaches(scope) {
                return true;
            }
        }
        false
    }
}

/// Exactly one logical API, including its sibling services and imports.
pub struct Catalog {
    pub(crate) service: Option<Text>,
    pub(crate) resources: Vec<Resource>,
    pub(crate) methods: Vec<Method>,
    pub(crate) keys: Vec<Key>,
    pub(crate) schema: Schema,
}

impl Catalog {
    pub fn service(&self) -> Option<&Text> {
        self.service.as_ref()
    }

    pub fn methods(&self) -> &[Method] {
        &self.methods
    }

    pub fn keys(&self) -> &[Key] {
        &self.keys
    }

    /// Look up an RPC by its fully qualified `package.Service/Method` path.
    pub fn method(&self, rpc: &str) -> Option<&Method> {
        self.lookup(rpc.as_bytes())
    }

    pub(crate) fn lookup(&self, rpc: &[u8]) -> Option<&Method> {
        for method in self.methods() {
            if method.rpc.is(rpc) {
                return Some(method);
            }
        }
        None
    }

    pub fn key(&self, name: &str) -> Option<&Key> {
        for key in self.keys() {
            if key.permission.key.is(name.as_bytes()) {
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
}
