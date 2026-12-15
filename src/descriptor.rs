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

    /// Canonical, injective descriptor ETag over the interpreted catalog's
    /// semantic content (service, resources, methods, requirements, and keys).
    pub fn etag(&self) -> Text {
        let mut out = Vec::new();
        out.extend_from_slice(b"v1:");
        if let Some(service) = &self.service {
            push_len_prefixed(&mut out, service.as_bytes());
        } else {
            out.push(b'-');
        }
        push_etag_resources(&mut out, &self.resources);
        push_etag_methods(&mut out, &self.methods);
        match Text::parse(&out) {
            Ok(text) => text,
            Err(_) => Text::from("v1:invalid"),
        }
    }
}

fn push_usize_dec(out: &mut Vec<u8>, mut value: usize) {
    if value == 0 {
        out.push(b'0');
        return;
    }
    let mut digits = Vec::new();
    let mut steps = 0usize;
    while value > 0 && steps < 24 {
        digits.push(b'0' + (value % 10) as u8);
        value /= 10;
        steps += 1;
    }
    let mut i = digits.len();
    while i > 0 {
        i -= 1;
        out.push(digits[i]);
    }
}

fn push_len_prefixed(out: &mut Vec<u8>, bytes: &[u8]) {
    push_usize_dec(out, bytes.len());
    out.push(b':');
    out.extend_from_slice(bytes);
    out.push(b';');
}

fn push_etag_pattern(out: &mut Vec<u8>, pattern: &Pattern) {
    push_usize_dec(out, pattern.atoms.len());
    out.push(b'(');
    let mut i = 0;
    while i < pattern.atoms.len() {
        match &pattern.atoms[i] {
            crate::Atom::Literal(seg) => {
                out.push(b'L');
                push_len_prefixed(out, seg.as_bytes());
            }
            crate::Atom::Id(var) => {
                out.push(b'V');
                push_len_prefixed(out, var.as_bytes());
            }
        }
        i += 1;
    }
    out.push(b')');
}

fn push_etag_patterns(out: &mut Vec<u8>, patterns: &[Pattern]) {
    push_usize_dec(out, patterns.len());
    out.push(b'[');
    let mut i = 0;
    while i < patterns.len() {
        push_etag_pattern(out, &patterns[i]);
        i += 1;
    }
    out.push(b']');
}

fn push_etag_resources(out: &mut Vec<u8>, resources: &[Resource]) {
    out.push(b'R');
    push_usize_dec(out, resources.len());
    out.push(b'[');
    let mut i = 0;
    while i < resources.len() {
        let r = &resources[i];
        push_len_prefixed(out, r.resource_type.as_bytes());
        push_len_prefixed(out, r.plural.as_bytes());
        push_etag_patterns(out, &r.patterns);
        i += 1;
    }
    out.push(b']');
}

fn push_etag_requirements(out: &mut Vec<u8>, reqs: &[Requirement]) {
    push_usize_dec(out, reqs.len());
    out.push(b'[');
    let mut i = 0;
    while i < reqs.len() {
        let req = &reqs[i];
        push_len_prefixed(out, req.permission.key.as_bytes());
        out.push(match req.permission.class {
            AccessClass::Read => b'r',
            AccessClass::Create => b'c',
            AccessClass::Update => b'u',
            AccessClass::Delete => b'd',
            AccessClass::Admin => b'a',
            AccessClass::Execute => b'x',
        });
        out.push(if req.permission.explicit_only {
            b'1'
        } else {
            b'0'
        });
        i += 1;
    }
    out.push(b']');
}

fn push_etag_methods(out: &mut Vec<u8>, methods: &[Method]) {
    out.push(b'M');
    push_usize_dec(out, methods.len());
    out.push(b'[');
    let mut i = 0;
    while i < methods.len() {
        let m = &methods[i];
        push_len_prefixed(out, m.rpc.as_bytes());
        out.push(match m.effect {
            MethodEffect::ReadOnly => b'R',
            MethodEffect::Mutating => b'W',
            MethodEffect::Destructive => b'D',
            MethodEffect::Unknown => b'U',
        });
        out.push(if m.server_streaming { b'S' } else { b'U' });
        push_etag_requirements(out, &m.requirements);
        i += 1;
    }
    out.push(b']');
}
