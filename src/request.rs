//! Decoding and binding for both `authorize` and `offer` (§§4.2–4.5).
//! The decoder preserves field presence. Binding keeps failed targets and
//! original item positions so validation cannot hide a policy denial.

use crate::descriptor::schema::Schema;
use crate::descriptor::{Binding, Method, Permission, Target};
use crate::{Atom, Name, Pattern, Text};

mod binary;
mod json;

pub enum Body {
    Protobuf(Vec<u8>),
    ProtoJson(Vec<u8>),
}

pub struct Call {
    pub rpc: Text,
    pub body: Body,
}

impl Call {
    pub fn protobuf(rpc: &str, body: Vec<u8>) -> Self {
        Self {
            rpc: Text::from(rpc),
            body: Body::Protobuf(body),
        }
    }

    pub fn proto_json(rpc: &str, body: Vec<u8>) -> Self {
        Self {
            rpc: Text::from(rpc),
            body: Body::ProtoJson(body),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    TooLarge,
    TooManyItems,
    Malformed,
    InvalidUtf8,
    InvalidMask,
    UnknownType,
}

/// Binary and JSON converge here, after protobuf presence, oneof selection
/// and message merging. Message references index `rows`; row zero is the
/// root. Neither parsing nor dropping a deeply nested frame needs recursion.
pub(crate) struct Message {
    pub rows: Vec<Row>,
}

pub(crate) struct Row {
    pub fields: Vec<Field>,
    pub unknown: bool,
}

pub(crate) struct Field {
    pub name: Text,
    pub values: Vec<Value>,
    pub populated: bool,
    oneof: Option<Text>,
    /// Includes unrecognized CLOSED enum values and duplicate map entries.
    occurrences: usize,
}

pub(crate) enum Value {
    Bytes(Vec<u8>),
    Word(u64),
    Message(usize),
}

impl Method {
    /// Physical request entries, before deduplication or dropping unknown
    /// enum values. The smaller limit applies only to the outer batch.
    fn item_limit(&self, row: usize, field: &Text) -> usize {
        if row == 0
            && let Some(batch) = &self.batch
            && batch.items == *field
        {
            return 1000;
        }
        10_000
    }
}

impl Row {
    pub fn field(&self, name: &[u8]) -> Option<&Field> {
        for field in self.fields.iter() {
            if !field.values.is_empty() && field.name.is(name) {
                return Some(field);
            }
        }
        None
    }

    fn string(&self, name: &Text) -> Result<Text, DecodeError> {
        let Some(field) = self.field(name.as_bytes()) else {
            return Ok(Text::from(""));
        };
        if field.values.len() != 1 {
            return Err(DecodeError::Malformed);
        }
        let Value::Bytes(bytes) = &field.values[0] else {
            return Err(DecodeError::Malformed);
        };
        match Text::parse(bytes) {
            Ok(value) => Ok(value),
            Err(_) => Err(DecodeError::InvalidUtf8),
        }
    }

    fn bind(&self, binding: &Binding) -> Result<(Text, Address), DecodeError> {
        let path = match &binding.target {
            Target::Root => return Ok((Text::from(""), Address::Concrete(Name::root()))),
            Target::Resource(path) | Target::Parent(path) | Target::ParentOf(path) => path,
        };
        let supplied = self.string(path)?;
        let address = locate(binding, &supplied);
        Ok((supplied, address))
    }
}

fn allowed(variables: &[Text], name: &Text) -> bool {
    for variable in variables {
        if *variable == *name {
            return true;
        }
    }
    false
}

/// Restrict a declared pattern to the exact literal segments supplied by
/// the caller. Only authorized wildcard positions may stay variable.
fn restrict(pattern: &Pattern, parts: &[Text], variables: &[Text]) -> Option<Pattern> {
    if parts.len() != pattern.atoms.len() {
        return None;
    }
    let mut atoms = Vec::new();
    for part in parts {
        let atom = &pattern.atoms[atoms.len()];
        if part.is(b"-") {
            let Atom::Id(variable) = atom else {
                return None;
            };
            if !allowed(variables, variable) {
                return None;
            }
            atoms.push(atom.clone());
        } else {
            if !crate::name::valid_segment(part.as_bytes()) {
                return None;
            }
            if let Atom::Literal(literal) = atom {
                if *literal != *part {
                    return None;
                }
            }
            atoms.push(Atom::Literal(part.clone()));
        }
    }
    Some(Pattern { atoms })
}

fn locate(binding: &Binding, supplied: &Text) -> Address {
    if supplied.as_bytes().len() > 65_536 {
        return Address::Unbound;
    }
    if supplied.is_empty() {
        if matches!(binding.target, Target::Parent(_)) {
            return root_parent(&binding.patterns);
        }
        return Address::Unbound;
    }
    if let Ok(name) = Name::parse(supplied.as_bytes()) {
        return concrete(&binding.patterns, name);
    }
    let parts = supplied.parts();
    for pattern in binding.patterns.iter() {
        if let Some(range) = restrict(pattern, &parts, &binding.wildcard_variables) {
            return Address::Wildcard(range);
        }
    }
    Address::Unbound
}

fn concrete(patterns: &[Pattern], name: Name) -> Address {
    for pattern in patterns {
        if pattern.matches(&name) {
            return Address::Concrete(name);
        }
    }
    Address::Unbound
}

fn root_parent(patterns: &[Pattern]) -> Address {
    for pattern in patterns {
        if pattern.atoms.is_empty() {
            return Address::Concrete(Name::root());
        }
    }
    Address::Unbound
}

pub(crate) fn bind(schema: &Schema, method: &Method, body: &Body) -> Result<Plan, DecodeError> {
    let message = match body {
        Body::Protobuf(bytes) => binary::decode(schema, method, bytes)?,
        Body::ProtoJson(bytes) => json::decode(schema, method, bytes)?,
    };
    let row = &message.rows[0];
    let mut operation = Vec::new();
    for requirement in method.requirements.iter() {
        let (supplied, address) = row.bind(&requirement.binding)?;
        operation.push(Check {
            permission: requirement.permission.clone(),
            target: requirement.binding.target.clone(),
            supplied,
            address,
        });
    }
    Ok(Plan {
        operation,
        items: Vec::new(),
        parent: None,
        partial: false,
        allow_missing: false,
        validate_only: false,
        invalid: false,
    })
}

pub(crate) enum Address {
    Unbound,
    Concrete(Name),
    Wildcard(Pattern),
}

/// The address is still the source resource for a `ParentOf` check.
/// Diagnosis uses only `supplied`, never the result of resolution.
pub(crate) struct Check {
    pub permission: Permission,
    pub target: Target,
    pub supplied: Text,
    pub address: Address,
}

pub(crate) struct Item {
    pub checks: Vec<Check>,
    pub address: Address,
    pub invalid: bool,
}

pub(crate) struct Plan {
    pub operation: Vec<Check>,
    pub items: Vec<Item>,
    pub parent: Option<Address>,
    pub partial: bool,
    pub allow_missing: bool,
    pub validate_only: bool,
    pub invalid: bool,
}
