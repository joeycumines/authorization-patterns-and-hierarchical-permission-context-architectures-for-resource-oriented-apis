//! Field Guard metadata extraction and build-time validation (§4.5).
//!
//! A resource field may carry `(authz.v1.field)` to require an operation on
//! every standard write that includes or clears it. Parsing stays here so
//! registration can validate the entire descriptor set before constructing
//! method writers and catalog keys. Each helper keeps a single loop level so
//! the bounded Aeneas extraction treats every early return uniformly.

use super::schema::imports::annotation;
use super::schema::{Column, Message, Schema};
use super::{AccessClass, Key, Permission, RegistrationError as Error, Resource};
use crate::descriptor::{Shape, WriteField};
use crate::wire::Value;
use alloc::string::String;
use alloc::vec::Vec;

fn unpack_behaviors(bytes: &[u8]) -> Result<Vec<u64>, Error> {
    let mut out = Vec::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let (_, rest) = bytes.split_at(offset);
        match crate::wire::varint(rest) {
            Ok((width, value)) => {
                out.push(value);
                offset += width;
            }
            Err(_) => return Err(Error::MalformedDescriptor),
        }
    }
    Ok(out)
}

fn append_values(out: &mut Vec<u64>, values: &[u64]) {
    let mut i = 0;
    while i < values.len() {
        out.push(values[i]);
        i += 1;
    }
}

fn behaviors(column: &Column) -> Result<Vec<u64>, Error> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < column.options.fields.len() {
        let field = &column.options.fields[i];
        if field.number == 1052 {
            match &field.value {
                Value::Varint(value) => out.push(*value),
                Value::Bytes(bytes) => {
                    let parsed = unpack_behaviors(bytes)?;
                    append_values(&mut out, &parsed);
                }
                _ => {}
            }
        }
        i += 1;
    }
    Ok(out)
}

fn has_behavior(column: &Column, wanted: u64) -> Result<bool, Error> {
    let values = behaviors(column)?;
    let mut i = 0;
    while i < values.len() {
        if values[i] == wanted {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}

pub(super) fn output_only(column: &Column) -> Result<bool, Error> {
    has_behavior(column, 3)
}

pub(super) fn identifier(column: &Column) -> Result<bool, Error> {
    has_behavior(column, 8)
}

struct FieldAuthz {
    class: AccessClass,
    operation: String,
    explicit_only: bool,
}

fn field_authz(schema: &Schema, file: usize, column: &Column) -> Result<Option<FieldAuthz>, Error> {
    if schema.core_client {
        return Ok(None);
    }
    let Some(number) = schema.tags.field else {
        // A server configured without Field Guards must not silently drop
        // annotations that the writer actually uses.
        for extension in schema.extensions.iter() {
            if extension.symbol == super::qualified(&schema.extension_package, "field")
                && column.options.has_bytes(extension.field.number)
            {
                return Err(Error::InvalidExtension);
            }
        }
        return Ok(None);
    };
    let record = annotation(file, &column.options, number, &schema.annotators.field)?;
    let Some(record) = record else {
        return Ok(None);
    };
    super::record::Annotation::Guard.check(&record)?;
    let class = match record.number(1) {
        1 => AccessClass::Update,
        2 => AccessClass::Admin,
        _ => return Err(Error::InvalidField),
    };
    let operation = record.string(2)?;
    if !super::geometry::lower_camel(&operation) {
        return Err(Error::InvalidField);
    }
    Ok(Some(FieldAuthz {
        class,
        operation,
        explicit_only: record.number(3) != 0,
    }))
}

fn permission_for(authz: &FieldAuthz, resource: &Resource) -> Result<Permission, Error> {
    if resource.plural.is_empty() {
        return Err(Error::ConflictingPlural);
    }
    Ok(Permission {
        key: super::qualified(&resource.plural, &authz.operation),
        resource_type: resource.resource_type.clone(),
        operation: authz.operation.clone(),
        class: authz.class,
        explicit_only: authz.explicit_only,
    })
}

fn direct_targets(schema: &Schema, message_name: &String) -> Result<Vec<String>, Error> {
    let Some(message) = schema.message(message_name) else {
        return Err(Error::UnresolvedType);
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < message.fields.len() {
        let column = &message.fields[i];
        if column.kind == 11 {
            let Some(name) = &column.type_name else {
                return Err(Error::InvalidField);
            };
            if schema.message(name).is_none() {
                return Err(Error::UnresolvedType);
            }
            out.push(name.clone());
        }
        i += 1;
    }
    Ok(out)
}

fn extend_texts(target: &mut Vec<String>, values: &[String]) {
    let mut i = 0;
    while i < values.len() {
        target.push(values[i].clone());
        i += 1;
    }
}

fn is_recursive(schema: &Schema, message_name: &String) -> Result<bool, Error> {
    let mut queue = direct_targets(schema, message_name)?;
    let mut seen: Vec<String> = Vec::new();
    let mut i = 0;
    while i < queue.len() {
        let current = queue[i].clone();
        i += 1;
        if current == *message_name {
            return Ok(true);
        }
        if !seen.contains(&current) {
            seen.push(current.clone());
            let next = direct_targets(schema, &current)?;
            extend_texts(&mut queue, &next);
        }
    }
    Ok(false)
}

fn collect_writable_target(
    schema: &Schema,
    column: &Column,
    reachable: &mut Vec<String>,
) -> Result<(), Error> {
    if column.kind == 11 && !output_only(column)? {
        let Some(target) = &column.type_name else {
            return Err(Error::InvalidField);
        };
        if schema.message(target).is_none() {
            return Err(Error::UnresolvedType);
        }
        if !reachable.contains(target) {
            reachable.push(target.clone());
        }
    }
    Ok(())
}

fn extend_writable_messages(
    schema: &Schema,
    message: &Message,
    reachable: &mut Vec<String>,
) -> Result<(), Error> {
    let mut j = 0;
    while j < message.fields.len() {
        collect_writable_target(schema, &message.fields[j], reachable)?;
        j += 1;
    }
    Ok(())
}

fn push_resource_message(reachable: &mut Vec<String>, message: &String) {
    if message.is_empty() {
        return;
    }
    super::push_unique_text(reachable, message);
}

fn collect_resource_messages(resources: &[Resource]) -> Vec<String> {
    let mut reachable: Vec<String> = Vec::new();
    let mut i = 0;
    while i < resources.len() {
        let message = resources[i].message.clone();
        push_resource_message(&mut reachable, &message);
        i += 1;
    }
    reachable
}

pub(super) fn writable_messages(
    schema: &Schema,
    resources: &[Resource],
) -> Result<Vec<String>, Error> {
    let mut reachable = collect_resource_messages(resources);
    let mut at = 0;
    while at < reachable.len() {
        let name = reachable[at].clone();
        at += 1;
        let Some(message) = schema.message(&name) else {
            return Err(Error::UnresolvedType);
        };
        extend_writable_messages(schema, message, &mut reachable)?;
    }
    Ok(reachable)
}

pub(super) fn validate_guard_column(
    schema: &Schema,
    message: &Message,
    column: &Column,
    reachable: &[String],
) -> Result<(), Error> {
    if field_authz(schema, message.file, column)?.is_some() {
        if output_only(column)? || identifier(column)? {
            return Err(Error::InvalidField);
        }
        if !reachable.contains(&message.name) {
            return Err(Error::InvalidField);
        }
        if is_recursive(schema, &message.name)? {
            return Err(Error::InvalidField);
        }
    }
    Ok(())
}

fn validate_guard_message(
    schema: &Schema,
    message: &Message,
    reachable: &[String],
) -> Result<(), Error> {
    let mut j = 0;
    while j < message.fields.len() {
        validate_guard_column(schema, message, &message.fields[j], reachable)?;
        j += 1;
    }
    Ok(())
}

/// Reject guards on unwritable, identifier, unreachable, or recursive fields.
pub(super) fn validate(schema: &Schema, resources: &[Resource]) -> Result<(), Error> {
    let reachable = writable_messages(schema, resources)?;
    let mut i = 0;
    while i < schema.messages.len() {
        validate_guard_message(schema, &schema.messages[i], &reachable)?;
        i += 1;
    }
    Ok(())
}

/// The index of a message type in the shape, reserving the next one when the
/// type is new. `names` doubles as the queue of types still to be read.
fn intern(names: &mut Vec<String>, name: &String) -> usize {
    let mut i = 0;
    while i < names.len() {
        if names[i] == *name {
            return i;
        }
        i += 1;
    }
    names.push(name.clone());
    i
}

/// The message type that a written field leads into. A map leads to its
/// value type; the entry message itself is a wire artifact.
fn written_type<'a>(schema: &'a Schema, column: &'a Column) -> Result<Option<&'a String>, Error> {
    if column.kind != 11 {
        return Ok(None);
    }
    let Some(name) = &column.type_name else {
        return Err(Error::InvalidField);
    };
    let Some(target) = schema.message(name) else {
        return Err(Error::UnresolvedType);
    };
    if !target.map_entry {
        return Ok(Some(name));
    }
    let Some(value) = target.field(2) else {
        return Err(Error::InvalidField);
    };
    // A guard on the synthetic value field would name no writable path.
    if field_authz(schema, target.file, value)?.is_some() {
        return Err(Error::InvalidField);
    }
    if value.kind != 11 {
        return Ok(None);
    }
    let Some(name) = &value.type_name else {
        return Err(Error::InvalidField);
    };
    if schema.message(name).is_none() {
        return Err(Error::UnresolvedType);
    }
    Ok(Some(name))
}

// AIP-133 ignores the name in a Create body. AIP-203 accepts it as
// identity on Update, not as a mutable value. Older resources can
// declare the name field without annotating it IDENTIFIER.
fn excluded_from_writes(
    resource: &Resource,
    message: &Message,
    column: &Column,
) -> Result<bool, Error> {
    if output_only(column)? || identifier(column)? {
        return Ok(true);
    }
    Ok(message.name == resource.message && column.name == resource.name_field)
}

fn member(
    schema: &Schema,
    resource: &Resource,
    message: &Message,
    column: &Column,
    names: &mut Vec<String>,
) -> Result<WriteField, Error> {
    let excluded = excluded_from_writes(resource, message, column)?;
    let guard = match field_authz(schema, message.file, column)? {
        Some(authz) => {
            if excluded {
                return Err(Error::InvalidField);
            }
            Some(permission_for(&authz, resource)?)
        }
        None => None,
    };
    let child = match written_type(schema, column)? {
        Some(name) if !excluded => Some(intern(names, name)),
        _ => None,
    };
    Ok(WriteField {
        name: column.name.clone(),
        child,
        collection: column.repeated,
        excluded,
        oneof: column.real_oneof.clone(),
        guard,
    })
}

fn members(
    schema: &Schema,
    resource: &Resource,
    message: &Message,
    names: &mut Vec<String>,
) -> Result<Vec<WriteField>, Error> {
    let mut members = Vec::new();
    for column in message.fields.iter() {
        members.push(member(schema, resource, message, column, names)?);
    }
    Ok(members)
}

/// Read the writable shape of one resource message type.
pub(super) fn shape(schema: &Schema, resource: &Resource) -> Result<Shape, Error> {
    let mut messages: Vec<Vec<WriteField>> = Vec::new();
    let mut names: Vec<String> = Vec::new();
    if !resource.message.is_empty() {
        names.push(resource.message.clone());
    }
    let mut at = 0;
    while at < names.len() {
        let Some(message) = schema.message(&names[at]) else {
            return Err(Error::UnresolvedType);
        };
        messages.push(members(schema, resource, message, &mut names)?);
        at += 1;
    }
    Ok(Shape { messages })
}

/// Whether a write to this resource can need a guard checked.
pub(super) fn guarded(schema: &Schema, resource: &Resource) -> Result<bool, Error> {
    Ok(!shape(schema, resource)?.guards().is_empty())
}

fn same_permission(left: &Permission, right: &Permission) -> bool {
    left.key == right.key
        && left.resource_type == right.resource_type
        && left.class == right.class
        && left.explicit_only == right.explicit_only
}

fn add_guard_definition(out: &mut Vec<Permission>, guard: &Permission) -> Result<(), Error> {
    let mut k = 0;
    while k < out.len() {
        if out[k].key == guard.key {
            if !same_permission(&out[k], guard) {
                return Err(Error::ConflictingPermission);
            }
            return Ok(());
        }
        k += 1;
    }
    out.push(guard.clone());
    Ok(())
}

fn add_guard_definitions(out: &mut Vec<Permission>, shape: &Shape) -> Result<(), Error> {
    for guard in shape.guards().iter() {
        add_guard_definition(out, guard)?;
    }
    Ok(())
}

/// All writable guard definitions across the descriptor set, checked for
/// agreement even when no standard writer supplies a binding domain.
pub(super) fn definitions(
    schema: &Schema,
    resources: &[Resource],
) -> Result<Vec<Permission>, Error> {
    let mut out: Vec<Permission> = Vec::new();
    let mut i = 0;
    while i < resources.len() {
        add_guard_definitions(&mut out, &shape(schema, &resources[i])?)?;
        i += 1;
    }
    Ok(out)
}

fn check_guard_against_keys(guard: &Permission, keys: &[Key]) -> Result<(), Error> {
    let mut j = 0;
    while j < keys.len() {
        if keys[j].permission.key == guard.key && !same_permission(&keys[j].permission, guard) {
            return Err(Error::ConflictingPermission);
        }
        j += 1;
    }
    Ok(())
}

pub(super) fn check_against_keys(definitions: &[Permission], keys: &[Key]) -> Result<(), Error> {
    let mut i = 0;
    while i < definitions.len() {
        check_guard_against_keys(&definitions[i], keys)?;
        i += 1;
    }
    Ok(())
}
