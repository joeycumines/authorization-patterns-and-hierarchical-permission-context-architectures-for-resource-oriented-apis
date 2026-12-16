//! Field Guard metadata extraction and build-time validation (§4.5).
//!
//! A resource field may carry `(authz.v1.field)` to require an operation on
//! every standard write that includes or clears it. Parsing stays here so
//! registration can validate the entire descriptor set before constructing
//! method writers and catalog keys. Each helper keeps a single loop level so
//! the bounded Aeneas extraction treats every early return uniformly.

use super::schema::{Column, Message, Schema};
use super::{AccessClass, Key, Permission, RegistrationError as Error, Resource};
use crate::Text;
use crate::guards::Field;
use crate::wire::Value;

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
    operation: Text,
    explicit_only: bool,
}

fn field_authz(schema: &Schema, file: usize, column: &Column) -> Result<Option<FieldAuthz>, Error> {
    let record = schema.annotation(
        file,
        &column.options,
        b"google.protobuf.FieldOptions",
        51003,
        b"authz.v1.FieldAuthz",
    )?;
    let Some(record) = record else {
        return Ok(None);
    };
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
        key: resource.plural.qualified(&authz.operation),
        resource_type: resource.resource_type.clone(),
        operation: authz.operation.clone(),
        class: authz.class,
        explicit_only: authz.explicit_only,
    })
}

fn direct_targets(schema: &Schema, message_name: &Text) -> Result<Vec<Text>, Error> {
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

fn text_contains(values: &[Text], item: &Text) -> bool {
    let mut i = 0;
    while i < values.len() {
        if values[i] == *item {
            return true;
        }
        i += 1;
    }
    false
}

fn extend_texts(target: &mut Vec<Text>, values: &[Text]) {
    let mut i = 0;
    while i < values.len() {
        target.push(values[i].clone());
        i += 1;
    }
}

fn is_recursive(schema: &Schema, message_name: &Text) -> Result<bool, Error> {
    let mut queue = direct_targets(schema, message_name)?;
    let mut seen: Vec<Text> = Vec::new();
    let mut i = 0;
    while i < queue.len() {
        let current = queue[i].clone();
        i += 1;
        if current == *message_name {
            return Ok(true);
        }
        if !text_contains(&seen, &current) {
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
    reachable: &mut Vec<Text>,
) -> Result<(), Error> {
    if column.kind == 11 && !output_only(column)? {
        let Some(target) = &column.type_name else {
            return Err(Error::InvalidField);
        };
        if schema.message(target).is_none() {
            return Err(Error::UnresolvedType);
        }
        if !text_contains(reachable, target) {
            reachable.push(target.clone());
        }
    }
    Ok(())
}

fn extend_writable_messages(
    schema: &Schema,
    message: &Message,
    reachable: &mut Vec<Text>,
) -> Result<(), Error> {
    let mut j = 0;
    while j < message.fields.len() {
        collect_writable_target(schema, &message.fields[j], reachable)?;
        j += 1;
    }
    Ok(())
}

fn push_unique_text(out: &mut Vec<Text>, value: &Text) {
    if !text_contains(out, value) {
        out.push(value.clone());
    }
}

fn push_resource_message(reachable: &mut Vec<Text>, message: &Text) {
    if message.is_empty() {
        return;
    }
    push_unique_text(reachable, message);
}

fn collect_resource_messages(resources: &[Resource]) -> Vec<Text> {
    let mut reachable: Vec<Text> = Vec::new();
    let mut i = 0;
    while i < resources.len() {
        let message = resources[i].message.clone();
        push_resource_message(&mut reachable, &message);
        i += 1;
    }
    reachable
}

fn writable_messages(schema: &Schema, resources: &[Resource]) -> Result<Vec<Text>, Error> {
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

fn validate_guard_column(
    schema: &Schema,
    message: &Message,
    column: &Column,
    reachable: &[Text],
) -> Result<(), Error> {
    if field_authz(schema, message.file, column)?.is_some() {
        if output_only(column)? || identifier(column)? {
            return Err(Error::InvalidField);
        }
        if !text_contains(reachable, &message.name) {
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
    reachable: &[Text],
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

fn push_path(prefix: &Text, name: &Text) -> Text {
    let mut bytes = prefix.as_bytes().to_vec();
    if !bytes.is_empty() && bytes[bytes.len() - 1] != b'.' {
        bytes.push(b'.');
    }
    bytes.extend_from_slice(name.as_bytes());
    match Text::parse(&bytes) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn star_prefix(prefix: &Text) -> Text {
    let mut bytes = prefix.as_bytes().to_vec();
    bytes.extend_from_slice(b".*");
    match Text::parse(&bytes) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn push_writer_child(
    schema: &Schema,
    column: &Column,
    target: &Message,
    target_name: &Text,
    path: &Text,
    work: &mut Vec<(Text, Text)>,
) -> Result<(), Error> {
    if is_recursive(schema, target_name)? {
        return Ok(());
    }
    if target.map_entry {
        if let Some(value) = target.field(2) {
            if value.kind == 11 {
                let Some(value_name) = &value.type_name else {
                    return Err(Error::InvalidField);
                };
                if schema.message(value_name).is_none() {
                    return Err(Error::UnresolvedType);
                }
                if field_authz(schema, target.file, value)?.is_some() {
                    return Err(Error::InvalidField);
                }
                work.push((value_name.clone(), star_prefix(path)));
            } else if field_authz(schema, target.file, value)?.is_some() {
                return Err(Error::InvalidField);
            }
        }
    } else if column.repeated {
        work.push((target_name.clone(), star_prefix(path)));
    } else {
        let child = push_path(path, &Text::from(""));
        work.push((target_name.clone(), child));
    }
    Ok(())
}

fn message_target_info(schema: &Schema, column: &Column) -> Result<(Text, bool), Error> {
    if column.kind != 11 {
        return Ok((Text::from(""), false));
    }
    let name = match &column.type_name {
        Some(name) => name.clone(),
        None => return Err(Error::InvalidField),
    };
    let entry = match schema.message(&name) {
        Some(target) => target.map_entry,
        None => return Err(Error::UnresolvedType),
    };
    let is_map = column.repeated && entry;
    Ok((name, is_map))
}

fn process_writer_field(
    schema: &Schema,
    resource: &Resource,
    message: &Message,
    column: &Column,
    prefix: &Text,
    fields: &mut Vec<Field>,
    work: &mut Vec<(Text, Text)>,
) -> Result<(), Error> {
    let is_output_only = output_only(column)?;
    let is_identifier = identifier(column)?;
    let path = push_path(prefix, &column.name);
    let guard = match field_authz(schema, message.file, column)? {
        Some(authz) => {
            if is_output_only || is_identifier {
                return Err(Error::InvalidField);
            }
            Some(permission_for(&authz, resource)?)
        }
        None => None,
    };
    let is_message = column.kind == 11;
    let (target_name_text, is_map) = message_target_info(schema, column)?;
    fields.push(Field {
        path: path.clone(),
        message: is_message,
        collection: column.repeated,
        map: is_map,
        output_only: is_output_only,
        oneof: column.real_oneof.clone(),
        guard,
    });
    if is_message && !is_output_only {
        let target_name = target_name_text.clone();
        let Some(target) = schema.message(&target_name) else {
            return Err(Error::UnresolvedType);
        };
        push_writer_child(schema, column, target, &target_name, &path, work)?;
    }
    Ok(())
}

fn process_writer_message(
    schema: &Schema,
    resource: &Resource,
    message: &Message,
    prefix: &Text,
    fields: &mut Vec<Field>,
    work: &mut Vec<(Text, Text)>,
) -> Result<(), Error> {
    let mut j = 0;
    while j < message.fields.len() {
        process_writer_field(
            schema,
            resource,
            message,
            &message.fields[j],
            prefix,
            fields,
            work,
        )?;
        j += 1;
    }
    Ok(())
}

/// Build the flattened writable-path metadata for one resource message type.
pub(super) fn fields_for(schema: &Schema, resource: &Resource) -> Result<Vec<Field>, Error> {
    let mut fields: Vec<Field> = Vec::new();
    if resource.message.is_empty() {
        return Ok(fields);
    }
    let empty = Text::from("");
    let mut work: Vec<(Text, Text)> = Vec::new();
    work.push((resource.message.clone(), empty));
    let mut at = 0;
    while at < work.len() {
        let message_name = work[at].0.clone();
        let prefix = work[at].1.clone();
        at += 1;
        let Some(message) = schema.message(&message_name) else {
            return Err(Error::UnresolvedType);
        };
        process_writer_message(schema, resource, message, &prefix, &mut fields, &mut work)?;
    }
    Ok(fields)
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

fn collect_field_definitions(fields: &[Field], out: &mut Vec<Permission>) -> Result<(), Error> {
    let mut j = 0;
    while j < fields.len() {
        if let Some(guard) = &fields[j].guard {
            add_guard_definition(out, guard)?;
        }
        j += 1;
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
        let fields = fields_for(schema, &resources[i])?;
        collect_field_definitions(&fields, &mut out)?;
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
