//! The server, never the client, assigns descriptor versions (§4.2).

use crate::Pattern;
use crate::descriptor::{
    AccessClass, Address, Batch, Binding, Catalog, Disposition, Key, Method, MethodEffect,
    PartialSuccess, Permission, Requirement, Resource, Standard, Target, Write, WriteField, Writer,
};
use alloc::{string::String, vec::Vec};

/// Opaque RFC 7232 ETag over the interpreted catalog's semantic content.
/// Every semantic edit to service, resources, keys, methods, bindings,
/// requirements, dispositions, effects, filters, batches or guards
/// changes the quoted entity-tag.
pub fn descriptor_etag(catalog: &Catalog) -> String {
    let mut out = Vec::new();
    out.extend_from_slice(b"v1");
    match &catalog.service {
        Some(service) => {
            out.push(b'S');
            push_len_prefixed(&mut out, service.as_bytes());
        }
        None => out.push(b'-'),
    }
    push_etag_resources(&mut out, &catalog.resources);
    push_etag_keys(&mut out, &catalog.keys);
    push_etag_methods(&mut out, &catalog.methods);
    quoted_etag(&out)
}

fn hex_digit(value: u8) -> u8 {
    if value < 10 {
        b'0' + value
    } else {
        b'a' + (value - 10)
    }
}

fn quoted_etag(canonical: &[u8]) -> String {
    let mut out = Vec::new();
    out.push(b'"');
    let mut i = 0;
    while i < canonical.len() {
        let b = canonical[i];
        if b >= 0x21 && b <= 0x7e && b != b'"' && b != b'%' && b != b',' {
            out.push(b);
        } else {
            out.push(b'%');
            out.push(hex_digit(b / 16));
            out.push(hex_digit(b % 16));
        }
        i += 1;
    }
    out.push(b'"');
    match String::from_utf8(out) {
        Ok(value) => value,
        Err(_) => String::from("\"v1\""),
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

fn push_etag_class(out: &mut Vec<u8>, class: AccessClass) {
    out.push(match class {
        AccessClass::Read => b'r',
        AccessClass::Create => b'c',
        AccessClass::Update => b'u',
        AccessClass::Delete => b'd',
        AccessClass::Admin => b'a',
        AccessClass::Execute => b'x',
    });
}

fn push_etag_permission(out: &mut Vec<u8>, permission: &Permission) {
    push_len_prefixed(out, permission.key.as_bytes());
    push_len_prefixed(out, permission.resource_type.as_bytes());
    push_len_prefixed(out, permission.operation.as_bytes());
    push_etag_class(out, permission.class);
    out.push(if permission.explicit_only { b'1' } else { b'0' });
}

fn push_etag_binding(out: &mut Vec<u8>, binding: &Binding) {
    match &binding.target {
        Target::Root => out.push(b'R'),
        Target::Resource(path) => {
            out.push(b'X');
            push_len_prefixed(out, path.as_bytes());
        }
        Target::Parent(path) => {
            out.push(b'P');
            push_len_prefixed(out, path.as_bytes());
        }
        Target::ParentOf(path) => {
            out.push(b'Q');
            push_len_prefixed(out, path.as_bytes());
        }
    }
    push_etag_patterns(out, &binding.patterns);
    out.push(if binding.per_item { b'1' } else { b'0' });
    push_usize_dec(out, binding.wildcard_variables.len());
    out.push(b'(');
    let mut i = 0;
    while i < binding.wildcard_variables.len() {
        push_len_prefixed(out, binding.wildcard_variables[i].as_bytes());
        i += 1;
    }
    out.push(b')');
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
        push_len_prefixed(out, r.message.as_bytes());
        push_len_prefixed(out, r.service.as_bytes());
        push_len_prefixed(out, r.noun.as_bytes());
        push_len_prefixed(out, r.name_field.as_bytes());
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
        push_etag_permission(out, &req.permission);
        push_etag_binding(out, &req.binding);
        match &req.condition {
            Some(condition) => {
                out.push(b'C');
                push_len_prefixed(out, condition.as_bytes());
            }
            None => out.push(b'-'),
        }
        i += 1;
    }
    out.push(b']');
}

fn push_etag_keys(out: &mut Vec<u8>, keys: &[Key]) {
    out.push(b'K');
    push_usize_dec(out, keys.len());
    out.push(b'[');
    let mut i = 0;
    while i < keys.len() {
        let key = &keys[i];
        push_etag_permission(out, &key.permission);
        push_etag_patterns(out, &key.patterns);
        i += 1;
    }
    out.push(b']');
}

fn push_etag_writer(out: &mut Vec<u8>, writer: &Option<Writer>) {
    let Some(writer) = writer else {
        out.push(b'-');
        return;
    };
    out.push(match writer.operation {
        Write::Create => b'C',
        Write::Update => b'U',
        Write::Replace => b'R',
    });
    out.push(if writer.upsert_declared { b'1' } else { b'0' });
    push_len_prefixed(out, writer.body.as_bytes());
    push_etag_binding(out, &writer.binding);
    push_usize_dec(out, writer.shape.messages.len());
    for message in writer.shape.messages.iter() {
        push_usize_dec(out, message.len());
        out.push(b'{');
        for member in message.iter() {
            push_etag_member(out, member);
        }
        out.push(b'}');
    }
}

fn push_etag_member(out: &mut Vec<u8>, member: &WriteField) {
    push_len_prefixed(out, member.name.as_bytes());
    out.push(if member.collection { b'c' } else { b'1' });
    out.push(if member.excluded { b'o' } else { b'w' });
    if let Some(child) = member.child {
        out.push(b'm');
        push_usize_dec(out, child);
        out.push(b';');
    } else {
        out.push(b's');
    }
    if let Some(oneof) = &member.oneof {
        out.push(b'1');
        push_len_prefixed(out, oneof.as_bytes());
    } else {
        out.push(b'0');
    }
    if let Some(guard) = &member.guard {
        out.push(b'g');
        push_etag_permission(out, guard);
    } else {
        out.push(b'-');
    }
}

fn push_etag_disposition(out: &mut Vec<u8>, disposition: &Disposition) {
    match disposition {
        Disposition::Requirements => out.push(b'Q'),
        Disposition::HandlerPolicy(name) => {
            out.push(b'H');
            push_len_prefixed(out, name.as_bytes());
        }
        Disposition::Unimplemented => out.push(b'I'),
        Disposition::Undeclared => out.push(b'U'),
    }
}

fn push_etag_item_filter(out: &mut Vec<u8>, filter: &Option<Permission>) {
    match filter {
        Some(permission) => {
            out.push(b'F');
            push_etag_permission(out, permission);
        }
        None => out.push(b'-'),
    }
}

fn push_etag_batch(out: &mut Vec<u8>, batch: &Option<Batch>) {
    let Some(batch) = batch else {
        out.push(b'-');
        return;
    };
    out.push(b'B');
    push_len_prefixed(out, batch.items.as_bytes());
    match &batch.parent {
        Some(binding) => {
            out.push(b'P');
            push_etag_binding(out, binding);
        }
        None => out.push(b'-'),
    }
    push_usize_dec(out, batch.hoisted.len());
    out.push(b'(');
    let mut i = 0;
    while i < batch.hoisted.len() {
        push_len_prefixed(out, batch.hoisted[i].as_bytes());
        i += 1;
    }
    out.push(b')');
    out.push(match batch.partial {
        PartialSuccess::Never => b'N',
        PartialSuccess::Always => b'A',
        PartialSuccess::RequestSelected => b'Q',
    });
    match &batch.item_id {
        Some(name) => {
            out.push(b'I');
            push_len_prefixed(out, name.as_bytes());
        }
        None => out.push(b'-'),
    }
    push_len_prefixed(out, batch.all_failed.as_bytes());
}

fn push_etag_address(out: &mut Vec<u8>, address: &Option<Address>) {
    let Some(address) = address else {
        out.push(b'-');
        return;
    };
    out.push(b'A');
    out.push(match address.operation {
        Standard::Get => b'g',
        Standard::List => b'l',
        Standard::Create => b'c',
        Standard::Update => b'u',
        Standard::Delete => b'd',
        Standard::BatchGet => b'G',
        Standard::BatchCreate => b'C',
        Standard::BatchUpdate => b'U',
        Standard::BatchDelete => b'D',
    });
    push_len_prefixed(out, address.resource_type.as_bytes());
    push_etag_binding(out, &address.binding);
}

fn push_etag_methods(out: &mut Vec<u8>, methods: &[Method]) {
    out.push(b'M');
    push_usize_dec(out, methods.len());
    out.push(b'[');
    let mut i = 0;
    while i < methods.len() {
        let m = &methods[i];
        push_len_prefixed(out, m.rpc.as_bytes());
        push_len_prefixed(out, m.input.as_bytes());
        push_etag_disposition(out, &m.disposition);
        out.push(match m.effect {
            MethodEffect::ReadOnly => b'R',
            MethodEffect::Mutating => b'W',
            MethodEffect::Destructive => b'D',
            MethodEffect::Unknown => b'U',
        });
        out.push(if m.server_streaming { b'S' } else { b'U' });
        push_etag_requirements(out, &m.requirements);
        push_etag_item_filter(out, &m.item_filter);
        push_etag_batch(out, &m.batch);
        push_etag_address(out, &m.address);
        push_etag_writer(out, &m.writer);
        i += 1;
    }
    out.push(b']');
}
