//! Decoding and binding for both `authorize` and `offer` (§§4.2–4.5).
//! The decoder preserves field presence. Binding keeps failed targets and
//! original item positions so validation cannot hide a policy denial.

use crate::alias::{self, Aliases};
use crate::descriptor::schema::Schema;
use crate::descriptor::{
    Batch, Binding, Catalog, Method, Permission, Requirement, Standard, Target,
};
use crate::descriptor::{Write, Writer, repeated_container};
use crate::domain::same_patterns;
use crate::guards::{BatchMask, Selection};
use crate::{Atom, Name, Pattern};
use alloc::string::String;
use alloc::vec::Vec;

mod binary;
mod gateway;
mod json;
pub use gateway::{Gateway, GatewayError, GatewayRequest, HttpMethod};

/// The transport's encoding of a single RPC message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Protobuf,
    ProtoJson,
}

/// Untrusted, borrowed wire input. Neither authentication facts nor
/// resolutions belong in this envelope.
#[derive(Clone, Copy)]
pub struct Call<'a> {
    pub rpc: &'a str,
    pub encoding: Encoding,
    pub body: &'a [u8],
}

impl<'a> Call<'a> {
    /// Borrow a binary request, without copying or parsing the body.
    pub fn protobuf(rpc: &'a str, body: &'a [u8]) -> Self {
        Self {
            rpc,
            encoding: Encoding::Protobuf,
            body,
        }
    }

    /// Copy the request.
    pub fn to_encoded(&self) -> EncodedCall {
        EncodedCall {
            rpc: String::from(self.rpc),
            encoding: self.encoding,
            body: self.body.to_vec(),
        }
    }

    /// Borrow raw ProtoJSON bytes, including possibly invalid UTF-8.
    pub fn proto_json(rpc: &'a str, body: &'a [u8]) -> Self {
        Self {
            rpc,
            encoding: Encoding::ProtoJson,
            body,
        }
    }
}

/// An encoded message held across a transport or task boundary.
#[derive(Clone)]
pub struct EncodedCall {
    pub rpc: String,
    pub encoding: Encoding,
    pub body: Vec<u8>,
}

impl EncodedCall {
    /// Hand the same request bytes to the client or the server.
    pub fn as_call(&self) -> Call<'_> {
        Call {
            rpc: &self.rpc,
            encoding: self.encoding,
            body: &self.body,
        }
    }
}

use crate::wire::DecodeError;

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
    pub name: String,
    pub values: Vec<Value>,
    pub populated: bool,
    oneof: Option<String>,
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
    fn item_limit(&self, row: usize, field: &String) -> usize {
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
            if !field.values.is_empty() && crate::name::equal(field.name.as_bytes(), name) {
                return Some(field);
            }
        }
        None
    }

    fn string(&self, name: &String) -> Result<String, DecodeError> {
        let Some(field) = self.field(name.as_bytes()) else {
            return Ok(String::new());
        };
        if field.values.len() != 1 {
            return Err(DecodeError::Malformed);
        }
        let Value::Bytes(bytes) = &field.values[0] else {
            return Err(DecodeError::Malformed);
        };
        match String::from_utf8(bytes.to_vec()) {
            Ok(value) => Ok(value),
            Err(_) => Err(DecodeError::InvalidUtf8),
        }
    }
}

/// Restrict a declared pattern to the exact literal segments supplied by
/// the caller. Only authorized wildcard positions may stay variable.
fn restrict(pattern: &Pattern, parts: &[String], variables: &[String]) -> Option<Pattern> {
    if parts.len() != pattern.atoms.len() {
        return None;
    }
    let mut atoms = Vec::new();
    for part in parts {
        let atom = &pattern.atoms[atoms.len()];
        if matches!(part.as_str(), "-") {
            let Atom::Id(variable) = atom else {
                return None;
            };
            if !variables.contains(variable) {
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

fn locate(binding: &Binding, supplied: &String) -> Address {
    if supplied.len() > 65_536 {
        return Address::Unbound;
    }
    if supplied.is_empty() {
        if matches!(binding.target, Target::Parent(_)) {
            return root_parent(&binding.patterns);
        }
        return Address::Unbound;
    }
    if let Ok(name) = Name::parse(supplied) {
        return concrete(&binding.patterns, name);
    }
    let parts = crate::name::parts(supplied);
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

fn parent_of_address(address: &Address, patterns: &[Pattern]) -> Address {
    match address {
        Address::Concrete(name) => {
            let parent = name.parent();
            for pattern in patterns {
                if pattern.matches(&parent) {
                    return Address::Concrete(parent);
                }
            }
            Address::Unbound
        }
        Address::Wildcard(pattern) => {
            let parent = pattern.parent();
            if !parent.atoms.is_empty() {
                Address::Wildcard(parent)
            } else {
                Address::Unbound
            }
        }
        Address::Missing(ranges) => {
            let mut parents = Vec::new();
            for range in ranges.iter() {
                parents.push(range.parent());
            }
            Address::Missing(parents)
        }
        Address::Unknown => Address::Unknown,
        Address::Unbound => Address::Unbound,
    }
}

fn field_identifier(part: &str) -> String {
    let bytes = part.as_bytes();
    if bytes.len() >= 2 && bytes[bytes.len() - 2] == b'[' && bytes[bytes.len() - 1] == b']' {
        let (head, _) = part.split_at(bytes.len() - 2);
        String::from(head)
    } else {
        String::from(part)
    }
}

fn split_segments(path: &str) -> Vec<String> {
    let mut start = 0;
    let mut end = 0;
    let mut out = Vec::new();
    for &byte in path.as_bytes() {
        if byte == b'.' {
            let (_, tail) = path.split_at(start);
            let (part, _) = tail.split_at(end - start);
            out.push(field_identifier(part));
            start = end + 1;
        }
        end += 1;
    }
    let (_, last) = path.split_at(start);
    out.push(field_identifier(last));
    out
}

fn row_string(message: &Message, start: usize, path: &String) -> Result<String, DecodeError> {
    let segments = split_segments(path);
    if segments.is_empty() {
        return message.rows[start].string(path);
    }
    let rows = path_rows_inclusive(message, start, &segments);
    if rows.len() != 1 {
        return if rows.is_empty() {
            Ok(String::new())
        } else {
            Err(DecodeError::Malformed)
        };
    }
    let row = &message.rows[rows[0]];
    row.string(&segments[segments.len() - 1])
}

fn push_message_children(field: &Field, next: &mut Vec<usize>) {
    let mut k = 0;
    while k < field.values.len() {
        if let Value::Message(child) = field.values[k] {
            next.push(child);
        }
        k += 1;
    }
}

fn step_rows_inclusive(
    message: &Message,
    current: &[usize],
    name: &[u8],
    is_last: bool,
) -> Vec<usize> {
    let mut next = Vec::new();
    let mut j = 0;
    while j < current.len() {
        let row = &message.rows[current[j]];
        if is_last {
            if row.field(name).is_some() {
                next.push(current[j]);
            }
        } else if let Some(field) = row.field(name) {
            push_message_children(field, &mut next);
        }
        j += 1;
    }
    next
}

fn path_rows_inclusive(message: &Message, start: usize, segments: &[String]) -> Vec<usize> {
    let mut current = Vec::new();
    current.push(start);
    let mut i = 0;
    while i < segments.len() {
        let is_last = i + 1 == segments.len();
        current = step_rows_inclusive(message, &current, segments[i].as_bytes(), is_last);
        i += 1;
    }
    current
}

fn condition_true(message: &Message, start: usize, path: &String) -> bool {
    let segments = split_segments(path);
    if segments.is_empty() {
        return false;
    }
    let rows = item_rows_for_path(message, start, &segments);
    for row_index in rows.iter() {
        let row = &message.rows[*row_index];
        if let Some(field) = row.field(segments[segments.len() - 1].as_bytes()) {
            if field.values.len() == 1 {
                if let Value::Word(value) = field.values[0] {
                    if value != 0 {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn item_rows_for_path(message: &Message, start: usize, segments: &[String]) -> Vec<usize> {
    let mut current = Vec::new();
    current.push(start);
    let mut i = 0;
    while i + 1 < segments.len() {
        current = step_rows_inclusive(message, &current, segments[i].as_bytes(), false);
        i += 1;
    }
    current
}

fn parse_text_opt(bytes: &[u8]) -> Option<String> {
    match String::from_utf8(bytes.to_vec()) {
        Ok(value) => Some(value),
        Err(_) => None,
    }
}

fn bytes_match_at(haystack: &[u8], offset: usize, needle: &[u8]) -> bool {
    if offset + needle.len() > haystack.len() {
        return false;
    }
    let mut k = 0;
    while k < needle.len() {
        if haystack[offset + k] != needle[k] {
            return false;
        }
        k += 1;
    }
    true
}

fn item_field(path: &String, container: &String) -> String {
    let raw = path.as_bytes();
    let prefix = container.as_bytes();
    let mut i = 0;
    while i + prefix.len() + 2 <= raw.len() {
        if bytes_match_at(raw, i, prefix)
            && raw[i + prefix.len()] == b'['
            && raw[i + prefix.len() + 1] == b']'
        {
            let mut start = i + prefix.len() + 2;
            if start < raw.len() && raw[start] == b'.' {
                start += 1;
            }
            let (_, tail) = raw.split_at(start);
            return match String::from_utf8(tail.to_vec()) {
                Ok(value) => value,
                Err(_) => String::new(),
            };
        }
        i += 1;
    }
    path.clone()
}

/// The repeated field holding the items. It may sit inside singular messages.
fn container_field<'a>(message: &'a Message, container: &String) -> Option<&'a Field> {
    let parts = split_segments(container);
    let mut row = 0;
    let mut i = 0;
    while i + 1 < parts.len() {
        let Some(field) = message.rows[row].field(parts[i].as_bytes()) else {
            return None;
        };
        let Some(next) = first_message_row(field) else {
            return None;
        };
        row = next;
        i += 1;
    }
    if i >= parts.len() {
        return None;
    }
    message.rows[row].field(parts[i].as_bytes())
}

fn count_items(message: &Message, container: &String) -> usize {
    match container_field(message, container) {
        Some(field) => field.values.len(),
        None => 0,
    }
}

fn is_empty_batch(message: &Message, method: &Method) -> bool {
    match &method.batch {
        Some(batch) => count_items(message, &batch.items) == 0,
        None => false,
    }
}

/// The items to bind. An empty batch binds one blank item, because its
/// hoisted fields still decide which keys its items would require (§4.3).
fn items_to_bind(message: &Message, method: &Method, container: &String) -> usize {
    if let Some(batch) = &method.batch
        && batch.items == *container
        && is_empty_batch(message, method)
    {
        return 1;
    }
    count_items(message, container)
}

fn item_row(message: &Message, container: &String, index: usize) -> Option<usize> {
    let Some(field) = container_field(message, container) else {
        return None;
    };
    if index >= field.values.len() {
        return None;
    }
    match field.values[index] {
        Value::Message(child) => Some(child),
        _ => None,
    }
}

fn scalar_item(message: &Message, container: &String, index: usize) -> Option<String> {
    let Some(field) = container_field(message, container) else {
        return None;
    };
    if index >= field.values.len() {
        return None;
    }
    match &field.values[index] {
        Value::Bytes(bytes) => parse_text_opt(bytes),
        _ => None,
    }
}

fn first_segment_bytes(bytes: &[u8]) -> Vec<u8> {
    let mut top = Vec::new();
    for &b in bytes {
        if b == b'.' || b == b'[' {
            break;
        }
        top.push(b);
    }
    top
}

/// The batch-level path whose value also counts for every item's `path`.
fn hoisted_field(method: &Method, path: &String) -> Option<String> {
    let Some(container) = repeated_container(path) else {
        return None;
    };
    let Some(batch) = &method.batch else {
        return None;
    };
    if batch.items != container {
        return None;
    }
    let item_path = item_field(path, &container);
    let Ok(name) = String::from_utf8(first_segment_bytes(item_path.as_bytes())) else {
        return None;
    };
    if batch.hoisted.contains(&name) {
        Some(item_path)
    } else {
        None
    }
}

fn condition_active(message: &Message, method: &Method, path: &String, index: usize) -> bool {
    if repeated_container(path).is_none() {
        return condition_true(message, 0, path);
    }
    if let Some(top) = hoisted_field(method, path) {
        if condition_true(message, 0, &top) {
            return true;
        }
    }
    let container = match repeated_container(path) {
        Some(value) => value,
        None => String::from("requests"),
    };
    if let Some(row) = item_row(message, &container, index) {
        let item_path = item_field(path, &container);
        return condition_true(message, row, &item_path);
    }
    false
}

fn top_parent_text(message: &Message) -> Option<String> {
    let field = match message.rows[0].field(b"parent") {
        Some(value) => value,
        None => return None,
    };
    field_text(field)
}

/// Whether an empty item parent takes the batch's. Only a BatchCreate item
/// inherits, and only where the batch declares a parent (§4.2).
fn inherits_parent(method: &Method, binding: &Binding) -> bool {
    let Some(batch) = &method.batch else {
        return false;
    };
    if !method.is_standard(Standard::BatchCreate) || batch.parent.is_none() {
        return false;
    }
    match &binding.target {
        Target::Parent(path) => path.as_str() == "requests[].parent",
        _ => false,
    }
}

/// The names one item supplies for a target: its own, and any value the
/// batch hoists. Both are authorized before they are compared (§4.2).
fn item_values(
    message: &Message,
    method: &Method,
    binding: &Binding,
    container: &String,
    index: usize,
    path: &String,
) -> Vec<String> {
    let item_path = item_field(path, container);
    let mut own = String::new();
    if item_path.is_empty() {
        if let Some(value) = scalar_item(message, container, index) {
            own = value;
        }
    } else if let Some(row) = item_row(message, container, index) {
        own = row_string_or_empty(message, row, &item_path);
    }
    let mut values = Vec::new();
    if let Some(top_path) = hoisted_field(method, path) {
        let top = row_string_or_empty(message, 0, &top_path);
        if !top.is_empty() && top != own {
            values.push(top);
        }
    }
    if own.is_empty()
        && inherits_parent(method, binding)
        && let Some(top) = top_parent_text(message)
    {
        own = top;
    }
    if !own.is_empty() || values.is_empty() {
        values.push(own);
    }
    values
}

struct Located {
    address: Address,
    hidden: Option<Address>,
    indirect: bool,
    missing: bool,
}

/// Replace indirect prefixes before locating a name. A name longer than any
/// valid one resolves to nothing it could bind.
fn resolve_name(binding: &Binding, supplied: &String, aliases: Aliases<'_>) -> Located {
    if aliases.is_empty() || supplied.len() > 65_536 {
        return Located {
            address: locate(binding, supplied),
            hidden: None,
            indirect: false,
            missing: false,
        };
    }
    let parts = crate::name::parts(supplied);
    if parts.len() > 256 {
        return Located {
            address: Address::Unbound,
            hidden: None,
            indirect: false,
            missing: false,
        };
    }
    let resolution = alias::resolve(aliases, &parts);
    if !resolution.open.is_empty() {
        return withheld(binding, &resolution);
    }
    let address = if resolution.unknown {
        Address::Unknown
    } else if resolution.missing.is_empty() {
        locate(binding, &alias::join(&resolution.segments))
    } else {
        candidates(
            binding,
            &resolution.segments,
            &resolution.missing,
            matches!(aliases, Aliases::Advisory(_)),
        )
    };
    Located {
        address,
        hidden: None,
        indirect: resolution.indirect,
        missing: !resolution.missing.is_empty(),
    }
}

/// A name the caller may not learn the resolution of. A target outside the
/// binding's domain is no member of it, like a name that found nothing.
fn withheld(binding: &Binding, resolution: &alias::Resolution) -> Located {
    let absent = candidates(binding, &resolution.known, &resolution.open, false);
    if !resolution.missing.is_empty() {
        return Located {
            address: absent,
            hidden: None,
            indirect: true,
            missing: true,
        };
    }
    let address = locate(binding, &alias::join(&resolution.segments));
    if address.is_unbound() {
        return Located {
            address: absent,
            hidden: None,
            indirect: true,
            missing: true,
        };
    }
    Located {
        address,
        hidden: Some(absent),
        indirect: true,
        missing: false,
    }
}

/// The names an unresolved segment could stand for: its siblings in the same
/// collection, or any name at all when it stands elsewhere.
fn candidates(
    binding: &Binding,
    segments: &[String],
    missing: &[usize],
    in_place: bool,
) -> Address {
    let mut widened = Vec::new();
    let mut i = 0;
    let mut gap = 0;
    while i < segments.len() {
        if gap < missing.len() && i == missing[gap] {
            widened.push(String::from("-"));
            gap += 1;
        } else if matches!(segments[i].as_str(), "-")
            || crate::name::valid_segment(segments[i].as_bytes())
        {
            widened.push(segments[i].clone());
        } else {
            return Address::Unbound;
        }
        i += 1;
    }
    let mut ranges = Vec::new();
    for pattern in binding.patterns.iter() {
        if let Some(range) = widen(pattern, &widened, missing, &binding.wildcard_variables) {
            ranges.push(range);
        }
    }
    if ranges.is_empty() {
        if in_place {
            // A hint about an ID in one collection proves nothing about a
            // spelling outside the binding's domain, even under a root grant.
            return Address::Unknown;
        }
        for pattern in binding.patterns.iter() {
            ranges.push(pattern.clone());
        }
    } else if matches!(binding.target, Target::ParentOf(_))
        && missing.len() == 1
        && missing[0] + 1 == segments.len()
    {
        // The last ID disappears on taking the parent. Keep the concrete
        // prefix so an independent create denial remains conclusive.
        return locate(binding, &alias::join(segments));
    }
    Address::Missing(ranges)
}

fn widen(
    pattern: &Pattern,
    segments: &[String],
    missing: &[usize],
    wildcards: &[String],
) -> Option<Pattern> {
    let mut open = wildcards.to_vec();
    for &at in missing {
        if at >= pattern.atoms.len() {
            return None;
        }
        let Atom::Id(variable) = &pattern.atoms[at] else {
            return None;
        };
        open.push(variable.clone());
    }
    restrict(pattern, segments, &open)
}

/// What a requirement checks, given the name its field holds.
fn target_address(binding: &Binding, named: Address) -> Address {
    match &binding.target {
        Target::Root => Address::Concrete(Name::root()),
        Target::ParentOf(_) => {
            parent_of_address(&named, &crate::domain::parents(&binding.patterns))
        }
        Target::Resource(_) | Target::Parent(_) => named,
    }
}

/// What an unknown name in place of a hidden one gives, if the two differ. A
/// name and its target can have one parent, which hides nothing.
fn withheld_address(found: &Address, absent: Address) -> Option<Address> {
    if let (Address::Concrete(target), Address::Concrete(written)) = (found, &absent)
        && *target == *written
    {
        return None;
    }
    Some(absent)
}

fn bind_one(
    _message: &Message,
    binding: &Binding,
    permission: &Permission,
    supplied: &String,
    aliases: Aliases<'_>,
) -> Check {
    let named = resolve_name(binding, supplied, aliases);
    let (indirect, missing) = (named.indirect, named.missing);
    let address = target_address(binding, named.address);
    let hidden = match named.hidden {
        Some(absent) => withheld_address(&address, target_address(binding, absent)),
        None => None,
    };
    Check {
        permission: permission.clone(),
        target: binding.target.clone(),
        reported: permission.key.clone(),
        supplied: supplied.clone(),
        indirect,
        missing,
        address,
        hidden,
    }
}

fn row_string_or_empty(message: &Message, row: usize, path: &String) -> String {
    match row_string(message, row, path) {
        Ok(value) => value,
        Err(_) => String::new(),
    }
}

fn collect_permission(
    message: &Message,
    binding: &Binding,
    permission: &Permission,
    aliases: Aliases<'_>,
) -> Check {
    match &binding.target {
        Target::Root => Check {
            permission: permission.clone(),
            target: Target::Root,
            reported: permission.key.clone(),
            supplied: String::new(),
            indirect: false,
            missing: false,
            address: Address::Concrete(Name::root()),
            hidden: None,
        },
        Target::Resource(path) | Target::Parent(path) | Target::ParentOf(path) => {
            let supplied = row_string_or_empty(message, 0, path);
            bind_one(message, binding, permission, &supplied, aliases)
        }
    }
}

fn ensure_item(items: &mut Vec<Item>, index: usize) -> bool {
    let mut cur = items.len();
    while cur <= index {
        items.push(Item {
            chosen_id: String::new(),
            checks: Vec::new(),
            address: None,
            hidden: false,
            allow_missing: false,
            invalid: false,
        });
        cur += 1;
    }
    true
}

fn bind_item_checks(
    message: &Message,
    method: &Method,
    requirement: &Requirement,
    container: &String,
    index: usize,
    items: &mut Vec<Item>,
    aliases: Aliases<'_>,
) {
    let Some(path) = requirement.binding.target.path() else {
        items[index].checks.push(collect_permission(
            message,
            &requirement.binding,
            &requirement.permission,
            aliases,
        ));
        return;
    };
    let values = item_values(
        message,
        method,
        &requirement.binding,
        container,
        index,
        path,
    );
    for supplied in values.iter() {
        items[index].checks.push(bind_one(
            message,
            &requirement.binding,
            &requirement.permission,
            supplied,
            aliases,
        ));
    }
}

fn requirement_active(
    message: &Message,
    method: &Method,
    requirement: &Requirement,
    index: usize,
) -> bool {
    match &requirement.condition {
        None => true,
        Some(condition) => condition_active(message, method, condition, index),
    }
}

fn collect_requirement(
    message: &Message,
    method: &Method,
    requirement: &Requirement,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: Aliases<'_>,
) {
    if !requirement.binding.per_item {
        if requirement_active(message, method, requirement, 0) {
            operation.push(collect_permission(
                message,
                &requirement.binding,
                &requirement.permission,
                aliases,
            ));
        }
        return;
    }
    let container = requirement.binding.container();
    let count = items_to_bind(message, method, &container);
    if count == 0 {
        // Zero targets never satisfy a requirement (§4.2).
        if requirement_active(message, method, requirement, 0) {
            operation.push(Check {
                permission: requirement.permission.clone(),
                target: requirement.binding.target.clone(),
                reported: requirement.permission.key.clone(),
                supplied: String::new(),
                indirect: false,
                missing: false,
                address: Address::Unbound,
                hidden: None,
            });
        }
        return;
    }
    let mut i = 0;
    while i < count {
        ensure_item(items, i);
        if requirement_active(message, method, requirement, i) {
            bind_item_checks(message, method, requirement, &container, i, items, aliases);
        }
        i += 1;
    }
}

fn any_indirect(checks: &[Check]) -> bool {
    for check in checks {
        if check.indirect {
            return true;
        }
    }
    false
}

/// Naming the derived parent or a guard would show that an indirect name
/// resolved, so the refusal of an upsert names the update alone (§4.3).
fn report_update(method: &Method, checks: &mut Vec<Check>) {
    if !any_indirect(checks) {
        return;
    }
    let key = method.primary_key();
    let mut i = 0;
    while i < checks.len() {
        checks[i].reported = key.clone();
        i += 1;
    }
}

/// Keep a slot for every item, even one that no active permission names.
fn reserve_items(message: &Message, method: &Method, items: &mut Vec<Item>) {
    if let Some(batch) = &method.batch {
        let count = items_to_bind(message, method, &batch.items);
        if count > 0 {
            ensure_item(items, count - 1);
        }
    }
}

/// Bind the names an AIP batch gives its items, whatever its permissions.
fn bind_item_addresses(
    message: &Message,
    method: &Method,
    items: &mut Vec<Item>,
    aliases: Aliases<'_>,
) {
    let Some(address) = &method.address else {
        return;
    };
    if !address.binding.per_item || method.requirements.is_empty() {
        return;
    }
    let container = address.binding.container();
    name_items(
        message,
        method,
        &address.binding,
        &container,
        items,
        aliases,
    );
}

fn name_items(
    message: &Message,
    method: &Method,
    binding: &Binding,
    container: &String,
    items: &mut Vec<Item>,
    aliases: Aliases<'_>,
) {
    let count = items_to_bind(message, method, container);
    let mut i = 0;
    while i < count {
        let (bound, hidden) = item_address(message, method, binding, container, i, aliases);
        name_item(items, i, bound, hidden);
        i += 1;
    }
}

fn name_item(items: &mut Vec<Item>, index: usize, address: Address, hidden: bool) {
    ensure_item(items, index);
    items[index].address = Some(address);
    items[index].hidden = hidden;
}

fn item_address(
    message: &Message,
    method: &Method,
    binding: &Binding,
    container: &String,
    index: usize,
    aliases: Aliases<'_>,
) -> (Address, bool) {
    let Some(path) = binding.target.path() else {
        return (Address::Concrete(Name::root()), false);
    };
    let permission = &method.requirements[0].permission;
    let values = item_values(message, method, binding, container, index, path);
    // The item's own value comes last.
    let own = &values[values.len() - 1];
    let check = bind_one(message, binding, permission, own, aliases);
    (check.address, check.hidden.is_some())
}

fn maybe_push_mask_value(val: &Value, paths: &mut Vec<String>) {
    if let Value::Bytes(bytes) = val {
        if let Ok(text) = String::from_utf8(bytes.to_vec()) {
            paths.push(text);
        }
    }
}

fn append_mask_paths(row: &Row, paths: &mut Vec<String>) {
    if let Some(paths_field) = row.field(b"paths") {
        let mut j = 0;
        while j < paths_field.values.len() {
            maybe_push_mask_value(&paths_field.values[j], paths);
            j += 1;
        }
    }
}

fn mask_from_field(message: &Message, field: &Field) -> Option<Vec<String>> {
    let mut paths = Vec::new();
    let mut saw_mask = false;
    let mut i = 0;
    while i < field.values.len() {
        if let Value::Message(id) = field.values[i] {
            saw_mask = true;
            append_mask_paths(&message.rows[id], &mut paths);
        }
        i += 1;
    }
    if saw_mask { Some(paths) } else { None }
}

/// The message holding the resource a writer stores, if the request has one.
fn resource_row(message: &Message, writer: &Writer, index: usize) -> Option<usize> {
    let mut current = 0;
    let mut body = writer.body.clone();
    if writer.binding.per_item {
        let container = writer_container(&writer.body);
        let Some(item) = item_row(message, &container, index) else {
            return None;
        };
        current = item;
        body = item_field(&writer.body, &container);
    }
    let segments = split_segments(&body);
    let mut i = 0;
    while i < segments.len() {
        let Some(field) = message.rows[current].field(segments[i].as_bytes()) else {
            return None;
        };
        let Some(next) = first_message_row(field) else {
            return None;
        };
        current = next;
        i += 1;
    }
    Some(current)
}

/// The mask a write has of its own, if any.
fn writer_masks(message: &Message, writer: &Writer, index: usize) -> Vec<Vec<String>> {
    let mut masks = Vec::new();
    let own = if writer.binding.per_item {
        item_child_mask(message, &writer_container(&writer.body), index)
    } else {
        match message.rows[0].field(b"update_mask") {
            Some(field) => mask_from_field(message, field),
            None => None,
        }
    };
    if let Some(mask) = own {
        masks.push(mask);
    }
    masks
}

/// Either level asking for an upsert makes the write one.
fn writer_upsert(message: &Message, method: &Method, writer: &Writer, index: usize) -> bool {
    let own = if writer.binding.per_item {
        item_child_allow_missing(message, &writer_container(&writer.body), index)
    } else {
        header_bool(message, b"allow_missing")
    };
    if let Some(true) = own {
        return true;
    }
    is_hoisted(method, b"allow_missing") && flag(message, b"allow_missing")
}

fn writer_container(body: &String) -> String {
    let fallback = String::from("requests");
    match repeated_container(body) {
        Some(value) => value,
        None => fallback,
    }
}

/// The names one write supplies for its target: the same ones a requirement
/// on that target would check.
fn writer_names(message: &Message, method: &Method, writer: &Writer, index: usize) -> Vec<String> {
    let mut names = Vec::new();
    match writer.binding.target.path() {
        None => names.push(String::new()),
        Some(path) if writer.binding.per_item => {
            let container = writer_container(&writer.body);
            return item_values(message, method, &writer.binding, &container, index, path);
        }
        Some(path) => names.push(row_string_or_empty(message, 0, path)),
    }
    names
}

fn join_path_text(prefix: &String, name: &String) -> String {
    let mut bytes = prefix.as_bytes().to_vec();
    if !bytes.is_empty() {
        bytes.push(b'.');
    }
    bytes.extend_from_slice(name.as_bytes());
    match String::from_utf8(bytes) {
        Ok(value) => value,
        Err(_) => String::new(),
    }
}

fn row_has_populated(message: &Message, row: usize) -> bool {
    let mut i = 0;
    while i < message.rows[row].fields.len() {
        if message.rows[row].fields[i].populated {
            return true;
        }
        i += 1;
    }
    false
}

fn first_message_row(field: &Field) -> Option<usize> {
    if field.values.is_empty() {
        return None;
    }
    if let Value::Message(child) = &field.values[0] {
        return Some(*child);
    }
    None
}

/// A populated message that is still to be read: its row, its type in the
/// writer's shape, and the path that leads to it.
struct Populated {
    row: usize,
    message: usize,
    path: String,
}

/// Add the paths a populated field writes, or queue the message holding them.
/// A collection is replaced as a whole. An empty ordinary submessage writes
/// nothing, while an empty oneof member still selects itself (§4.5).
fn collect_populated_field(
    message: &Message,
    field: &Field,
    current: &Populated,
    writer: &Writer,
    queue: &mut Vec<Populated>,
    out: &mut Vec<String>,
) {
    if !field.populated {
        return;
    }
    let Some(member) = writer.shape.member(current.message, &field.name) else {
        return;
    };
    if member.excluded {
        return;
    }
    let path = join_path_text(&current.path, &field.name);
    if !member.collection
        && let Some(child) = member.child
        && let Some(row) = first_message_row(field)
    {
        if row_has_populated(message, row) {
            queue.push(Populated {
                row,
                message: child,
                path,
            });
        } else if member.oneof.is_some() {
            out.push(path);
        }
        return;
    }
    out.push(path);
}

fn collect_populated(message: &Message, row: usize, writer: &Writer) -> Vec<String> {
    let mut out = Vec::new();
    let mut queue = Vec::new();
    queue.push(Populated {
        row,
        message: 0,
        path: String::new(),
    });
    let mut at = 0;
    while at < queue.len() {
        let current = Populated {
            row: queue[at].row,
            message: queue[at].message,
            path: queue[at].path.clone(),
        };
        for field in message.rows[current.row].fields.iter() {
            collect_populated_field(message, field, &current, writer, &mut queue, &mut out);
        }
        at += 1;
    }
    out
}

fn writer_selection(
    message: &Message,
    method: &Method,
    writer: &Writer,
    index: usize,
) -> Selection {
    // A request without the resource populates none of its fields.
    let populated = match resource_row(message, writer, index) {
        Some(row) => collect_populated(message, row, writer),
        None => Vec::new(),
    };
    Selection {
        populated: Some(populated),
        masks: writer_masks(message, writer, index),
        upsert: writer_upsert(message, method, writer, index),
    }
}

/// A guard belongs to the item that triggers it, or else to the request. A
/// partial batch beside a top-level write does not make its guards an item's.
fn push_writer_check(
    writer: &Writer,
    index: usize,
    check: Check,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
) {
    if writer.binding.per_item {
        ensure_item(items, index);
        items[index].checks.push(check);
    } else {
        operation.push(check);
    }
}

fn apply_writer_guards(
    message: &Message,
    writer: &Writer,
    index: usize,
    upsert: bool,
    guards: &[Permission],
    supplied: &String,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: Aliases<'_>,
) {
    let mut j = 0;
    while j < guards.len() {
        let check = bind_one(message, &writer.binding, &guards[j], supplied, aliases);
        push_writer_check(writer, index, check, operation, items);
        if upsert && matches!(writer.operation, Write::Update | Write::Replace) {
            if let Target::Resource(path) = &writer.binding.target {
                let parent_binding = Binding {
                    target: Target::ParentOf(path.clone()),
                    patterns: writer.binding.patterns.clone(),
                    per_item: writer.binding.per_item,
                    wildcard_variables: writer.binding.wildcard_variables.clone(),
                };
                let parent_check =
                    bind_one(message, &parent_binding, &guards[j], supplied, aliases);
                push_writer_check(writer, index, parent_check, operation, items);
            }
        }
        j += 1;
    }
}

fn apply_writer_names(
    message: &Message,
    writer: &Writer,
    index: usize,
    upsert: bool,
    guards: &[Permission],
    names: &[String],
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: Aliases<'_>,
) {
    for supplied in names {
        apply_writer_guards(
            message, writer, index, upsert, guards, supplied, operation, items, aliases,
        );
    }
}

fn writer_item_count(message: &Message, method: &Method, writer: &Writer) -> usize {
    if writer.binding.per_item {
        let container = writer_container(&writer.body);
        items_to_bind(message, method, &container)
    } else {
        1
    }
}

fn apply_writer_step(
    message: &Message,
    method: &Method,
    batch_mask: &BatchMask,
    index: usize,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    selections: &mut Vec<WriteSelection>,
    aliases: Aliases<'_>,
) -> bool {
    let Some(writer) = &method.writer else {
        return false;
    };
    let selection = writer_selection(message, method, writer, index);
    let upsert = selection.upsert;
    let writes = writer.select(&selection, batch_mask);
    selections.push(WriteSelection {
        item: if writer.binding.per_item {
            Some(index)
        } else {
            None
        },
        body: writer.body.clone(),
        populated: selection.populated,
        masks: selection.masks,
        upsert,
        replace: matches!(writer.operation, Write::Replace),
        fields: writes.fields,
    });
    let names = writer_names(message, method, writer, index);
    apply_writer_names(
        message,
        writer,
        index,
        upsert,
        &writes.guards,
        &names,
        operation,
        items,
        aliases,
    );
    if upsert && method.is_standard(Standard::BatchUpdate) {
        ensure_item(items, index);
        report_update(method, &mut items[index].checks);
    }
    writes.invalid
}

/// Add the checks of every write, and mark an item whose own write is
/// malformed. Returns whether a write of the request itself is. A batch mask
/// counts for each item beside the item's own, and both are authorized before
/// they are compared.
fn apply_writer(
    message: &Message,
    method: &Method,
    batch_mask: &Option<Vec<String>>,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    selections: &mut Vec<WriteSelection>,
    aliases: Aliases<'_>,
) -> bool {
    let (count, per_item, shared) = match &method.writer {
        Some(writer) => (
            writer_item_count(message, method, writer),
            writer.binding.per_item,
            writer.read_batch_mask(batch_mask),
        ),
        None => return false,
    };
    let mut invalid = false;
    let mut index = 0;
    while index < count {
        if apply_writer_step(
            message, method, &shared, index, operation, items, selections, aliases,
        ) {
            if per_item {
                ensure_item(items, index);
                items[index].invalid = true;
            } else {
                invalid = true;
            }
        }
        index += 1;
    }
    invalid
}

fn header_bool(message: &Message, name: &[u8]) -> Option<bool> {
    let field = match message.rows[0].field(name) {
        Some(value) => value,
        None => return None,
    };
    if field.values.len() != 1 {
        return None;
    }
    let Value::Word(word) = field.values[0] else {
        return None;
    };
    Some(word != 0)
}

fn has_hoisted_name(names: &[String], target: &[u8]) -> bool {
    let mut i = 0;
    while i < names.len() {
        if crate::name::equal(names[i].as_bytes(), target) {
            return true;
        }
        i += 1;
    }
    false
}

fn is_hoisted(method: &Method, name: &[u8]) -> bool {
    match &method.batch {
        Some(batch) => has_hoisted_name(&batch.hoisted, name),
        None => false,
    }
}

fn hoisted_mask(message: &Message, method: &Method) -> Option<Vec<String>> {
    if !is_hoisted(method, b"update_mask") {
        return None;
    }
    match message.rows[0].field(b"update_mask") {
        Some(field) => mask_from_field(message, field),
        None => None,
    }
}

fn item_child_mask(message: &Message, container: &String, index: usize) -> Option<Vec<String>> {
    let row_index = match item_row(message, container, index) {
        Some(value) => value,
        None => return None,
    };
    let field = match message.rows[row_index].field(b"update_mask") {
        Some(value) => value,
        None => return None,
    };
    mask_from_field(message, field)
}

fn item_child_allow_missing(message: &Message, container: &String, index: usize) -> Option<bool> {
    let row_index = match item_row(message, container, index) {
        Some(value) => value,
        None => return None,
    };
    let field = match message.rows[row_index].field(b"allow_missing") {
        Some(value) => value,
        None => return None,
    };
    if field.values.len() != 1 {
        return None;
    }
    let Value::Word(word) = field.values[0] else {
        return None;
    };
    Some(word != 0)
}

fn all_texts_in(left: &[String], right: &[String]) -> bool {
    let mut i = 0;
    while i < left.len() {
        if !right.contains(&left[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn masks_agree(left: &[String], right: &[String]) -> bool {
    all_texts_in(left, right) && all_texts_in(right, left)
}

fn same_value(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Bytes(a), Value::Bytes(b)) => crate::name::equal(a, b),
        (Value::Word(a), Value::Word(b)) => *a == *b,
        (Value::Message(_), Value::Message(_)) => true,
        _ => false,
    }
}

fn same_values(left: &[Value], right: &[Value]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if !same_value(&left[i], &right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Two values of one hoisted field. Masks are sets of paths. The contents of
/// any other message are the handler's to compare.
fn hoisted_values_agree(message: &Message, top: &Field, own: &Field) -> bool {
    if let (Some(left), Some(right)) = (
        &mask_from_field(message, top),
        &mask_from_field(message, own),
    ) {
        return masks_agree(left, right);
    }
    same_values(&top.values, &own.values)
}

/// An item that supplies a different value from the batch's for a hoisted
/// field. An implicit default supplies nothing.
fn hoisted_conflict(message: &Message, batch: &Batch, index: usize) -> bool {
    let Some(row) = item_row(message, &batch.items, index) else {
        return false;
    };
    for name in batch.hoisted.iter() {
        if let Some(top) = message.rows[0].field(name.as_bytes())
            && let Some(own) = message.rows[row].field(name.as_bytes())
            && top.populated
            && own.populated
            && !hoisted_values_agree(message, top, own)
        {
            return true;
        }
    }
    false
}

fn holds_item(parent: &Address, own: &Name) -> bool {
    match parent {
        Address::Concrete(top) => own == top,
        Address::Wildcard(pattern) => pattern.matches(own),
        Address::Missing(_) | Address::Unknown | Address::Unbound => false,
    }
}

/// A BatchCreate item names its parent. Any other names the resource.
fn direct_parent(method: &Method, name: &Name) -> Name {
    if method.is_standard(Standard::BatchCreate) {
        return name.clone();
    }
    name.parent()
}

/// An item whose direct parent is not the batch's. A malformed parent has
/// no items of its own.
fn outside_parent(method: &Method, parent: &Address, item: &Item) -> bool {
    if parent.is_unbound() {
        return true;
    }
    let Some(Address::Concrete(name)) = &item.address else {
        return false;
    };
    !holds_item(parent, &direct_parent(method, name))
}

/// The ID a BatchCreate item chooses for its resource, if it chooses one.
fn chosen_id(message: &Message, batch: &Batch, index: usize) -> String {
    if let Some(field) = &batch.item_id
        && let Some(row) = item_row(message, &batch.items, index)
    {
        return row_string_or_empty(message, row, field);
    }
    String::new()
}

/// What a batch says of its items beside their names.
fn complete_items(message: &Message, method: &Method, items: &mut Vec<Item>) {
    if method.batch.is_none() {
        return;
    }
    let mut index = 0;
    while index < items.len() {
        if let Some(batch) = &method.batch {
            items[index].chosen_id = chosen_id(message, batch, index);
            items[index].allow_missing = deletes_missing(message, method, batch, index);
        }
        index += 1;
    }
}

/// Whether an item of a batch delete may find its resource gone. Either level
/// can ask for it, as for an upsert. Bare names have no child request, so for
/// them the batch's own field is all there is (AIP-235).
fn deletes_missing(message: &Message, method: &Method, batch: &Batch, index: usize) -> bool {
    if !method.is_standard(Standard::BatchDelete) {
        return false;
    }
    if let Some(true) = item_child_allow_missing(message, &batch.items, index) {
        return true;
    }
    let shared =
        is_hoisted(method, b"allow_missing") || item_row(message, &batch.items, index).is_none();
    shared && flag(message, b"allow_missing")
}

/// Two items naming one resource. Creates without a chosen ID never collide.
fn same_resource(method: &Method, left: &Item, right: &Item) -> bool {
    if method.is_standard(Standard::BatchCreate)
        && (left.chosen_id.is_empty() || left.chosen_id != right.chosen_id)
    {
        return false;
    }
    match (&left.address, &right.address) {
        (Some(Address::Concrete(a)), Some(Address::Concrete(b))) => a == b,
        _ => false,
    }
}

/// An item with an answer of its own is not told where the hidden name of
/// another one leads (§4.3).
fn is_duplicate(method: &Method, items: &[Item], partial: bool, index: usize) -> bool {
    let mut other = 0;
    while other < items.len() {
        let told = !partial || !items[other].hidden;
        if other != index && told && same_resource(method, &items[index], &items[other]) {
            return true;
        }
        other += 1;
    }
    false
}

/// What §4.3 rejects once a batch is authorized. A custom batch declares no
/// rule that its items are distinct or share a parent.
fn item_invalid(
    message: &Message,
    method: &Method,
    parent: &Option<Check>,
    items: &[Item],
    partial: bool,
    index: usize,
) -> bool {
    let Some(batch) = &method.batch else {
        return false;
    };
    if hoisted_conflict(message, batch, index) {
        return true;
    }
    if method.address.is_none() {
        return false;
    }
    if let Some(check) = parent
        && outside_parent(method, &check.address, &items[index])
    {
        return true;
    }
    is_duplicate(method, items, partial, index)
}

fn singular_target(
    message: &Message,
    method: &Method,
    aliases: Aliases<'_>,
) -> (Option<Address>, bool) {
    let Some(address) = &method.address else {
        return (None, false);
    };
    if address.binding.per_item || method.requirements.is_empty() {
        return (None, false);
    }
    let permission = &method.requirements[0].permission;
    let check = collect_permission(message, &address.binding, permission, aliases);
    (Some(check.address), check.hidden.is_some())
}

/// The top-level parent, if one is supplied. An empty string supplies none
/// unless the service root is the items' only parent (§4.2).
fn batch_parent(message: &Message, method: &Method, aliases: Aliases<'_>) -> Option<Check> {
    let Some(batch) = &method.batch else {
        return None;
    };
    let Some(binding) = &batch.parent else {
        return None;
    };
    if method.requirements.is_empty() {
        return None;
    }
    let permission = &method.requirements[0].permission;
    let check = collect_permission(message, binding, permission, aliases);
    if check.supplied.is_empty() && !crate::descriptor::only_root(&binding.patterns) {
        return None;
    }
    Some(check)
}

fn field_text(field: &Field) -> Option<String> {
    if field.values.len() != 1 {
        return None;
    }
    let Value::Bytes(bytes) = &field.values[0] else {
        return None;
    };
    parse_text_opt(bytes)
}

fn batch_partial(method: &Method, message: &Message) -> bool {
    let Some(batch) = &method.batch else {
        return false;
    };
    match batch.partial {
        crate::descriptor::PartialSuccess::Never => false,
        crate::descriptor::PartialSuccess::Always => true,
        crate::descriptor::PartialSuccess::RequestSelected => {
            let Some(field) = message.rows[0].field(b"return_partial_success") else {
                return false;
            };
            if field.values.len() == 1 {
                if let Value::Word(value) = field.values[0] {
                    return value != 0;
                }
            }
            false
        }
    }
}

fn flag(message: &Message, name: &[u8]) -> bool {
    let Some(field) = message.rows[0].field(name) else {
        return false;
    };
    if field.values.len() == 1 {
        if let Value::Word(value) = field.values[0] {
            return value != 0;
        }
    }
    false
}

pub(crate) fn decode(
    catalog: &Catalog,
    method: &Method,
    call: Call<'_>,
) -> Result<Message, DecodeError> {
    match call.encoding {
        Encoding::Protobuf => binary::decode(&catalog.schema, method, call.body),
        Encoding::ProtoJson => json::decode(&catalog.schema, method, call.body),
    }
}

/// The values of the string field at a path that the request's type has, or
/// nothing if one is not text. A message that leaves out a field that is
/// `always_set` has an empty text there.
pub(crate) fn texts(message: &Message, path: &String, always_set: bool) -> Option<Vec<String>> {
    let segments = split_segments(path);
    let name = segments[segments.len() - 1].as_bytes();
    let mut found = Vec::new();
    for &row in item_rows_for_path(message, 0, &segments).iter() {
        if !push_texts(message.rows[row].field(name), always_set, &mut found) {
            return None;
        }
    }
    Some(found)
}

fn push_texts(field: Option<&Field>, always_set: bool, found: &mut Vec<String>) -> bool {
    let Some(field) = field else {
        if always_set {
            found.push(String::new());
        }
        return true;
    };
    for value in field.values.iter() {
        let Value::Bytes(bytes) = value else {
            return false;
        };
        let Some(text) = parse_text_opt(bytes) else {
            return false;
        };
        found.push(text);
    }
    true
}

pub(crate) fn bind_with_aliases(
    catalog: &Catalog,
    method: &Method,
    call: Call<'_>,
    aliases: Aliases<'_>,
) -> Result<Plan, DecodeError> {
    let message = decode(catalog, method, call)?;
    let mut plan = bind_message_with_aliases(method, &message, aliases);
    let Some(address) = &method.address else {
        return Ok(plan);
    };
    let ty = &address.resource_type;
    if address.operation == Standard::BatchCreate {
        return Ok(check_chosen_ids(catalog, ty, plan));
    }
    if address.operation == Standard::Create {
        plan.chosen_id = create_id(catalog, ty, &message);
        if !can_create(catalog, ty, &plan.target, &plan.chosen_id) {
            plan.invalid = true;
        }
    }
    Ok(plan)
}

/// A partial batch reports an item's defect as that item's status.
fn check_chosen_ids(catalog: &Catalog, ty: &str, mut plan: Plan) -> Plan {
    let mut index = 0;
    while index < plan.items.len() {
        let item = &plan.items[index];
        let possible = can_create(catalog, ty, &item.address, &item.chosen_id);
        if !possible {
            plan.items[index].invalid = true;
            if !plan.partial {
                plan.invalid = true;
            }
        }
        index += 1;
    }
    plan
}

/// Whether a resource created under `target` can have the ID that the request
/// chose, if it chose one (§3.4).
fn can_create(catalog: &Catalog, ty: &str, target: &Option<Address>, id: &str) -> bool {
    if id.is_empty() {
        return true;
    }
    if !crate::name::valid_segment(id.as_bytes()) {
        return false;
    }
    let Some(Address::Concrete(parent)) = target else {
        return true;
    };
    for resource in catalog.resources() {
        if resource.resource_type == ty {
            return names_child(resource.patterns(), parent, id);
        }
    }
    true
}

fn names_child(patterns: &[Pattern], parent: &Name, id: &str) -> bool {
    for pattern in patterns {
        if child_fits(pattern, parent, id) {
            return true;
        }
    }
    false
}

/// Whether the pattern has a name for this child that keeps to the length limit.
fn child_fits(pattern: &Pattern, parent: &Name, id: &str) -> bool {
    let depth = parent.segments().len();
    if pattern.atoms.len() != depth + 2 || !pattern.reaches(parent) || id.len() > 65_536 {
        return false;
    }
    let Atom::Literal(collection) = &pattern.atoms[depth] else {
        return false;
    };
    if collection.len() > 65_536 {
        return false;
    }
    let mut length = parent.as_str().len() + collection.len() + id.len() + 1;
    if depth > 0 {
        length += 1;
    }
    length <= 65_536
}

fn create_id(catalog: &Catalog, ty: &str, message: &Message) -> String {
    for resource in catalog.resources() {
        if resource.resource_type == ty {
            return row_string_or_empty(
                message,
                0,
                &crate::descriptor::id_field_name(&resource.noun),
            );
        }
    }
    String::new()
}

#[cfg(test)]
fn bind_message(method: &Method, message: &Message) -> Plan {
    bind_message_with_aliases(method, message, Aliases::Verified(&[]))
}

fn bind_message_with_aliases(method: &Method, message: &Message, aliases: Aliases<'_>) -> Plan {
    let mut operation = Vec::new();
    let mut items = Vec::new();
    let mut invalid = false;
    let mut i = 0;
    while i < method.requirements.len() {
        collect_requirement(
            message,
            method,
            &method.requirements[i],
            &mut operation,
            &mut items,
            aliases,
        );
        i += 1;
    }
    let mut writes = Vec::new();
    let batch_mask = hoisted_mask(message, method);
    if apply_writer(
        message,
        method,
        &batch_mask,
        &mut operation,
        &mut items,
        &mut writes,
        aliases,
    ) {
        invalid = true;
    }
    if flag(message, b"allow_missing") && method.is_standard(Standard::Update) {
        report_update(method, &mut operation);
    }
    reserve_items(message, method, &mut items);
    bind_item_addresses(message, method, &mut items, aliases);
    let blank = if is_empty_batch(message, method) {
        items.pop()
    } else {
        None
    };
    let parent = batch_parent(message, method, aliases);
    let partial = batch_partial(method, message);
    complete_items(message, method, &mut items);
    let mut index = 0;
    while index < items.len() {
        if item_invalid(message, method, &parent, &items, partial, index) {
            items[index].invalid = true;
        }
        // A partial batch reports an item's defect as that item's status.
        if items[index].invalid && !partial {
            invalid = true;
        }
        index += 1;
    }
    let (target, hidden) = singular_target(message, method, aliases);
    Plan {
        writes,
        batch_mask,
        chosen_id: String::new(),
        operation,
        items,
        blank,
        target,
        hidden,
        parent,
        partial,
        allow_missing: flag(message, b"allow_missing"),
        validate_only: flag(message, b"validate_only"),
        invalid,
    }
}

/// A located permission target, not proof that the caller may access it.
#[derive(Clone)]
pub enum Address {
    Unbound,
    Concrete(Name),
    Wildcard(Pattern),
    /// An indirect name that resolved to nothing. It could have been any name
    /// these patterns match.
    Missing(Vec<Pattern>),
    /// Advisory only. Even the parent range is unknown.
    Unknown,
}

impl Address {
    fn is_unbound(&self) -> bool {
        matches!(self, Address::Unbound)
    }

    fn is_same(&self, other: &Address) -> bool {
        match (self, other) {
            (Address::Unbound, Address::Unbound) | (Address::Unknown, Address::Unknown) => true,
            (Address::Concrete(left), Address::Concrete(right)) => *left == *right,
            (Address::Wildcard(left), Address::Wildcard(right)) => left.is_same(right),
            (Address::Missing(left), Address::Missing(right)) => same_patterns(left, right),
            _ => false,
        }
    }
}

fn same_address(left: &Option<Address>, right: &Option<Address>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => left.is_same(right),
        (None, None) => true,
        _ => false,
    }
}

/// An active requirement or guard. Its binding keeps the original request
/// field even when two fields refer to the same physical row.
#[derive(Clone)]
pub struct Check {
    pub(crate) permission: Permission,
    pub(crate) target: Target,
    /// The key a refusal names. An upsert through an indirect name reports
    /// its update key for every requirement (§4.3).
    pub(crate) reported: String,
    pub(crate) supplied: String,
    /// A prefix of the supplied name was resolved before policy.
    pub(crate) indirect: bool,
    /// The supplied name led nowhere. Its parent can still be known.
    pub(crate) missing: bool,
    pub(crate) address: Address,
    /// For a target the caller may not see, what the supplied name would
    /// mean had its lookup found nothing.
    pub(crate) hidden: Option<Address>,
}

impl Check {
    /// Whether the name of one check was looked up with one outcome.
    fn same_lookup(&self, other: &Check) -> bool {
        self.indirect == other.indirect
            && self.missing == other.missing
            && self.address.is_same(&other.address)
            && same_address(&self.hidden, &other.hidden)
    }

    /// Where the check would apply if the supplied name led nowhere. What a
    /// refusal says can depend on this address, but not on a hidden one.
    pub(crate) fn absent(&self) -> &Address {
        match &self.hidden {
            Some(address) => address,
            None => &self.address,
        }
    }

    pub(crate) fn has_wildcard(&self) -> bool {
        crate::name::parts(&self.supplied).contains(&String::from("-"))
    }

    pub fn permission(&self) -> &Permission {
        &self.permission
    }
    pub fn target(&self) -> &Target {
        &self.target
    }
    pub fn address(&self) -> &Address {
        &self.address
    }
    pub fn supplied(&self) -> &str {
        &self.supplied
    }
    pub fn reported_key(&self) -> &str {
        &self.reported
    }
    pub fn is_indirect(&self) -> bool {
        self.indirect
    }
}

pub(crate) struct Item {
    pub chosen_id: String,
    pub checks: Vec<Check>,
    /// The name an AIP batch gives this item, whatever its permissions.
    pub address: Option<Address>,
    /// The caller may not see what that name led to.
    pub hidden: bool,
    /// The item deletes its resource, and it is no failure if that is missing.
    pub allow_missing: bool,
    pub invalid: bool,
}

impl Item {
    /// The item names nothing its batch could act on.
    pub fn is_unnamed(&self) -> bool {
        matches!(&self.address, Some(Address::Unbound))
    }
}

/// The effective write, including mask inputs and implicit oneof clears.
/// Field coordinates index the graph in [`Method::writable_fields`].
pub struct WriteSelection {
    item: Option<usize>,
    body: String,
    populated: Option<Vec<String>>,
    masks: Vec<Vec<String>>,
    upsert: bool,
    replace: bool,
    fields: Vec<(usize, usize)>,
}

impl WriteSelection {
    pub fn item(&self) -> Option<usize> {
        self.item
    }
    pub fn body(&self) -> &str {
        &self.body
    }
    pub fn populated(&self) -> Option<&[String]> {
        match &self.populated {
            Some(paths) => Some(paths),
            None => None,
        }
    }
    /// The mask this write has of its own, if any. A batch can also have one
    /// for all its writes: see [`Plan::batch_mask`].
    pub fn masks(&self) -> &[Vec<String>] {
        &self.masks
    }
    pub fn upsert(&self) -> bool {
        self.upsert
    }
    pub fn replaces(&self) -> bool {
        self.replace
    }
    /// Writable cells selected by the request, including enclosing fields
    /// and implicit clears. The resource name binds the operation separately;
    /// it never appears here, even under a full replacement.
    pub fn fields(&self) -> &[(usize, usize)] {
        &self.fields
    }
}

/// Storage addresses and active checks from the shared request binder.
/// A plan never authorizes effects and must stay inside the handler.
pub struct Plan {
    pub(crate) operation: Vec<Check>,
    pub(crate) items: Vec<Item>,
    pub(crate) chosen_id: String,
    writes: Vec<WriteSelection>,
    batch_mask: Option<Vec<String>>,
    /// What an item naming nothing would require, for an empty batch.
    pub(crate) blank: Option<Item>,
    /// What an AIP singular request names, whatever its permissions.
    pub(crate) target: Option<Address>,
    /// The caller may not see what that name led to.
    pub(crate) hidden: bool,
    /// The supplied top-level parent of a batch.
    pub(crate) parent: Option<Check>,
    pub(crate) partial: bool,
    pub(crate) allow_missing: bool,
    pub(crate) validate_only: bool,
    /// The whole request is refused once it is authorized. A partial batch
    /// counts only a defect of the request itself; each item keeps its own.
    pub(crate) invalid: bool,
}

fn same_lookups(left: &[Check], right: &[Check]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    while i < left.len() {
        if !left[i].same_lookup(&right[i]) {
            return false;
        }
        i += 1;
    }
    true
}

impl Plan {
    /// Whether two bindings of one request found the names of its operation
    /// in the same places.
    pub(crate) fn same_operation(&self, other: &Plan) -> bool {
        let same_parent = match (&self.parent, &other.parent) {
            (Some(left), Some(right)) => left.same_lookup(right),
            (None, None) => true,
            _ => false,
        };
        same_parent
            && self.hidden == other.hidden
            && same_address(&self.target, &other.target)
            && same_lookups(&self.operation, &other.operation)
    }

    pub fn checks(&self) -> &[Check] {
        &self.operation
    }
    pub fn target(&self) -> Option<&Address> {
        self.target.as_ref()
    }
    pub fn writes(&self) -> &[WriteSelection] {
        &self.writes
    }
    /// The mask given once for a whole batch. It applies to every write,
    /// beside the write's own.
    pub fn batch_mask(&self) -> Option<&[String]> {
        match &self.batch_mask {
            Some(paths) => Some(paths),
            None => None,
        }
    }
    pub fn item_count(&self) -> usize {
        self.items.len()
    }
    pub fn item_checks(&self, index: usize) -> Option<&[Check]> {
        if index >= self.items.len() {
            return None;
        }
        Some(&self.items[index].checks)
    }
    pub fn item_target(&self, index: usize) -> Option<&Address> {
        if index >= self.items.len() {
            return None;
        }
        self.items[index].address.as_ref()
    }
    pub fn validate_only(&self) -> bool {
        self.validate_only
    }
    pub fn allow_missing(&self) -> bool {
        self.allow_missing
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::{
        AccessClass, Binding, Catalog, Disposition, MethodEffect, PartialSuccess, Requirement,
        Target,
    };
    use crate::descriptor::{Shape, Write, WriteField, Writer};

    fn text(value: &str) -> String {
        String::from(value)
    }

    fn pattern(pattern: &str) -> Pattern {
        let atoms = pattern
            .split('/')
            .map(|part| {
                if part.starts_with('{') && part.ends_with('}') {
                    Atom::Id(text(&part[1..part.len() - 1]))
                } else {
                    Atom::Literal(text(part))
                }
            })
            .collect();
        Pattern { atoms }
    }

    fn binding(target: Target, pattern_text: &str, per_item: bool) -> Binding {
        Binding {
            target,
            patterns: vec![pattern(pattern_text)],
            per_item,
            wildcard_variables: Vec::new(),
        }
    }

    fn permission(key: &str) -> Permission {
        Permission {
            key: text(key),
            resource_type: text("widgets.example/Widget"),
            operation: text("get"),
            class: AccessClass::Read,
            explicit_only: false,
        }
    }

    fn method(rpc: &str, input: &str, requirements: Vec<Requirement>) -> Method {
        Method {
            rpc: text(rpc),
            input: text(input),
            disposition: Disposition::Requirements,
            effect: MethodEffect::Mutating,
            requirements,
            address: None,
            batch: None,
            item_filter: None,
            server_streaming: false,
            writer: None,
        }
    }

    fn schema_with_simple_message() -> Catalog {
        crate::descriptor::Catalog::interpret(
            include_bytes!("../tests/fixtures/edition.pb"),
            "wire.v1.WidgetService",
        )
        .unwrap()
    }

    #[test]
    fn a_parent_drops_a_collection_and_its_id_or_a_singleton_literal() {
        let shown = |pattern: &Pattern| -> Vec<String> {
            let utf8 = |value: &String| String::from_utf8(value.as_bytes().to_vec()).unwrap();
            let atom = |atom: &Atom| match atom {
                Atom::Literal(value) => utf8(value),
                Atom::Id(value) => format!("{{{}}}", utf8(value)),
            };
            pattern.atoms.iter().map(atom).collect()
        };
        for (child, parent) in [
            ("companies/{c}/teams/{t}", "companies/{c}"),
            ("companies/{c}/settings", "companies/{c}"),
            // A range holds the IDs the caller supplied as literals.
            ("companies/{c}/teams/B", "companies/{c}"),
            ("companies/A/teams/B/settings", "companies/A/teams/B"),
            ("companies/{c}", ""),
            ("settings", ""),
        ] {
            let found = shown(&pattern(child).parent()).join("/");
            assert_eq!(found, parent, "{child}");
        }
    }

    #[test]
    fn dotted_target_binds_nested_widget_name_and_parent_of() {
        let catalog = schema_with_simple_message();
        let mut message = crate::request::Message { rows: Vec::new() };
        message.rows.push(Row {
            fields: vec![Field {
                name: text("widget"),
                values: vec![Value::Message(1)],
                populated: true,
                oneof: None,
                occurrences: 1,
            }],
            unknown: false,
        });
        message.rows.push(Row {
            fields: vec![Field {
                name: text("name"),
                values: vec![Value::Bytes(b"widgets/w1".to_vec())],
                populated: true,
                oneof: None,
                occurrences: 1,
            }],
            unknown: false,
        });
        let requirement = Requirement {
            permission: permission("widgets.get"),
            binding: binding(
                Target::Resource(text("widget.name")),
                "widgets/{widget}",
                false,
            ),
            condition: None,
        };
        let m = method(
            "wire.v1.WidgetService/GetWidget",
            "wire.v1.GetWidgetRequest",
            vec![requirement.clone()],
        );
        let plan = bind_message(&m, &message);
        assert_eq!(plan.operation.len(), 1);
        assert_eq!(plan.operation[0].supplied.as_bytes(), b"widgets/w1");
        assert!(
            matches!(&plan.operation[0].address, Address::Concrete(name) if name.as_str().as_bytes() == b"widgets/w1")
        );

        let parent_req = Requirement {
            permission: permission("widgets.create"),
            binding: binding(
                Target::ParentOf(text("widget.name")),
                "widgets/{widget}",
                false,
            ),
            condition: None,
        };
        let parent_method = method(
            "wire.v1.WidgetService/CreateWidget",
            "wire.v1.CreateWidgetRequest",
            vec![parent_req],
        );
        let parent_plan = bind_message(&parent_method, &message);
        assert_eq!(parent_plan.operation[0].supplied.as_bytes(), b"widgets/w1");
        assert!(
            matches!(&parent_plan.operation[0].address, Address::Concrete(name) if name.is_root())
        );
        let _ = &catalog;
    }

    #[test]
    fn condition_suppresses_and_activates_requirements() {
        let catalog = schema_with_simple_message();
        let _ = catalog;
        let mut message = Message { rows: Vec::new() };
        message.rows.push(Row {
            fields: vec![
                Field {
                    name: text("allow_missing"),
                    values: vec![Value::Word(0)],
                    populated: true,
                    oneof: None,
                    occurrences: 1,
                },
                Field {
                    name: text("name"),
                    values: vec![Value::Bytes(b"widgets/w1".to_vec())],
                    populated: true,
                    oneof: None,
                    occurrences: 1,
                },
            ],
            unknown: false,
        });
        let req = Requirement {
            permission: permission("widgets.create"),
            binding: binding(Target::Resource(text("name")), "widgets/{widget}", false),
            condition: Some(text("allow_missing")),
        };
        let mut m = method(
            "wire.v1.WidgetService/UpdateWidget",
            "wire.v1.UpdateWidgetRequest",
            vec![req.clone()],
        );
        assert!(bind_message(&m, &message).operation.is_empty());
        message.rows[0].fields[0].values[0] = Value::Word(1);
        assert_eq!(bind_message(&m, &message).operation.len(), 1);
        m.batch = None;
    }

    #[test]
    fn batch_items_preserve_zero_based_indices_and_hoisted_conflicts() {
        let catalog = crate::descriptor::Catalog::interpret(
            include_bytes!("../tests/fixtures/widgets.pb"),
            "widgets.v1.WidgetService",
        )
        .unwrap();
        let _ = catalog;
        let mut message = Message { rows: Vec::new() };
        let mut root_fields = Vec::new();
        root_fields.push(Field {
            name: text("requests"),
            values: vec![Value::Message(1), Value::Message(2)],
            populated: true,
            oneof: None,
            occurrences: 2,
        });
        root_fields.push(Field {
            name: text("update_mask"),
            values: vec![Value::Message(3)],
            populated: true,
            oneof: None,
            occurrences: 1,
        });
        message.rows.push(Row {
            fields: root_fields,
            unknown: false,
        });
        message.rows.push(Row {
            fields: vec![
                Field {
                    name: text("name"),
                    values: vec![Value::Bytes(b"widgets/w1".to_vec())],
                    populated: true,
                    oneof: None,
                    occurrences: 1,
                },
                Field {
                    name: text("update_mask"),
                    values: vec![Value::Message(4)],
                    populated: true,
                    oneof: None,
                    occurrences: 1,
                },
            ],
            unknown: false,
        });
        message.rows.push(Row {
            fields: vec![Field {
                name: text("name"),
                values: vec![Value::Bytes(b"widgets/w2".to_vec())],
                populated: true,
                oneof: None,
                occurrences: 1,
            }],
            unknown: false,
        });
        message.rows.push(Row {
            fields: vec![Field {
                name: text("paths"),
                values: vec![Value::Bytes(b"title".to_vec())],
                populated: true,
                oneof: None,
                occurrences: 1,
            }],
            unknown: false,
        });
        message.rows.push(Row {
            fields: vec![Field {
                name: text("paths"),
                values: vec![Value::Bytes(b"other".to_vec())],
                populated: true,
                oneof: None,
                occurrences: 1,
            }],
            unknown: false,
        });
        let req = Requirement {
            permission: permission("widgets.update"),
            binding: binding(
                Target::Resource(text("requests[].name")),
                "widgets/{widget}",
                true,
            ),
            condition: None,
        };
        let mut m = method(
            "widgets.v1.WidgetService/BatchUpdateWidgets",
            "widgets.v1.BatchUpdateWidgetsRequest",
            vec![req],
        );
        m.batch = Some(crate::descriptor::Batch {
            items: text("requests"),
            parent: None,
            hoisted: vec![text("update_mask")],
            partial: PartialSuccess::RequestSelected,
            item_id: None,
            all_failed: String::new(),
        });
        let plan = bind_message(&m, &message);
        assert_eq!(plan.items.len(), 2);
        assert_eq!(plan.items[0].checks[0].supplied.as_bytes(), b"widgets/w1");
        assert_eq!(plan.items[1].checks[0].supplied.as_bytes(), b"widgets/w2");
        assert!(plan.invalid);
    }

    #[test]
    fn repeated_scalar_target_and_conditions_expand_by_index() {
        let mut message = Message { rows: Vec::new() };
        message.rows.push(Row {
            fields: vec![Field {
                name: text("names"),
                values: vec![
                    Value::Bytes(b"widgets/w1".to_vec()),
                    Value::Bytes(b"widgets/w2".to_vec()),
                ],
                populated: true,
                oneof: None,
                occurrences: 2,
            }],
            unknown: false,
        });
        let req = Requirement {
            permission: permission("widgets.get"),
            binding: binding(Target::Resource(text("names[]")), "widgets/{widget}", true),
            condition: None,
        };
        let m = method(
            "widgets.v1.WidgetService/BatchGetWidgets",
            "widgets.v1.BatchGetWidgetsRequest",
            vec![req],
        );
        let plan = bind_message(&m, &message);
        assert_eq!(plan.items.len(), 2);
        assert_eq!(plan.items[0].checks[0].supplied.as_bytes(), b"widgets/w1");
        assert_eq!(plan.items[1].checks[0].supplied.as_bytes(), b"widgets/w2");
    }

    #[test]
    fn writer_guard_checks_are_appended_and_invalid_mask_sets_plan_invalid() {
        let mut message = Message { rows: Vec::new() };
        message.rows.push(Row {
            fields: vec![
                Field {
                    name: text("widget"),
                    values: vec![Value::Message(1)],
                    populated: true,
                    oneof: None,
                    occurrences: 1,
                },
                Field {
                    name: text("update_mask"),
                    values: vec![Value::Message(2)],
                    populated: true,
                    oneof: None,
                    occurrences: 1,
                },
            ],
            unknown: false,
        });
        message.rows.push(Row {
            fields: vec![Field {
                name: text("owner"),
                values: vec![Value::Bytes(b"A".to_vec())],
                populated: true,
                oneof: None,
                occurrences: 1,
            }],
            unknown: false,
        });
        message.rows.push(Row {
            fields: vec![Field {
                name: text("paths"),
                values: vec![Value::Bytes(b"bad..path".to_vec())],
                populated: true,
                oneof: None,
                occurrences: 1,
            }],
            unknown: false,
        });
        let guard = Permission {
            key: text("widgets.setOwner"),
            resource_type: text("widgets.example/Widget"),
            operation: text("setOwner"),
            class: AccessClass::Admin,
            explicit_only: false,
        };
        let writer = Writer {
            operation: Write::Update,
            body: text("widget"),
            binding: binding(
                Target::Resource(text("widget.name")),
                "widgets/{widget}",
                false,
            ),
            shape: Shape {
                messages: vec![vec![WriteField {
                    name: text("owner"),
                    child: None,
                    collection: false,
                    excluded: false,
                    oneof: None,
                    guard: Some(guard),
                }]],
            },
            upsert_declared: false,
        };
        let mut m = method(
            "widgets.v1.WidgetService/UpdateWidget",
            "widgets.v1.UpdateWidgetRequest",
            vec![Requirement {
                permission: permission("widgets.update"),
                binding: binding(
                    Target::Resource(text("widget.name")),
                    "widgets/{widget}",
                    false,
                ),
                condition: None,
            }],
        );
        m.writer = Some(writer);
        let plan = bind_message(&m, &message);
        assert!(plan.invalid);
        assert_eq!(plan.operation.len(), 2);
        assert_eq!(
            plan.operation[1].permission.key.as_bytes(),
            b"widgets.setOwner"
        );
    }
}
