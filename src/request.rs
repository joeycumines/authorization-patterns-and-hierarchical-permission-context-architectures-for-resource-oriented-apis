//! Decoding and binding for both `authorize` and `offer` (§§4.2–4.5).
//! The decoder preserves field presence. Binding keeps failed targets and
//! original item positions so validation cannot hide a policy denial.

use crate::alias::{self, Alias};
use crate::descriptor::schema::Schema;
use crate::descriptor::{Batch, Binding, Method, Permission, Requirement, Standard, Target};
use crate::guards::{Selection, Write, Writer};
use crate::{Atom, Name, Pattern, Text};

mod binary;
pub(crate) mod json;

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
        Address::Unbound => Address::Unbound,
    }
}

fn parent_patterns(patterns: &[Pattern]) -> Vec<Pattern> {
    let mut out: Vec<Pattern> = Vec::new();
    let mut i = 0;
    while i < patterns.len() {
        let parent = patterns[i].parent();
        let mut j = 0;
        let mut seen = false;
        while j < out.len() {
            if out[j].atoms.len() == parent.atoms.len() && out[j].overlaps(&parent) {
                seen = true;
                break;
            }
            j += 1;
        }
        if !seen {
            out.push(parent);
        }
        i += 1;
    }
    out
}

fn split_dotted(path: &Text) -> Vec<Text> {
    let mut parts = Vec::new();
    let mut current = Vec::new();
    for &byte in path.as_bytes() {
        if byte == b'.' {
            if let Ok(text) = Text::parse(&current) {
                parts.push(text);
            }
            current = Vec::new();
        } else {
            current.push(byte);
        }
    }
    if let Ok(text) = Text::parse(&current) {
        parts.push(text);
    }
    parts
}

struct Segment {
    name: Text,
}

fn parse_segment(part: &Text) -> Segment {
    let bytes = part.as_bytes();
    if bytes.len() >= 2 && bytes[bytes.len() - 2] == b'[' && bytes[bytes.len() - 1] == b']' {
        let (head, _) = bytes.split_at(bytes.len() - 2);
        let name = match Text::parse(head) {
            Ok(value) => value,
            Err(_) => part.clone(),
        };
        Segment { name }
    } else {
        Segment { name: part.clone() }
    }
}

fn split_segments(path: &Text) -> Vec<Segment> {
    let raw = split_dotted(path);
    let mut out = Vec::new();
    for part in raw.iter() {
        out.push(parse_segment(part));
    }
    out
}

fn row_string(message: &Message, start: usize, path: &Text) -> Result<Text, DecodeError> {
    let segments = split_segments(path);
    if segments.is_empty() {
        return message.rows[start].string(path);
    }
    let rows = path_rows_inclusive(message, start, &segments);
    if rows.len() != 1 {
        return if rows.is_empty() {
            Ok(Text::from(""))
        } else {
            Err(DecodeError::Malformed)
        };
    }
    let row = &message.rows[rows[0]];
    row.string(&segments[segments.len() - 1].name)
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

fn path_rows_inclusive(message: &Message, start: usize, segments: &[Segment]) -> Vec<usize> {
    let mut current = Vec::new();
    current.push(start);
    let mut i = 0;
    while i < segments.len() {
        let is_last = i + 1 == segments.len();
        current = step_rows_inclusive(message, &current, segments[i].name.as_bytes(), is_last);
        i += 1;
    }
    current
}

fn condition_true(message: &Message, start: usize, path: &Text) -> bool {
    let segments = split_segments(path);
    if segments.is_empty() {
        return false;
    }
    let rows = item_rows_for_path(message, start, &segments);
    for row_index in rows.iter() {
        let row = &message.rows[*row_index];
        if let Some(field) = row.field(segments[segments.len() - 1].name.as_bytes()) {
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

fn item_rows_for_path(message: &Message, start: usize, segments: &[Segment]) -> Vec<usize> {
    let mut current = Vec::new();
    current.push(start);
    let mut i = 0;
    while i + 1 < segments.len() {
        current = step_rows_inclusive(message, &current, segments[i].name.as_bytes(), false);
        i += 1;
    }
    current
}

fn parse_text_opt(bytes: &[u8]) -> Option<Text> {
    match Text::parse(bytes) {
        Ok(value) => Some(value),
        Err(_) => None,
    }
}

fn per_item_container(path: &Text) -> Option<Text> {
    let bytes = path.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'[' && bytes[i + 1] == b']' {
            let mut end = i;
            if end > 0 && bytes[end - 1] == b'.' {
                end -= 1;
            }
            let (head, _) = bytes.split_at(end);
            return parse_text_opt(head);
        }
        i += 1;
    }
    None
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

fn item_field(path: &Text, container: &Text) -> Text {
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
            return match Text::parse(tail) {
                Ok(value) => value,
                Err(_) => Text::from(""),
            };
        }
        i += 1;
    }
    path.clone()
}

/// The repeated field holding the items. It may sit inside singular messages.
fn container_field<'a>(message: &'a Message, container: &Text) -> Option<&'a Field> {
    let parts = split_dotted(container);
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

fn count_items(message: &Message, container: &Text) -> usize {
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
fn items_to_bind(message: &Message, method: &Method, container: &Text) -> usize {
    if let Some(batch) = &method.batch
        && batch.items == *container
        && is_empty_batch(message, method)
    {
        return 1;
    }
    count_items(message, container)
}

fn item_row(message: &Message, container: &Text, index: usize) -> Option<usize> {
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

fn scalar_item(message: &Message, container: &Text, index: usize) -> Option<Text> {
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

fn contains_text(list: &[Text], target: &Text) -> bool {
    for item in list.iter() {
        if *item == *target {
            return true;
        }
    }
    false
}

/// The batch-level path whose value also counts for every item's `path`.
fn hoisted_field(method: &Method, path: &Text) -> Option<Text> {
    let Some(container) = per_item_container(path) else {
        return None;
    };
    let Some(batch) = &method.batch else {
        return None;
    };
    if batch.items != container {
        return None;
    }
    let item_path = item_field(path, &container);
    let Ok(name) = Text::parse(&first_segment_bytes(item_path.as_bytes())) else {
        return None;
    };
    if contains_text(&batch.hoisted, &name) {
        Some(item_path)
    } else {
        None
    }
}

fn condition_active(message: &Message, method: &Method, path: &Text, index: usize) -> bool {
    if per_item_container(path).is_none() {
        return condition_true(message, 0, path);
    }
    if let Some(top) = hoisted_field(method, path) {
        if condition_true(message, 0, &top) {
            return true;
        }
    }
    let container = match per_item_container(path) {
        Some(value) => value,
        None => Text::from("requests"),
    };
    if let Some(row) = item_row(message, &container, index) {
        let item_path = item_field(path, &container);
        return condition_true(message, row, &item_path);
    }
    false
}

fn top_parent_text(message: &Message) -> Option<Text> {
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
        Target::Parent(path) => path.is(b"requests[].parent"),
        _ => false,
    }
}

/// The names one item supplies for a target: its own, and any value the
/// batch hoists. Both are authorized before they are compared (§4.2).
fn item_values(
    message: &Message,
    method: &Method,
    binding: &Binding,
    container: &Text,
    index: usize,
    path: &Text,
) -> Vec<Text> {
    let item_path = item_field(path, container);
    let mut own = Text::from("");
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
    indirect: bool,
}

/// Replace indirect prefixes before locating a name. A name longer than any
/// valid one resolves to nothing it could bind.
fn resolve_name(binding: &Binding, supplied: &Text, aliases: &[Alias]) -> Located {
    let parts = supplied.parts();
    if aliases.is_empty() || parts.len() > 256 {
        return Located {
            address: locate(binding, supplied),
            indirect: false,
        };
    }
    let resolution = alias::resolve(aliases, &parts);
    let address = match resolution.missing {
        Some(at) => candidates(binding, &resolution.segments, at),
        None => locate(binding, &alias::join(&resolution.segments)),
    };
    Located {
        address,
        indirect: resolution.indirect,
    }
}

/// The names an unresolved segment could stand for: its siblings in the same
/// collection, or any name at all when it stands elsewhere.
fn candidates(binding: &Binding, segments: &[Text], missing: usize) -> Address {
    let mut widened = Vec::new();
    let mut i = 0;
    while i < segments.len() {
        if i == missing {
            widened.push(Text::from("-"));
        } else if crate::name::valid_segment(segments[i].as_bytes()) {
            widened.push(segments[i].clone());
        } else {
            return Address::Unbound;
        }
        i += 1;
    }
    let mut ranges = Vec::new();
    for pattern in binding.patterns.iter() {
        if let Some(range) = widen(pattern, &widened, missing) {
            ranges.push(range);
        }
    }
    if ranges.is_empty() {
        for pattern in binding.patterns.iter() {
            ranges.push(pattern.clone());
        }
    }
    Address::Missing(ranges)
}

fn widen(pattern: &Pattern, segments: &[Text], missing: usize) -> Option<Pattern> {
    if missing >= pattern.atoms.len() {
        return None;
    }
    let Atom::Id(variable) = &pattern.atoms[missing] else {
        return None;
    };
    let mut open = Vec::new();
    open.push(variable.clone());
    restrict(pattern, segments, &open)
}

/// What a requirement checks, given the name its field holds.
fn target_address(binding: &Binding, named: Address) -> Address {
    match &binding.target {
        Target::Root => Address::Concrete(Name::root()),
        Target::ParentOf(_) => parent_of_address(&named, &parent_patterns(&binding.patterns)),
        Target::Resource(_) | Target::Parent(_) => named,
    }
}

fn bind_one(
    _message: &Message,
    binding: &Binding,
    permission: &Permission,
    supplied: &Text,
    aliases: &[Alias],
) -> Check {
    let named = resolve_name(binding, supplied, aliases);
    let indirect = named.indirect;
    let address = target_address(binding, named.address);
    Check {
        permission: permission.clone(),
        target: binding.target.clone(),
        reported: permission.key.clone(),
        supplied: supplied.clone(),
        indirect,
        address,
    }
}

fn row_string_or_empty(message: &Message, row: usize, path: &Text) -> Text {
    match row_string(message, row, path) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn collect_permission(
    message: &Message,
    binding: &Binding,
    permission: &Permission,
    aliases: &[Alias],
) -> Check {
    match &binding.target {
        Target::Root => Check {
            permission: permission.clone(),
            target: Target::Root,
            reported: permission.key.clone(),
            supplied: Text::from(""),
            indirect: false,
            address: Address::Concrete(Name::root()),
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
            checks: Vec::new(),
            address: None,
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
    container: &Text,
    index: usize,
    items: &mut Vec<Item>,
    aliases: &[Alias],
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

/// The repeated field a per-item binding expands.
fn binding_container(binding: &Binding) -> Text {
    if let Some(path) = binding.target.path()
        && let Some(container) = per_item_container(path)
    {
        return container;
    }
    Text::from("requests")
}

fn collect_requirement(
    message: &Message,
    method: &Method,
    requirement: &Requirement,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: &[Alias],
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
    let container = binding_container(&requirement.binding);
    let count = items_to_bind(message, method, &container);
    if count == 0 {
        // Zero targets never satisfy a requirement (§4.2).
        if requirement_active(message, method, requirement, 0) {
            operation.push(Check {
                permission: requirement.permission.clone(),
                target: requirement.binding.target.clone(),
                reported: requirement.permission.key.clone(),
                supplied: Text::from(""),
                indirect: false,
                address: Address::Unbound,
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
    let key = crate::server::method_key(method);
    let mut i = 0;
    while i < checks.len() {
        checks[i].reported = key.clone();
        i += 1;
    }
}

fn report_item_update(method: &Method, items: &mut Vec<Item>, index: usize, upsert: bool) {
    if !upsert {
        return;
    }
    report_update(method, &mut items[index].checks);
}

fn report_item_updates(message: &Message, method: &Method, items: &mut Vec<Item>) {
    if !method.is_standard(Standard::BatchUpdate) {
        return;
    }
    if let Some(writer) = &method.writer {
        report_each_update(message, method, writer, items);
    }
}

fn report_each_update(message: &Message, method: &Method, writer: &Writer, items: &mut Vec<Item>) {
    let mut i = 0;
    while i < items.len() {
        let upsert = writer_upsert(message, method, writer, i);
        report_item_update(method, items, i, upsert);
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
    aliases: &[Alias],
) {
    let Some(address) = &method.address else {
        return;
    };
    if !address.binding.per_item || method.requirements.is_empty() {
        return;
    }
    let container = binding_container(&address.binding);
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
    container: &Text,
    items: &mut Vec<Item>,
    aliases: &[Alias],
) {
    let count = items_to_bind(message, method, container);
    let mut i = 0;
    while i < count {
        let bound = item_address(message, method, binding, container, i, aliases);
        name_item(items, i, bound);
        i += 1;
    }
}

fn name_item(items: &mut Vec<Item>, index: usize, address: Address) {
    ensure_item(items, index);
    items[index].address = Some(address);
}

fn item_address(
    message: &Message,
    method: &Method,
    binding: &Binding,
    container: &Text,
    index: usize,
    aliases: &[Alias],
) -> Address {
    let Some(path) = binding.target.path() else {
        return Address::Concrete(Name::root());
    };
    let permission = &method.requirements[0].permission;
    let values = item_values(message, method, binding, container, index, path);
    // The item's own value comes last.
    let own = &values[values.len() - 1];
    bind_one(message, binding, permission, own, aliases).address
}

fn maybe_push_mask_value(val: &Value, paths: &mut Vec<Text>) {
    if let Value::Bytes(bytes) = val {
        if let Ok(text) = Text::parse(bytes) {
            paths.push(text);
        }
    }
}

fn append_mask_paths(row: &Row, paths: &mut Vec<Text>) {
    if let Some(paths_field) = row.field(b"paths") {
        let mut j = 0;
        while j < paths_field.values.len() {
            maybe_push_mask_value(&paths_field.values[j], paths);
            j += 1;
        }
    }
}

fn mask_from_field(message: &Message, field: &Field) -> Option<Vec<Text>> {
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
        let Some(field) = message.rows[current].field(segments[i].name.as_bytes()) else {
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

/// Every mask that applies to one write. A batch mask counts for each item
/// beside the item's own, and both are authorized before they are compared.
fn writer_masks(
    message: &Message,
    method: &Method,
    writer: &Writer,
    index: usize,
) -> Vec<Vec<Text>> {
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
    if let Some(mask) = hoisted_mask(message, method) {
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

fn writer_container(body: &Text) -> Text {
    let fallback = Text::from("requests");
    match per_item_container(body) {
        Some(value) => value,
        None => fallback,
    }
}

/// The names one write supplies for its target: the same ones a requirement
/// on that target would check.
fn writer_names(message: &Message, method: &Method, writer: &Writer, index: usize) -> Vec<Text> {
    let mut names = Vec::new();
    match writer.binding.target.path() {
        None => names.push(Text::from("")),
        Some(path) if writer.binding.per_item => {
            let container = writer_container(&writer.body);
            return item_values(message, method, &writer.binding, &container, index, path);
        }
        Some(path) => names.push(row_string_or_empty(message, 0, path)),
    }
    names
}

fn join_path_text(prefix: &Text, name: &Text) -> Text {
    let mut bytes = prefix.as_bytes().to_vec();
    if !bytes.is_empty() {
        bytes.push(b'.');
    }
    bytes.extend_from_slice(name.as_bytes());
    match Text::parse(&bytes) {
        Ok(value) => value,
        Err(_) => Text::from(""),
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
    path: Text,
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
    out: &mut Vec<Text>,
) {
    if !field.populated {
        return;
    }
    let Some(member) = writer.shape.member(current.message, &field.name) else {
        return;
    };
    if member.output_only {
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

fn collect_populated(message: &Message, row: usize, writer: &Writer) -> Vec<Text> {
    let mut out = Vec::new();
    let mut queue = Vec::new();
    queue.push(Populated {
        row,
        message: 0,
        path: Text::from(""),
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
        masks: writer_masks(message, method, writer, index),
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
    supplied: &Text,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: &[Alias],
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
    names: &[Text],
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: &[Alias],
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
    index: usize,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: &[Alias],
) -> bool {
    let Some(writer) = &method.writer else {
        return false;
    };
    let selection = writer_selection(message, method, writer, index);
    let upsert = selection.upsert;
    let writes = writer.select(&selection);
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
    writes.invalid
}

/// Add the checks of every write, and mark an item whose own write is
/// malformed. Returns whether a write of the request itself is.
fn apply_writer(
    message: &Message,
    method: &Method,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    aliases: &[Alias],
) -> bool {
    let (count, per_item) = match &method.writer {
        Some(writer) => (
            writer_item_count(message, method, writer),
            writer.binding.per_item,
        ),
        None => return false,
    };
    let mut invalid = false;
    let mut index = 0;
    while index < count {
        if apply_writer_step(message, method, index, operation, items, aliases) {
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

fn has_hoisted_name(names: &[Text], target: &[u8]) -> bool {
    let mut i = 0;
    while i < names.len() {
        if names[i].is(target) {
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

fn hoisted_mask(message: &Message, method: &Method) -> Option<Vec<Text>> {
    if !is_hoisted(method, b"update_mask") {
        return None;
    }
    match message.rows[0].field(b"update_mask") {
        Some(field) => mask_from_field(message, field),
        None => None,
    }
}

fn item_child_mask(message: &Message, container: &Text, index: usize) -> Option<Vec<Text>> {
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

fn item_child_allow_missing(message: &Message, container: &Text, index: usize) -> Option<bool> {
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

fn all_texts_in(left: &[Text], right: &[Text]) -> bool {
    let mut i = 0;
    while i < left.len() {
        if !contains_text(right, &left[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn masks_agree(left: &[Text], right: &[Text]) -> bool {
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
        Address::Missing(_) | Address::Unbound => false,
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
fn chosen_id(message: &Message, batch: &Batch, index: usize) -> Text {
    if let Some(field) = &batch.item_id
        && let Some(row) = item_row(message, &batch.items, index)
    {
        return row_string_or_empty(message, row, field);
    }
    Text::from("")
}

/// Two items naming one resource. Creates without a chosen ID never collide.
fn same_resource(
    message: &Message,
    method: &Method,
    batch: &Batch,
    items: &[Item],
    left: usize,
    right: usize,
) -> bool {
    if method.is_standard(Standard::BatchCreate) {
        let id = chosen_id(message, batch, left);
        if id.is_empty() || id != chosen_id(message, batch, right) {
            return false;
        }
    }
    match (&items[left].address, &items[right].address) {
        (Some(Address::Concrete(a)), Some(Address::Concrete(b))) => a == b,
        _ => false,
    }
}

fn is_duplicate(
    message: &Message,
    method: &Method,
    batch: &Batch,
    items: &[Item],
    index: usize,
) -> bool {
    let mut other = 0;
    while other < items.len() {
        if other != index && same_resource(message, method, batch, items, index, other) {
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
    is_duplicate(message, method, batch, items, index)
}

fn singular_target(message: &Message, method: &Method, aliases: &[Alias]) -> Option<Address> {
    let Some(address) = &method.address else {
        return None;
    };
    if address.binding.per_item || method.requirements.is_empty() {
        return None;
    }
    let permission = &method.requirements[0].permission;
    Some(collect_permission(message, &address.binding, permission, aliases).address)
}

/// The top-level parent, if one is supplied. An empty string supplies none
/// unless the service root is the items' only parent (§4.2).
fn batch_parent(message: &Message, method: &Method, aliases: &[Alias]) -> Option<Check> {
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

fn field_text(field: &Field) -> Option<Text> {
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

pub(crate) fn bind_with_aliases(
    schema: &Schema,
    method: &Method,
    body: &Body,
    aliases: &[Alias],
) -> Result<Plan, DecodeError> {
    let message = match body {
        Body::Protobuf(bytes) => binary::decode(schema, method, bytes)?,
        Body::ProtoJson(bytes) => json::decode(schema, method, bytes)?,
    };
    Ok(bind_message_with_aliases(method, &message, aliases))
}

#[cfg(test)]
fn bind_message(method: &Method, message: &Message) -> Plan {
    bind_message_with_aliases(method, message, &[])
}

fn bind_message_with_aliases(method: &Method, message: &Message, aliases: &[Alias]) -> Plan {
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
    if apply_writer(message, method, &mut operation, &mut items, aliases) {
        invalid = true;
    }
    if flag(message, b"allow_missing") && method.is_standard(Standard::Update) {
        report_update(method, &mut operation);
    }
    report_item_updates(message, method, &mut items);
    reserve_items(message, method, &mut items);
    bind_item_addresses(message, method, &mut items, aliases);
    let blank = if is_empty_batch(message, method) {
        items.pop()
    } else {
        None
    };
    let parent = batch_parent(message, method, aliases);
    let partial = batch_partial(method, message);
    let mut index = 0;
    while index < items.len() {
        if item_invalid(message, method, &parent, &items, index) {
            items[index].invalid = true;
        }
        // A partial batch reports an item's defect as that item's status.
        if items[index].invalid && !partial {
            invalid = true;
        }
        index += 1;
    }
    Plan {
        operation,
        items,
        blank,
        target: singular_target(message, method, aliases),
        parent,
        partial,
        allow_missing: flag(message, b"allow_missing"),
        validate_only: flag(message, b"validate_only"),
        invalid,
    }
}

fn percent_decode(raw: &[u8], query: bool) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        let b = raw[i];
        i += 1;
        if b == b'%' {
            if i + 1 >= raw.len() {
                return None;
            }
            let a = match hex_value(raw[i]) {
                Some(value) => value,
                None => return None,
            };
            let c = match hex_value(raw[i + 1]) {
                Some(value) => value,
                None => return None,
            };
            out.push(a * 16 + c);
            i += 2;
        } else if query && b == b'+' {
            out.push(b' ');
        } else {
            out.push(b);
        }
    }
    Some(out)
}

fn hex_value(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn gateway_error(request: GatewayRequest, message: &str) -> GatewayRequest {
    GatewayRequest {
        ok: false,
        error: Some(Text::from(message)),
        ..request
    }
}

fn find_byte(slice: &[u8], target: u8) -> usize {
    let mut j = 0;
    while j < slice.len() {
        if slice[j] == target {
            return j;
        }
        j += 1;
    }
    slice.len()
}

fn parse_query_pair(raw: &[u8], start: usize, end: usize, out: &mut Vec<(Text, Text)>) -> bool {
    let (_, tail) = raw.split_at(start);
    let (pair, _) = tail.split_at(end - start);
    let eq = find_byte(pair, b'=');
    let (key_raw, rest) = pair.split_at(eq);
    let Some(key) = percent_decode(key_raw, true) else {
        return false;
    };
    let value = if rest.is_empty() {
        Vec::new()
    } else {
        let (_, val_raw) = rest.split_at(1);
        match percent_decode(val_raw, true) {
            Some(v) => v,
            None => return false,
        }
    };
    if !dotted_path(&key) {
        return false;
    }
    let key_text = snake(&key);
    if has_header_name(out, &key_text) {
        return false;
    }
    let Ok(value_text) = Text::parse(&value) else {
        return false;
    };
    out.push((key_text, value_text));
    true
}

fn query_pairs(raw: &[u8]) -> Option<Vec<(Text, Text)>> {
    let mut out = Vec::new();
    if raw.is_empty() {
        return Some(out);
    }
    let mut start = 0;
    let mut i = 0;
    while i <= raw.len() {
        if i == raw.len() || raw[i] == b'&' {
            if !parse_query_pair(raw, start, i, &mut out) {
                return None;
            }
            start = i + 1;
        }
        i += 1;
    }
    Some(out)
}

fn valid_header_key(key: &[u8]) -> bool {
    if key.is_empty() {
        return false;
    }
    let mut j = 0;
    while j < key.len() {
        let b = key[j];
        if !(matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9')
            || matches!(
                b,
                b'!' | b'#'
                    | b'$'
                    | b'%'
                    | b'&'
                    | b'\''
                    | b'*'
                    | b'+'
                    | b'.'
                    | b'^'
                    | b'_'
                    | b'`'
                    | b'|'
                    | b'~'
                    | b'-'
            ))
        {
            return false;
        }
        j += 1;
    }
    true
}

fn lower_header_key(key: &[u8]) -> Option<Text> {
    let mut lower = Vec::new();
    let mut j = 0;
    while j < key.len() {
        if key[j] == b'-' {
            lower.push(b'_');
        } else if key[j] >= b'A' && key[j] <= b'Z' {
            lower.push(key[j] + 32);
        } else {
            lower.push(key[j]);
        }
        j += 1;
    }
    parse_text_opt(&lower)
}

fn valid_header_value(value: &[u8]) -> bool {
    let mut k = 0;
    while k < value.len() {
        if value[k] == b'\r' || value[k] == b'\n' || value[k] == 0 || value[k] == b',' {
            return false;
        }
        k += 1;
    }
    true
}

fn has_header_name(out: &[(Text, Text)], name: &Text) -> bool {
    let mut k = 0;
    while k < out.len() {
        if out[k].0 == *name {
            return true;
        }
        k += 1;
    }
    false
}

fn normalize_headers(headers: &[(Text, Text)]) -> Option<Vec<(Text, Text)>> {
    let mut out: Vec<(Text, Text)> = Vec::new();
    let mut i = 0;
    while i < headers.len() {
        let key = headers[i].0.as_bytes();
        if !valid_header_key(key) {
            return None;
        }
        let Some(name) = lower_header_key(key) else {
            return None;
        };
        if !name.is(b"min_snapshot_token") && !name.is(b"descriptor_etag") {
            i += 1;
            continue;
        }
        if !valid_header_value(headers[i].1.as_bytes()) {
            return None;
        }
        if has_header_name(&out, &name) {
            return None;
        }
        out.push((name, headers[i].1.clone()));
        i += 1;
    }
    Some(out)
}

fn merge_one_field(pair: &(Text, Text), out: &mut Vec<(Text, Text)>) -> bool {
    let mut j = 0;
    while j < out.len() {
        if out[j].0 == pair.0 {
            return out[j].1 == pair.1;
        }
        j += 1;
    }
    out.push((pair.0.clone(), pair.1.clone()));
    true
}

fn apply_body_fields(body: &[(Text, Text)], out: &mut Vec<(Text, Text)>) -> bool {
    let mut i = 0;
    while i < body.len() {
        if !merge_one_field(&body[i], out) {
            return false;
        }
        i += 1;
    }
    true
}

fn find_query_start(raw: &[u8]) -> usize {
    let mut i = 1;
    while i < raw.len() {
        if raw[i] == b'?' {
            return i + 1;
        }
        i += 1;
    }
    raw.len()
}

fn has_gateway_field(fields: &[GatewayField], name: &Text) -> bool {
    let mut j = 0;
    while j < fields.len() {
        if fields[j].name == *name {
            return true;
        }
        j += 1;
    }
    false
}

fn all_fields_allowed(allowed: &[GatewayField], fields: &[(Text, Text)]) -> bool {
    let mut i = 0;
    while i < fields.len() {
        if !has_gateway_field(allowed, &fields[i].0) {
            return false;
        }
        i += 1;
    }
    true
}

impl Gateway {
    pub fn normalize(
        &self,
        method: &Text,
        target: &Text,
        body: &[(Text, Text)],
        headers: &[(Text, Text)],
    ) -> GatewayRequest {
        let mut result = GatewayRequest {
            rpc: self.rpc.clone(),
            request: Vec::new(),
            metadata: Vec::new(),
            ok: true,
            error: None,
        };
        let captured = match self.route(method, target) {
            Some(value) => value,
            None => {
                return gateway_error(result, "NO_ROUTE");
            }
        };
        let metadata = match normalize_headers(headers) {
            Some(value) => value,
            None => {
                return gateway_error(result, "INVALID_METADATA");
            }
        };
        result.metadata = metadata;
        let raw = target.as_bytes();
        let query_start = find_query_start(raw);
        let (_, query_raw) = raw.split_at(query_start);
        let query = match query_pairs(query_raw) {
            Some(value) => value,
            None => {
                return gateway_error(result, "INVALID_QUERY");
            }
        };
        let mut fields = captured;
        if !apply_body_fields(body, &mut fields) {
            return gateway_error(result, "CONFLICTING_FIELD");
        }
        if !apply_body_fields(&query, &mut fields) {
            return gateway_error(result, "CONFLICTING_FIELD");
        }
        if !all_fields_allowed(&self.fields, &fields) {
            return gateway_error(result, "UNKNOWN_FIELD");
        }
        result.request = fields;
        result
    }
}

#[derive(Clone)]
pub(crate) enum Address {
    Unbound,
    Concrete(Name),
    Wildcard(Pattern),
    /// An indirect name that resolved to nothing. It could have been any name
    /// these patterns match.
    Missing(Vec<Pattern>),
}

impl Address {
    fn is_unbound(&self) -> bool {
        matches!(self, Address::Unbound)
    }
}

/// The address is still the source resource for a `ParentOf` check.
/// Diagnosis uses only `supplied`, never the result of resolution.
pub(crate) struct Check {
    pub permission: Permission,
    pub target: Target,
    /// The key a refusal names. An upsert through an indirect name reports
    /// its update key for every requirement (§4.3).
    pub reported: Text,
    pub supplied: Text,
    /// A prefix of the supplied name was resolved before policy.
    pub indirect: bool,
    pub address: Address,
}

pub(crate) struct Item {
    pub checks: Vec<Check>,
    /// The name an AIP batch gives this item, whatever its permissions.
    pub address: Option<Address>,
    pub invalid: bool,
}

impl Item {
    /// The item names nothing its batch could act on.
    pub fn is_unnamed(&self) -> bool {
        matches!(&self.address, Some(Address::Unbound))
    }
}

pub(crate) struct Plan {
    pub operation: Vec<Check>,
    pub items: Vec<Item>,
    /// What an item naming nothing would require, for an empty batch.
    pub blank: Option<Item>,
    /// What an AIP singular request names, whatever its permissions.
    pub target: Option<Address>,
    /// The supplied top-level parent of a batch.
    pub parent: Option<Check>,
    pub partial: bool,
    pub allow_missing: bool,
    pub validate_only: bool,
    /// The whole request is refused once it is authorized. A partial batch
    /// counts only a defect of the request itself; each item keeps its own.
    pub invalid: bool,
}

/// HTTP/JSON transcoding normalization for AIP-127 style gateway inputs
/// (§4.2). Path captures, body members and query parameters are merged into
/// one request with exact scalar agreement; conflicting spellings, duplicate
/// query fields, ambiguous routes and malformed templates are rejected.
pub struct Gateway {
    pub rpc: Text,
    pub path: Text,
    pub method: Text,
    pub body: Option<Text>,
    pub suffix: Option<Text>,
    pub fields: Vec<GatewayField>,
}

impl Gateway {
    pub fn with_body(
        method: &Text,
        rpc: &Text,
        template: &Text,
        body: Option<Text>,
    ) -> Option<Self> {
        let Some(mut gateway) = Gateway::parse(method, rpc, template) else {
            return None;
        };
        gateway.body = body;
        Some(gateway)
    }
}

pub struct GatewayField {
    pub name: Text,
    pub path: Vec<GatewaySegment>,
}

pub enum GatewaySegment {
    Literal(Text),
    Single,
    Rest,
}

pub struct GatewayRequest {
    pub rpc: Text,
    pub request: Vec<(Text, Text)>,
    pub metadata: Vec<(Text, Text)>,
    pub ok: bool,
    pub error: Option<Text>,
}

fn parse_gateway_template_part(stem: &[u8], start: usize, end: usize) -> Option<GatewayField> {
    if end == start {
        return None;
    }
    let (_, tail) = stem.split_at(start);
    let (part, _) = tail.split_at(end - start);
    if part[0] == b'{' {
        if part.len() < 2 || part[part.len() - 1] != b'}' {
            return None;
        }
        let (_, inner_tail) = part.split_at(1);
        let (inside, _) = inner_tail.split_at(part.len() - 2);
        let eq = find_byte(inside, b'=');
        let (field_name, rest) = inside.split_at(eq);
        let name = snake(field_name);
        if !dotted_path(field_name) || name.is_empty() {
            return None;
        }
        let segments = if rest.is_empty() {
            let mut s = Vec::new();
            s.push(GatewaySegment::Single);
            s
        } else {
            let (_, raw_path) = rest.split_at(1);
            match parse_gateway_path(raw_path) {
                Some(value) => value,
                None => return None,
            }
        };
        Some(GatewayField {
            name,
            path: segments,
        })
    } else {
        if !literal_part(part) {
            return None;
        }
        let Ok(lit) = Text::parse(part) else {
            return None;
        };
        let mut path = Vec::new();
        path.push(GatewaySegment::Literal(lit));
        Some(GatewayField {
            name: Text::from(""),
            path,
        })
    }
}

fn parse_gateway_fields(stem: &[u8]) -> Option<Vec<GatewayField>> {
    let mut fields = Vec::new();
    let mut depth = 0usize;
    let mut part_start = 0usize;
    let mut i = 0usize;
    while i <= stem.len() {
        if i == stem.len() || (stem[i] == b'/' && depth == 0) {
            let Some(field) = parse_gateway_template_part(stem, part_start, i) else {
                return None;
            };
            fields.push(field);
            part_start = i + 1;
        }
        if i < stem.len() {
            if stem[i] == b'{' {
                depth += 1;
                if depth > 1 {
                    return None;
                }
            } else if stem[i] == b'}' {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
            }
        }
        i += 1;
    }
    if depth != 0 {
        return None;
    }
    Some(fields)
}

impl Gateway {
    pub fn parse(method: &Text, rpc: &Text, template: &Text) -> Option<Self> {
        let raw = template.as_bytes();
        if raw.is_empty() || raw[0] != b'/' {
            return None;
        }
        let (_, rest) = raw.split_at(1);
        let colon = find_byte(rest, b':');
        let (stem, suffix) = if colon < rest.len() {
            let (s, tail_with_colon) = rest.split_at(colon);
            let (_, tail) = tail_with_colon.split_at(1);
            if !camel_suffix(tail) {
                return None;
            }
            (s, parse_text_opt(tail))
        } else {
            (rest, None)
        };
        let Some(fields) = parse_gateway_fields(stem) else {
            return None;
        };
        Some(Self {
            rpc: rpc.clone(),
            path: template.clone(),
            method: method.clone(),
            body: default_body(template),
            suffix,
            fields,
        })
    }

    pub fn route(&self, method: &Text, target: &Text) -> Option<Vec<(Text, Text)>> {
        if self.method != *method {
            return None;
        }
        let raw = target.as_bytes();
        if raw.is_empty() || raw[0] != b'/' || raw.len() > 4_194_304 {
            return None;
        }
        let mut path_end = raw.len();
        let mut i = 1;
        while i < raw.len() {
            if raw[i] == b'?' {
                path_end = i;
                break;
            }
            i += 1;
        }
        let (_, after_slash) = raw.split_at(1);
        let (path_only, _) = after_slash.split_at(path_end - 1);
        let path_len = match &self.suffix {
            Some(suffix) => {
                let s = suffix.as_bytes();
                if path_only.len() <= s.len() + 1 {
                    return None;
                }
                let end = path_only.len();
                if path_only[end - s.len() - 1] != b':' {
                    return None;
                }
                if !bytes_match_at(path_only, end - s.len(), s) {
                    return None;
                }
                end - s.len() - 1
            }
            None => path_only.len(),
        };
        let (path, _) = path_only.split_at(path_len);
        let captured = match match_gateway_path(&self.fields, path) {
            Some(value) => value,
            None => return None,
        };
        Some(captured)
    }
}

fn camel_suffix(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return true;
    }
    if !matches!(bytes[0], b'a'..=b'z' | b'A'..=b'Z') {
        return false;
    }
    let mut i = 1;
    while i < bytes.len() {
        if !matches!(bytes[i], b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9') {
            return false;
        }
        i += 1;
    }
    true
}

fn literal_part(part: &[u8]) -> bool {
    if part.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < part.len() {
        if matches!(part[i], b'{' | b'}' | b'?' | b'#') {
            return false;
        }
        i += 1;
    }
    true
}

fn is_alnum_under(byte: u8, upper: bool) -> bool {
    matches!(byte, b'a'..=b'z')
        || (upper && matches!(byte, b'A'..=b'Z'))
        || matches!(byte, b'0'..=b'9')
        || byte == b'_'
}

fn component(bytes: &[u8], upper: bool) -> bool {
    if bytes.is_empty() {
        return false;
    }
    if !matches!(bytes[0], b'a'..=b'z') {
        return false;
    }
    let mut i = 1;
    while i < bytes.len() {
        if !is_alnum_under(bytes[i], upper) {
            return false;
        }
        i += 1;
    }
    true
}

fn dotted_path(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut start = 0;
    let mut i = 0;
    while i <= bytes.len() {
        if i == bytes.len() || bytes[i] == b'.' {
            let (_, tail) = bytes.split_at(start);
            let (part, _) = tail.split_at(i - start);
            if !component(part, false) {
                return false;
            }
            start = i + 1;
        }
        i += 1;
    }
    true
}

fn snake(bytes: &[u8]) -> Text {
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b >= b'A' && b <= b'Z' {
            out.push(b'_');
            out.push(b + 32);
        } else {
            out.push(b);
        }
        i += 1;
    }
    match Text::parse(&out) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
}

fn is_rest_bytes(part: &[u8]) -> bool {
    if part.len() != 2 {
        return false;
    }
    part[0] == b'*' && part[1] == b'*'
}

fn is_single_bytes(part: &[u8]) -> bool {
    if part.len() != 1 {
        return false;
    }
    part[0] == b'*'
}

fn parse_gateway_segment(raw: &[u8], start: usize, end: usize) -> Option<GatewaySegment> {
    let (_, tail) = raw.split_at(start);
    let (part, _) = tail.split_at(end - start);
    if part.is_empty() {
        return None;
    }
    if is_rest_bytes(part) {
        if end != raw.len() {
            return None;
        }
        Some(GatewaySegment::Rest)
    } else if is_single_bytes(part) {
        Some(GatewaySegment::Single)
    } else if is_dash_bytes(part) || crate::name::valid_segment(part) {
        match Text::parse(part) {
            Ok(value) => Some(GatewaySegment::Literal(value)),
            Err(_) => None,
        }
    } else {
        None
    }
}

fn parse_gateway_path(raw: &[u8]) -> Option<Vec<GatewaySegment>> {
    if raw.is_empty() {
        return None;
    }
    let mut out = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i <= raw.len() {
        if i == raw.len() || raw[i] == b'/' {
            let seg = match parse_gateway_segment(raw, start, i) {
                Some(s) => s,
                None => return None,
            };
            out.push(seg);
            start = i + 1;
        }
        i += 1;
    }
    Some(out)
}

/// A route without a custom verb sends its whole body. One with a verb names
/// its body field separately, through `with_body`.
fn default_body(template: &Text) -> Option<Text> {
    let raw = template.as_bytes();
    if find_byte(raw, b':') < raw.len() {
        return None;
    }
    Some(Text::from("*"))
}

fn is_dash_bytes(part: &[u8]) -> bool {
    if part.len() != 1 {
        return false;
    }
    part[0] == b'-'
}

/// Percent-encoding belongs to the URL, not the name: each raw segment is
/// decoded once, and the segment rule reads the result (§3.4). A separator,
/// dot segment or percent sign that was encoded is therefore still refused.
fn push_gateway_segment(path: &[u8], start: usize, end: usize, segments: &mut Vec<Text>) -> bool {
    let (_, tail) = path.split_at(start);
    let (part, _) = tail.split_at(end - start);
    let Some(part) = percent_decode(part, false) else {
        return false;
    };
    if !crate::name::valid_segment(&part) && !is_dash_bytes(&part) {
        return false;
    }
    let Ok(text) = Text::parse(&part) else {
        return false;
    };
    segments.push(text);
    true
}

fn split_gateway_segments(path: &[u8]) -> Option<Vec<Text>> {
    let mut segments: Vec<Text> = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i <= path.len() {
        if i == path.len() || path[i] == b'/' {
            if !push_gateway_segment(path, start, i, &mut segments) {
                return None;
            }
            start = i + 1;
        }
        i += 1;
    }
    Some(segments)
}

fn append_captured_segment(captured: &mut Vec<u8>, seg: &Text) {
    if !captured.is_empty() {
        captured.push(b'/');
    }
    captured.extend_from_slice(seg.as_bytes());
}

fn append_rest_segments(segments: &[Text], start: usize, is_capture: bool, captured: &mut Vec<u8>) {
    let mut k = start;
    while k < segments.len() {
        if is_capture {
            append_captured_segment(captured, &segments[k]);
        }
        k += 1;
    }
}

fn match_one_gateway_field(
    field: &GatewayField,
    segments: &[Text],
    cursor: &mut usize,
    out: &mut Vec<(Text, Text)>,
) -> bool {
    let spec = &field.path;
    let is_capture = !field.name.is_empty();
    let mut captured: Vec<u8> = Vec::new();
    let mut si = 0;
    while si < spec.len() {
        if *cursor >= segments.len() {
            return false;
        }
        let segment = &segments[*cursor];
        match &spec[si] {
            GatewaySegment::Literal(literal) => {
                if *literal != *segment {
                    return false;
                }
                if is_capture {
                    append_captured_segment(&mut captured, segment);
                }
                *cursor += 1;
            }
            GatewaySegment::Single => {
                if is_capture {
                    append_captured_segment(&mut captured, segment);
                }
                *cursor += 1;
            }
            GatewaySegment::Rest => {
                append_rest_segments(segments, *cursor, is_capture, &mut captured);
                *cursor = segments.len();
                si += 1;
                break;
            }
        }
        si += 1;
    }
    if si != spec.len() {
        return false;
    }
    if is_capture {
        let Ok(value) = Text::parse(&captured) else {
            return false;
        };
        out.push((field.name.clone(), value));
    }
    true
}

fn match_gateway_path(fields: &[GatewayField], path: &[u8]) -> Option<Vec<(Text, Text)>> {
    let Some(segments) = split_gateway_segments(path) else {
        return None;
    };
    let mut out = Vec::new();
    let mut fi = 0;
    let mut cursor = 0;
    while fi < fields.len() {
        if !match_one_gateway_field(&fields[fi], &segments, &mut cursor, &mut out) {
            return None;
        }
        fi += 1;
    }
    if cursor != segments.len() {
        return None;
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::{
        AccessClass, Binding, Catalog, Disposition, MethodEffect, PartialSuccess, Requirement,
        Target,
    };
    use crate::guards::{Member, Shape, Write, Writer};

    fn text(value: &str) -> Text {
        Text::from(value)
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
            let utf8 = |value: &Text| String::from_utf8(value.as_bytes().to_vec()).unwrap();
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
            matches!(&plan.operation[0].address, Address::Concrete(name) if name.to_bytes() == b"widgets/w1")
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
                messages: vec![vec![Member {
                    name: text("owner"),
                    child: None,
                    collection: false,
                    output_only: false,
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

    #[test]
    fn gateway_normalizes_path_query_body_and_rejects_conflicts() {
        let route = Gateway::parse(
            &text("GET"),
            &text("widgets.v1.WidgetService/GetWidget"),
            &text("/v1/{name=widgets/*}"),
        )
        .unwrap();
        let result = route.normalize(
            &text("GET"),
            &text("/v1/widgets/w1?name=widgets/w1"),
            &[],
            &[
                (text("Descriptor-ETag"), text("\"abc\"")),
                (text("X-Other"), text("ignored")),
            ],
        );
        assert!(
            result.ok,
            "{:?}",
            result.error.map(|e| e.as_bytes().to_vec())
        );
        assert_eq!(result.request.len(), 1);
        assert_eq!(result.request[0].0.as_bytes(), b"name");
        assert_eq!(result.request[0].1.as_bytes(), b"widgets/w1");
        assert_eq!(result.metadata.len(), 1);

        let conflict = route.normalize(
            &text("GET"),
            &text("/v1/widgets/w1?name=widgets/w2"),
            &[],
            &[],
        );
        assert!(!conflict.ok);
        assert_eq!(conflict.error.unwrap().as_bytes(), b"CONFLICTING_FIELD");

        assert!(Gateway::parse(&text("GET"), &text("rpc"), &text("relative")).is_none());
        assert!(Gateway::parse(&text("GET"), &text("rpc"), &text("/v1/{bad")).is_none());
    }
}
