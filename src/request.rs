//! Decoding and binding for both `authorize` and `offer` (§§4.2–4.5).
//! The decoder preserves field presence. Binding keeps failed targets and
//! original item positions so validation cannot hide a policy denial.

use crate::alias::{self, Alias};
use crate::descriptor::schema::Schema;
use crate::descriptor::{Binding, Method, Permission, Target};
use crate::guards::{Selection, Write, Writer};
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

    #[allow(dead_code)]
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
    #[allow(dead_code)]
    repeated: bool,
}

fn parse_segment(part: &Text) -> Segment {
    let bytes = part.as_bytes();
    if bytes.len() >= 2 && bytes[bytes.len() - 2] == b'[' && bytes[bytes.len() - 1] == b']' {
        let (head, _) = bytes.split_at(bytes.len() - 2);
        let name = match Text::parse(head) {
            Ok(value) => value,
            Err(_) => part.clone(),
        };
        Segment {
            name,
            repeated: true,
        }
    } else {
        Segment {
            name: part.clone(),
            repeated: false,
        }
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

fn root_field_idx(message: &Message, name: &Text) -> Option<usize> {
    let row = &message.rows[0];
    let mut i = 0;
    while i < row.fields.len() {
        if row.fields[i].name == *name {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn count_items(message: &Message, container: &Text) -> usize {
    match root_field_idx(message, container) {
        Some(idx) => message.rows[0].fields[idx].values.len(),
        None => 0,
    }
}

fn item_row(message: &Message, container: &Text, index: usize) -> Option<usize> {
    let idx = match root_field_idx(message, container) {
        Some(value) => value,
        None => return None,
    };
    let field = &message.rows[0].fields[idx];
    if index >= field.values.len() {
        return None;
    }
    match field.values[index] {
        Value::Message(child) => Some(child),
        _ => None,
    }
}

fn scalar_item(message: &Message, container: &Text, index: usize) -> Option<Text> {
    let idx = match root_field_idx(message, container) {
        Some(value) => value,
        None => return None,
    };
    let field = &message.rows[0].fields[idx];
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

fn hoisted_field(method: &Method, path: &Text) -> Option<Text> {
    let container = match per_item_container(path) {
        Some(value) => value,
        None => return None,
    };
    let item_path = item_field(path, &container);
    let top = first_segment_bytes(item_path.as_bytes());
    let name = match Text::parse(&top) {
        Ok(value) => value,
        Err(_) => return None,
    };
    let candidate = if container.is(b"requests") {
        name.clone()
    } else {
        container.join("[]", &name)
    };
    let Some(batch) = &method.batch else {
        return None;
    };
    if contains_text(&batch.hoisted, &candidate) {
        Some(name)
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

fn binding_supplied(
    message: &Message,
    method: &Method,
    binding: &Binding,
    container: &Text,
    index: usize,
    path: &Text,
) -> Text {
    let item_path = item_field(path, container);
    if item_path.is_empty() {
        if let Some(value) = scalar_item(message, container, index) {
            return value;
        }
    } else if let Some(row) = item_row(message, container, index) {
        if let Ok(value) = row_string(message, row, &item_path) {
            if !value.is_empty() {
                return value;
            }
        }
    }
    if matches!(binding.target, Target::Parent(_)) {
        if let Some(batch) = &method.batch {
            if batch.parent.is_some() {
                if let Some(top) = top_parent_text(message) {
                    return top;
                }
            }
        }
    }
    Text::from("")
}

fn has_per_item_requirement(method: &Method) -> bool {
    let mut i = 0;
    while i < method.requirements.len() {
        if method.requirements[i].binding.per_item {
            return true;
        }
        i += 1;
    }
    false
}

fn batch_container(method: &Method) -> Option<Text> {
    if let Some(batch) = &method.batch {
        Some(batch.items.clone())
    } else {
        None
    }
}

fn bind_one(
    _message: &Message,
    binding: &Binding,
    permission: &Permission,
    supplied: &Text,
    aliases: &[Alias],
) -> Check {
    let mut effective = supplied.clone();
    if let Some(found) = alias::find_text(aliases, supplied.as_bytes()) {
        if let Some(canonical) = &found.resolved {
            if let Ok(text) = Text::parse(&canonical.to_bytes()) {
                effective = text;
            }
        }
    }
    let located = match &binding.target {
        Target::Root => Address::Concrete(Name::root()),
        Target::ParentOf(_) => {
            let patterns = parent_patterns(&binding.patterns);
            parent_of_address(&locate(binding, &effective), &patterns)
        }
        _ => locate(binding, &effective),
    };
    Check {
        permission: permission.clone(),
        target: binding.target.clone(),
        supplied: supplied.clone(),
        address: located,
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
            supplied: Text::from(""),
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
            address: Address::Unbound,
            invalid: false,
        });
        cur += 1;
    }
    true
}

fn bind_item_check(
    message: &Message,
    method: &Method,
    requirement: &crate::descriptor::Requirement,
    container: &Text,
    path: &Text,
    index: usize,
    items: &mut Vec<Item>,
    parent_items: &mut Vec<Option<Address>>,
    aliases: &[Alias],
) {
    let supplied = binding_supplied(
        message,
        method,
        &requirement.binding,
        container,
        index,
        path,
    );
    let check = bind_one(
        message,
        &requirement.binding,
        &requirement.permission,
        &supplied,
        aliases,
    );
    if index < parent_items.len() {
        parent_items[index] = Some(check.address.clone());
    }
    if index < items.len() {
        if items[index].address.is_unbound() {
            items[index].address = check.address.clone();
        }
        items[index].checks.push(check);
    }
}

#[allow(dead_code)]
fn bind_per_item(
    message: &Message,
    method: &Method,
    requirement: &crate::descriptor::Requirement,
    container: &Text,
    path: &Text,
    items: &mut Vec<Item>,
    parent_items: &mut Vec<Option<Address>>,
    aliases: &[Alias],
) {
    let count = count_items(message, container);
    let mut i = 0;
    while i < count {
        ensure_item(items, i);
        bind_item_check(
            message,
            method,
            requirement,
            container,
            path,
            i,
            items,
            parent_items,
            aliases,
        );
        i += 1;
    }
}

fn collect_requirement(
    message: &Message,
    method: &Method,
    requirement: &crate::descriptor::Requirement,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    parent_items: &mut Vec<Option<Address>>,
    aliases: &[Alias],
) {
    let path = match &requirement.binding.target {
        Target::Root => {
            if !requirement.binding.per_item {
                let active = match &requirement.condition {
                    None => true,
                    Some(condition) => condition_true(message, 0, condition),
                };
                if active {
                    operation.push(collect_permission(
                        message,
                        &requirement.binding,
                        &requirement.permission,
                        aliases,
                    ));
                }
                return;
            }
            let container = match batch_container(method) {
                Some(value) => value,
                None => Text::from("requests"),
            };
            let count = count_items(message, &container);
            let mut i = 0;
            while i < count {
                ensure_item(items, i);
                let active = match &requirement.condition {
                    None => true,
                    Some(condition) => condition_active(message, method, condition, i),
                };
                if active {
                    let check = collect_permission(
                        message,
                        &requirement.binding,
                        &requirement.permission,
                        aliases,
                    );
                    if i < parent_items.len() {
                        parent_items[i] = Some(check.address.clone());
                    }
                    if i < items.len() {
                        items[i].checks.push(check);
                    }
                }
                i += 1;
            }
            return;
        }
        Target::Resource(path) | Target::Parent(path) | Target::ParentOf(path) => path.clone(),
    };
    if requirement.binding.per_item {
        let container = match per_item_container(&path) {
            Some(value) => value,
            None => Text::from("requests"),
        };
        let count = count_items(message, &container);
        let mut i = 0;
        while i < count {
            ensure_item(items, i);
            let active = match &requirement.condition {
                None => true,
                Some(condition) => condition_active(message, method, condition, i),
            };
            if active {
                bind_item_check(
                    message,
                    method,
                    requirement,
                    &container,
                    &path,
                    i,
                    items,
                    parent_items,
                    aliases,
                );
            }
            i += 1;
        }
        return;
    }
    let active = match &requirement.condition {
        None => true,
        Some(condition) => condition_true(message, 0, condition),
    };
    if active {
        operation.push(collect_permission(
            message,
            &requirement.binding,
            &requirement.permission,
            aliases,
        ));
    }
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

fn resource_row(message: &Message, writer: &Writer, index: usize) -> Option<usize> {
    if writer.binding.per_item {
        let container = match per_item_container(&writer.body) {
            Some(value) => value,
            None => Text::from("requests"),
        };
        let item = match item_row(message, &container, index) {
            Some(value) => value,
            None => return None,
        };
        let body = item_field(&writer.body, &container);
        let segments = split_segments(&body);
        if segments.is_empty() {
            Some(item)
        } else {
            let mut current = item;
            let mut i = 0;
            while i < segments.len() && i + 1 < segments.len() {
                let row = &message.rows[current];
                let Some(field) = row.field(segments[i].name.as_bytes()) else {
                    return None;
                };
                if field.values.len() != 1 {
                    return None;
                }
                let Value::Message(next) = field.values[0] else {
                    return None;
                };
                current = next;
                i += 1;
            }
            if segments.is_empty() {
                Some(current)
            } else if let Some(field) =
                message.rows[current].field(segments[segments.len() - 1].name.as_bytes())
            {
                if field.values.len() == 1 {
                    if let Value::Message(next) = field.values[0] {
                        return Some(next);
                    }
                }
                None
            } else {
                None
            }
        }
    } else {
        let segments = split_segments(&writer.body);
        if segments.is_empty() {
            return Some(0);
        }
        let mut current = 0;
        let mut i = 0;
        while i < segments.len() {
            let row = &message.rows[current];
            let Some(field) = row.field(segments[i].name.as_bytes()) else {
                return Some(current);
            };
            if field.values.len() != 1 {
                return None;
            }
            let Value::Message(next) = field.values[0] else {
                return None;
            };
            current = next;
            i += 1;
        }
        Some(current)
    }
}

fn writer_mask(
    message: &Message,
    method: &Method,
    writer: &Writer,
    index: usize,
) -> Option<Vec<Text>> {
    if writer.binding.per_item {
        let container = match per_item_container(&writer.body) {
            Some(value) => value,
            None => Text::from("requests"),
        };
        if let Some(row_index) = item_row(message, &container, index) {
            if let Some(field) = message.rows[row_index].field(b"update_mask") {
                if let Some(mask) = mask_from_field(message, field) {
                    return Some(mask);
                }
            }
        }
    } else if let Some(field) = message.rows[0].field(b"update_mask") {
        if let Some(mask) = mask_from_field(message, field) {
            return Some(mask);
        }
    }
    hoisted_mask(message, method)
}

fn writer_upsert(message: &Message, method: &Method, writer: &Writer, index: usize) -> bool {
    if writer.binding.per_item {
        let container = match per_item_container(&writer.body) {
            Some(value) => value,
            None => Text::from("requests"),
        };
        if let Some(row_index) = item_row(message, &container, index) {
            if let Some(field) = message.rows[row_index].field(b"allow_missing") {
                if field.values.len() == 1 {
                    if let Value::Word(word) = field.values[0] {
                        return word != 0;
                    }
                }
            }
        }
    } else if let Some(field) = message.rows[0].field(b"allow_missing") {
        if field.values.len() == 1 {
            if let Value::Word(word) = field.values[0] {
                return word != 0;
            }
        }
    }
    if let Some(hoisted) = hoisted_allow_missing(message, method) {
        return hoisted;
    }
    false
}

fn writer_container(body: &Text) -> Text {
    let fallback = Text::from("requests");
    match per_item_container(body) {
        Some(value) => value,
        None => fallback,
    }
}

fn writer_target_supplied(message: &Message, writer: &Writer, index: usize) -> Text {
    let empty = Text::from("");
    let path = match &writer.binding.target {
        Target::Resource(path) | Target::Parent(path) | Target::ParentOf(path) => path,
        Target::Root => return empty,
    };
    if writer.binding.per_item {
        let container = writer_container(&writer.body);
        if let Some(row) = item_row(message, &container, index) {
            let item_path = item_field(path, &container);
            return match row_string(message, row, &item_path) {
                Ok(value) => value,
                Err(_) => empty,
            };
        }
        return empty;
    }
    match row_string(message, 0, path) {
        Ok(value) => value,
        Err(_) => empty,
    }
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

fn writer_path_flags(writer: &Writer, path: &Text) -> (bool, bool, bool, bool) {
    let mut i = 0;
    while i < writer.fields.len() {
        if writer.fields[i].path == *path {
            let message = writer.fields[i].message;
            let collection = writer.fields[i].collection;
            let oneof = writer.fields[i].oneof.is_some();
            let map = writer.fields[i].map;
            let singular = message && !collection;
            let grouped = message && collection;
            return (singular, oneof, grouped, map);
        }
        i += 1;
    }
    (false, false, false, false)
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

fn star_path(path: &Text) -> Text {
    let mut bytes = path.as_bytes().to_vec();
    bytes.extend_from_slice(b".*");
    match Text::parse(&bytes) {
        Ok(value) => value,
        Err(_) => Text::from(""),
    }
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

fn map_value_row(message: &Message, entry_row: usize) -> Option<usize> {
    let mut i = 0;
    while i < message.rows[entry_row].fields.len() {
        let field = &message.rows[entry_row].fields[i];
        if field.name.is(b"value") && field.populated {
            if let Some(child) = first_message_row(field) {
                return Some(child);
            }
        }
        i += 1;
    }
    None
}

fn collect_collection_populated(
    message: &Message,
    field: &Field,
    wildcard: &Text,
    is_map: bool,
    stack: &mut Vec<(usize, Text)>,
    out: &mut Vec<Text>,
) -> bool {
    let mut v = 0;
    let mut pushed = false;
    while v < field.values.len() {
        if let Value::Message(child) = field.values[v] {
            if is_map {
                if let Some(value_row) = map_value_row(message, child) {
                    if row_has_populated(message, value_row) {
                        stack.push((value_row, wildcard.clone()));
                        pushed = true;
                    } else {
                        out.push(wildcard.clone());
                        pushed = true;
                    }
                }
            } else if row_has_populated(message, child) {
                stack.push((child, wildcard.clone()));
                pushed = true;
            } else {
                out.push(wildcard.clone());
                pushed = true;
            }
        }
        v += 1;
    }
    pushed
}

fn process_populated_field(
    message: &Message,
    current_row: usize,
    index: usize,
    prefix: &Text,
    writer: &Writer,
    stack: &mut Vec<(usize, Text)>,
    out: &mut Vec<Text>,
) {
    let field = &message.rows[current_row].fields[index];
    if !field.populated {
        return;
    }
    let path = join_path_text(prefix, &field.name);
    let (singular_message, oneof, collection_message, is_map) = writer_path_flags(writer, &path);
    if singular_message {
        if let Some(child) = first_message_row(field) {
            if !row_has_populated(message, child) {
                if oneof {
                    out.push(path);
                }
            } else {
                stack.push((child, path));
            }
        } else {
            out.push(path);
        }
    } else if collection_message {
        out.push(path.clone());
        let wildcard = star_path(&path);
        if !collect_collection_populated(message, field, &wildcard, is_map, stack, out) {
            out.push(path);
        }
    } else {
        out.push(path);
    }
}

fn collect_row_populated(
    message: &Message,
    row: usize,
    prefix: &Text,
    writer: &Writer,
    stack: &mut Vec<(usize, Text)>,
    out: &mut Vec<Text>,
) {
    let mut i = message.rows[row].fields.len();
    while i > 0 {
        i -= 1;
        process_populated_field(message, row, i, prefix, writer, stack, out);
    }
}

fn collect_populated(message: &Message, row: usize, writer: &Writer, out: &mut Vec<Text>) {
    let empty = Text::from("");
    let mut stack: Vec<(usize, Text)> = Vec::new();
    stack.push((row, empty));
    let mut at = 0;
    while at < stack.len() {
        let current_row = stack[at].0;
        let prefix = stack[at].1.clone();
        at += 1;
        collect_row_populated(message, current_row, &prefix, writer, &mut stack, out);
    }
}

fn writer_selection(
    message: &Message,
    method: &Method,
    writer: &Writer,
    index: usize,
) -> Selection {
    let Some(row_index) = resource_row(message, writer, index) else {
        return Selection {
            populated: None,
            mask: writer_mask(message, method, writer, index),
            upsert: writer_upsert(message, method, writer, index),
        };
    };
    let mut populated = Vec::new();
    collect_populated(message, row_index, writer, &mut populated);
    Selection {
        populated: Some(populated),
        mask: writer_mask(message, method, writer, index),
        upsert: writer_upsert(message, method, writer, index),
    }
}

fn push_writer_check(
    writer: &Writer,
    is_per_item_req: bool,
    index: usize,
    check: Check,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    parent_items: &mut Vec<Option<Address>>,
) {
    if writer.binding.per_item {
        ensure_item(items, index);
        if index < parent_items.len() {
            parent_items[index] = Some(check.address.clone());
        }
        items[index].checks.push(check);
    } else if is_per_item_req {
        ensure_item(items, index);
        items[index].checks.push(check);
    } else {
        operation.push(check);
    }
}

fn apply_writer_guards(
    message: &Message,
    method: &Method,
    writer: &Writer,
    index: usize,
    upsert: bool,
    guards: &[Permission],
    supplied: &Text,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    parent_items: &mut Vec<Option<Address>>,
    aliases: &[Alias],
) {
    let is_per_item_req = matches!(
        method.disposition,
        crate::descriptor::Disposition::Requirements
    ) && !method.requirements.is_empty()
        && has_per_item_requirement(method);
    let mut j = 0;
    while j < guards.len() {
        let check = bind_one(message, &writer.binding, &guards[j], supplied, aliases);
        push_writer_check(
            writer,
            is_per_item_req,
            index,
            check,
            operation,
            items,
            parent_items,
        );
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
                push_writer_check(
                    writer,
                    is_per_item_req,
                    index,
                    parent_check,
                    operation,
                    items,
                    parent_items,
                );
            }
        }
        j += 1;
    }
}

fn writer_item_count(message: &Message, writer: &Writer) -> usize {
    if writer.binding.per_item {
        let container = writer_container(&writer.body);
        count_items(message, &container)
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
    parent_items: &mut Vec<Option<Address>>,
    aliases: &[Alias],
) -> bool {
    let Some(writer) = &method.writer else {
        return false;
    };
    let selection = writer_selection(message, method, writer, index);
    let upsert = selection.upsert;
    let writes = writer.select(&selection);
    let supplied = writer_target_supplied(message, writer, index);
    apply_writer_guards(
        message,
        method,
        writer,
        index,
        upsert,
        &writes.guards,
        &supplied,
        operation,
        items,
        parent_items,
        aliases,
    );
    writes.invalid
}

fn apply_writer(
    message: &Message,
    method: &Method,
    operation: &mut Vec<Check>,
    items: &mut Vec<Item>,
    parent_items: &mut Vec<Option<Address>>,
    aliases: &[Alias],
) -> bool {
    let count = match &method.writer {
        Some(writer) => writer_item_count(message, writer),
        None => return false,
    };
    let mut invalid = false;
    let mut index = 0;
    while index < count {
        if apply_writer_step(
            message,
            method,
            index,
            operation,
            items,
            parent_items,
            aliases,
        ) {
            invalid = true;
        }
        index += 1;
    }
    invalid
}

#[allow(dead_code)]
fn header_string(message: &Message, name: &[u8]) -> Option<Text> {
    let field = match message.rows[0].field(name) {
        Some(value) => value,
        None => return None,
    };
    if field.values.len() != 1 {
        return None;
    }
    let Value::Bytes(bytes) = &field.values[0] else {
        return None;
    };
    parse_text_opt(bytes)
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

fn hoisted_mask(message: &Message, method: &Method) -> Option<Vec<Text>> {
    let Some(batch) = &method.batch else {
        return None;
    };
    if !has_hoisted_name(&batch.hoisted, b"update_mask") {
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

fn hoisted_allow_missing(message: &Message, method: &Method) -> Option<bool> {
    let Some(batch) = &method.batch else {
        return None;
    };
    if !has_hoisted_name(&batch.hoisted, b"allow_missing") {
        return None;
    }
    header_bool(message, b"allow_missing")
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

fn common_parent(left: &Text, right: &Text) -> bool {
    if left.is_empty() || right.is_empty() {
        return left == right;
    }
    if left == right {
        return true;
    }
    left.is(b"-") || right.is(b"-")
}

fn batch_top_parent_text(message: &Message, has_parent: bool) -> Option<Text> {
    if !has_parent {
        return None;
    }
    match message.rows[0].field(b"parent") {
        Some(field) => field_text(field),
        None => None,
    }
}

fn batch_hoisted_conflict(message: &Message, method: &Method) -> bool {
    let Some(container) = batch_container(method) else {
        return false;
    };
    let Some(batch) = &method.batch else {
        return false;
    };
    let count = count_items(message, &container);
    let top_mask = hoisted_mask(message, method);
    let top_allow = hoisted_allow_missing(message, method);
    let top_parent = batch_top_parent_text(message, batch.parent.is_some());
    let mut i = 0;
    while i < count {
        if let (Some(top), Some(child)) = (&top_mask, &item_child_mask(message, &container, i)) {
            if !masks_agree(top, child) {
                return true;
            }
        }
        if let (Some(top), Some(child)) =
            (top_allow, item_child_allow_missing(message, &container, i))
        {
            if top != child {
                return true;
            }
        }
        if let Some(top) = &top_parent {
            if let Some(row_index) = item_row(message, &container, i) {
                if let Some(item_parent) = message.rows[row_index].field(b"parent") {
                    if let Some(child) = field_text(item_parent) {
                        if !common_parent(top, &child) {
                            return true;
                        }
                    }
                }
            }
        }
        i += 1;
    }
    false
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

fn item_has_parent(message: &Message, container: &Text, index: usize) -> bool {
    if let Some(row_index) = item_row(message, container, index) {
        if message.rows[row_index].field(b"parent").is_some() {
            return true;
        }
    }
    false
}

fn has_top_parent_field(message: &Message, has_parent: bool) -> bool {
    if !has_parent {
        return false;
    }
    message.rows[0].field(b"parent").is_some()
}

fn batch_items_invalid(message: &Message, method: &Method) -> bool {
    let Some(batch) = &method.batch else {
        return false;
    };
    let container = batch.items.clone();
    let count = count_items(message, &container);
    let has_top_parent = has_top_parent_field(message, batch.parent.is_some());
    let mut i = 0;
    while i < count {
        if item_row(message, &container, i).is_none()
            && scalar_item(message, &container, i).is_none()
        {
            return true;
        }
        if batch.parent.is_some() && !has_top_parent && !item_has_parent(message, &container, i) {
            return true;
        }
        i += 1;
    }
    false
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

#[allow(dead_code)]
fn bind_message(method: &Method, message: &Message) -> Plan {
    bind_message_with_aliases(method, message, &[])
}

fn bind_message_with_aliases(method: &Method, message: &Message, aliases: &[Alias]) -> Plan {
    let mut operation = Vec::new();
    let mut items = Vec::new();
    let mut parent_items = Vec::new();
    let mut invalid = false;
    let mut i = 0;
    while i < method.requirements.len() {
        collect_requirement(
            message,
            method,
            &method.requirements[i],
            &mut operation,
            &mut items,
            &mut parent_items,
            aliases,
        );
        i += 1;
    }
    if apply_writer(
        message,
        method,
        &mut operation,
        &mut items,
        &mut parent_items,
        aliases,
    ) {
        invalid = true;
    }
    let mut parent = None;
    if let Some(batch) = &method.batch {
        if let Some(binding) = &batch.parent {
            if !method.requirements.is_empty() {
                let check = collect_permission(
                    message,
                    binding,
                    &method.requirements[0].permission,
                    aliases,
                );
                parent = Some(check.address);
            }
        }
    }
    if batch_hoisted_conflict(message, method) || batch_items_invalid(message, method) {
        invalid = true;
    }
    let allow_missing = match hoisted_allow_missing(message, method) {
        Some(value) => value,
        None => flag(message, b"allow_missing"),
    };
    Plan {
        operation,
        items,
        parent,
        partial: batch_partial(method, message),
        allow_missing,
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
        let body = match match_raw_body(template) {
            Some(value) => value,
            None => return None,
        };
        Some(Self {
            rpc: rpc.clone(),
            path: template.clone(),
            method: method.clone(),
            body,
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

fn match_raw_body(template: &Text) -> Option<Option<Text>> {
    let raw = template.as_bytes();
    let mut suffix_start = raw.len();
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b':' {
            suffix_start = i;
            break;
        }
        i += 1;
    }
    if suffix_start == raw.len() {
        return Some(Some(Text::from("*")));
    }
    let mut stem_end = suffix_start;
    // A custom verb suffix (":search") is not a body selector. The body
    // selector is carried separately by the caller when configured; an empty
    // colon tail selects no body.
    if stem_end > 0 {
        let _ = stem_end;
        stem_end = 0;
        let _ = stem_end;
    }
    Some(None)
}

fn is_dash_bytes(part: &[u8]) -> bool {
    if part.len() != 1 {
        return false;
    }
    part[0] == b'-'
}

fn push_gateway_segment(path: &[u8], start: usize, end: usize, segments: &mut Vec<Text>) -> bool {
    let (_, tail) = path.split_at(start);
    let (part, _) = tail.split_at(end - start);
    if part.is_empty() {
        return false;
    }
    if !crate::name::valid_segment(part) && !is_dash_bytes(part) {
        return false;
    }
    let Ok(text) = Text::parse(part) else {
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
    use crate::guards::{Field as GuardField, Write, Writer};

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
            fields: vec![GuardField {
                path: text("owner"),
                message: false,
                collection: false,
                map: false,
                output_only: false,
                oneof: None,
                guard: Some(guard),
            }],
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
