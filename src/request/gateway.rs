//! AIP-127 HTTP transcoding into the same ProtoJSON call the RPC binder accepts.
use super::{EncodedCall, Encoding, bytes_match_at, parse_text_opt, split_segments};
use crate::descriptor::{
    Catalog, Method,
    schema::{Column, Schema},
};
use crate::json::{self, Document, Value, push_json_string};
use alloc::{string::String, vec::Vec};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HttpMethod {
    Get,
    Post,
    Put,
    Patch,
    Delete,
}

/// A routing or transcoding failure. Never contains a request value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum GatewayError {
    UnknownMethod,
    InvalidTemplate,
    InvalidBodyMapping,
    NoRoute,
    InvalidMetadata,
    InvalidQuery,
    UnknownField,
    ConflictingField,
    MalformedBody,
    TooLarge,
}

impl core::fmt::Display for GatewayError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::UnknownMethod => "RPC not in this catalog",
            Self::InvalidTemplate => "invalid HTTP route template",
            Self::InvalidBodyMapping => "invalid HTTP body mapping",
            Self::NoRoute => "HTTP request does not match this route",
            Self::InvalidMetadata => "invalid or repeated HTTP metadata",
            Self::InvalidQuery => "malformed HTTP query",
            Self::UnknownField => "unrecognized request field",
            Self::ConflictingField => "conflicting HTTP field bindings",
            Self::MalformedBody => "invalid ProtoJSON request",
            Self::TooLarge => "request exceeds the message limit",
        })
    }
}

impl core::error::Error for GatewayError {}

/// A checked route tied to the descriptor interpretation used at startup.
pub struct Gateway<'a> {
    catalog: &'a Catalog,
    method: &'a Method,
    verb: HttpMethod,
    body: Option<String>,
    suffix: Option<String>,
    fields: Vec<GatewayField>,
}

struct GatewayField {
    name: String,
    path: Vec<GatewaySegment>,
}

enum GatewaySegment {
    Literal(String),
    Single,
    Rest,
}

/// The normalized request and opaque transport metadata. The latter is
/// never an authenticated identity, credential or grant.
pub struct GatewayRequest {
    pub call: EncodedCall,
    pub metadata: Vec<(String, String)>,
}

type Result<T> = core::result::Result<T, GatewayError>;

impl<'a> Gateway<'a> {
    /// Register one route of `google.api.http`. `body` is `None`, `Some("*")`
    /// for every field the path does not bind, or a single top-level protobuf
    /// field that is neither repeated nor a variable of the path (AIP-127).
    pub fn new(
        catalog: &'a Catalog,
        rpc: &str,
        verb: HttpMethod,
        template: &str,
        body: Option<&str>,
    ) -> Result<Self> {
        let Some(method) = catalog.method(rpc) else {
            return Err(GatewayError::UnknownMethod);
        };
        let Some((fields, suffix)) = template_parts(template) else {
            return Err(GatewayError::InvalidTemplate);
        };
        validate_fields(&catalog.schema, method, &fields)?;
        let body = body_mapping(&catalog.schema, method, verb, &fields, body)?;
        Ok(Self {
            catalog,
            method,
            verb,
            body,
            suffix,
            fields,
        })
    }

    /// Split the raw request target before percent-decoding segments once.
    /// Supply the raw JSON body and individual header values, never a
    /// comma-joined map. The returned call can be borrowed by both engines.
    pub fn normalize(
        &self,
        verb: HttpMethod,
        target: &str,
        body: &[u8],
        headers: &[(String, String)],
    ) -> Result<GatewayRequest> {
        let Some(captures) = self.captures(verb, target) else {
            return Err(GatewayError::NoRoute);
        };
        let Some(metadata) = normalize_headers(headers) else {
            return Err(GatewayError::InvalidMetadata);
        };
        let raw = target.as_bytes();
        let mark = find_byte(raw, b'?');
        let start = if mark == raw.len() { mark } else { mark + 1 };
        let (_, query_raw) = raw.split_at(start);
        let Some(query) = query_pairs(query_raw) else {
            return Err(GatewayError::InvalidQuery);
        };
        let mut doc = parse_body(&self.body, body)?;
        let schema = &self.catalog.schema;
        merge(schema, self.method, &mut doc, &captures, None)?;
        merge(schema, self.method, &mut doc, &query, Some(&self.body))?;
        let bytes = render(&doc)?;
        // Resolve oneofs, map keys, enum values and physical limits with
        // the RPC decoder, not a second set of JSON validation rules.
        if let Err(_) = super::json::decode(schema, self.method, &bytes) {
            return Err(GatewayError::MalformedBody);
        }
        Ok(GatewayRequest {
            call: EncodedCall {
                rpc: self.method.rpc.clone(),
                encoding: Encoding::ProtoJson,
                body: bytes,
            },
            metadata,
        })
    }
}

fn body_mapping(
    schema: &Schema,
    method: &Method,
    verb: HttpMethod,
    fields: &[GatewayField],
    body: Option<&str>,
) -> Result<Option<String>> {
    let Some(path) = body else {
        return Ok(None);
    };
    if matches!(verb, HttpMethod::Get | HttpMethod::Delete) {
        return Err(GatewayError::InvalidBodyMapping);
    }
    if path == "*" {
        return Ok(Some(String::from("*")));
    }
    let Some(input) = schema.message(&method.input) else {
        return Err(GatewayError::UnknownMethod);
    };
    let Some(field) = input.named(path.as_bytes()) else {
        return Err(GatewayError::InvalidBodyMapping);
    };
    if field.repeated || has_variable(fields, &field.name) {
        return Err(GatewayError::InvalidBodyMapping);
    }
    Ok(Some(field.json_name.clone()))
}

fn has_variable(fields: &[GatewayField], name: &String) -> bool {
    for field in fields {
        if field.name == *name {
            return true;
        }
    }
    false
}

/// Every variable is a distinct field path in the spelling of the protobuf
/// file and ends at one primitive value. `**` closes the path wherever it
/// stands.
fn validate_fields(schema: &Schema, method: &Method, fields: &[GatewayField]) -> Result<()> {
    let mut seen = Vec::new();
    let mut i = 0;
    while i < fields.len() {
        let field = &fields[i];
        if i + 1 < fields.len() && captures_rest(&field.path) {
            return Err(GatewayError::InvalidTemplate);
        }
        if !field.name.is_empty() {
            let path = resolve_path(schema, method, &field.name)?;
            let Some(leaf) = last(&path) else {
                return Err(GatewayError::InvalidTemplate);
            };
            if leaf.repeated
                || is_message(leaf)
                || !is_declared(&path, &field.name)
                || seen.contains(&field.name)
            {
                return Err(GatewayError::InvalidTemplate);
            }
            seen.push(field.name.clone());
        }
        i += 1;
    }
    Ok(())
}

fn is_message(field: &Column) -> bool {
    matches!(field.kind, 10 | 11)
}

/// Whether the spelling uses the declared field names, not their JSON names.
fn is_declared(path: &[Column], spelling: &str) -> bool {
    let segments = split_segments(spelling);
    let mut i = 0;
    while i < path.len() && i < segments.len() {
        if path[i].name != segments[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn captures_rest(path: &[GatewaySegment]) -> bool {
    !path.is_empty() && matches!(path[path.len() - 1], GatewaySegment::Rest)
}

fn last(path: &[Column]) -> Option<&Column> {
    if path.is_empty() {
        None
    } else {
        Some(&path[path.len() - 1])
    }
}

fn resolve_path(schema: &Schema, method: &Method, spelling: &str) -> Result<Vec<Column>> {
    if !dotted_path(spelling.as_bytes()) {
        return Err(GatewayError::UnknownField);
    }
    let segments = split_segments(spelling);
    if segments.len() > json::max_depth() {
        return Err(GatewayError::TooLarge);
    }
    let mut message = method.input.clone();
    let mut path = Vec::new();
    for name in segments.iter() {
        let Some(input) = schema.message(&message) else {
            return Err(GatewayError::UnknownField);
        };
        let Ok(index) = super::json::resolve_column(&input.fields, name) else {
            return Err(GatewayError::UnknownField);
        };
        let field = &input.fields[index];
        if path.len() + 1 < segments.len() {
            if !is_message(field) || field.repeated {
                return Err(GatewayError::UnknownField);
            }
            let Some(child) = &field.type_name else {
                return Err(GatewayError::UnknownField);
            };
            message = child.clone();
        }
        path.push(field.clone());
    }
    Ok(path)
}

fn parse_body(mapping: &Option<String>, body: &[u8]) -> Result<Document> {
    if body.is_empty() {
        let mut nodes = Vec::new();
        nodes.push(Value::Object(Vec::new()));
        return Ok(Document { nodes, root: 0 });
    }
    let Some(field) = mapping else {
        return Err(GatewayError::InvalidBodyMapping);
    };
    let Ok(mut doc) = json::parse(body, false) else {
        return Err(GatewayError::MalformedBody);
    };
    if matches!(field.as_str(), "*") {
        if !matches!(doc.nodes[doc.root], Value::Object(_)) {
            return Err(GatewayError::MalformedBody);
        }
    } else {
        let mut fields = Vec::new();
        fields.push((field.clone(), doc.root));
        doc.root = doc.nodes.len();
        doc.nodes.push(Value::Object(fields));
    }
    Ok(doc)
}

fn find_member(doc: &Document, parent: usize, field: &Column) -> Result<Option<usize>> {
    let Value::Object(fields) = &doc.nodes[parent] else {
        return Err(GatewayError::ConflictingField);
    };
    lookup_field(fields, field)
}

fn lookup_field(fields: &[(String, usize)], field: &Column) -> Result<Option<usize>> {
    let mut result = None;
    for pair in fields {
        if pair.0 == field.name || pair.0 == field.json_name {
            if result.is_some() {
                return Err(GatewayError::ConflictingField);
            }
            result = Some(pair.1);
        }
    }
    Ok(result)
}

fn insert_member(doc: &mut Document, parent: usize, field: &Column, value: Value) -> Result<usize> {
    let index = doc.nodes.len();
    let Value::Object(fields) = &mut doc.nodes[parent] else {
        return Err(GatewayError::ConflictingField);
    };
    fields.push((field.json_name.clone(), index));
    doc.nodes.push(value);
    Ok(index)
}

fn parent_object(doc: &mut Document, path: &[Column]) -> Result<usize> {
    let mut parent = doc.root;
    let mut i = 0;
    while i + 1 < path.len() {
        parent = match find_member(doc, parent, &path[i])? {
            Some(id) => id,
            None => insert_member(doc, parent, &path[i], Value::Object(Vec::new()))?,
        };
        i += 1;
    }
    Ok(parent)
}

fn is_bool(field: &Column) -> bool {
    if let Some(name) = &field.type_name {
        return matches!(name.as_str(), "google.protobuf.BoolValue");
    }
    field.kind == 8
}

fn scalar(field: &Column, text: &String) -> Result<Value> {
    if is_bool(field) {
        return match text.as_str() {
            "true" => Ok(Value::Bool(true)),
            "false" => Ok(Value::Bool(false)),
            _ => Err(GatewayError::InvalidQuery),
        };
    }
    if !matches!(field.kind, 9 | 11 | 12) {
        if let Ok(end) = json::scan_number(text.as_bytes(), 0)
            && end == text.len()
        {
            return Ok(Value::Number(text.as_bytes().to_vec()));
        }
    }
    Ok(Value::String(text.clone()))
}

fn agrees(value: &Value, text: &String) -> bool {
    match value {
        Value::String(s) => *s == *text,
        Value::Bool(true) => matches!(text.as_str(), "true"),
        Value::Bool(false) => matches!(text.as_str(), "false"),
        Value::Number(bytes) => crate::name::equal(bytes, text.as_bytes()),
        _ => false,
    }
}

fn bind_value(
    doc: &mut Document,
    path: &[Column],
    text: &String,
    seen: &mut Vec<(usize, u32)>,
    query: bool,
) -> Result<()> {
    let parent = parent_object(doc, path)?;
    let Some(field) = last(path) else {
        return Err(GatewayError::UnknownField);
    };
    let existing = find_member(doc, parent, field)?;
    if field.repeated {
        if !query {
            return Err(GatewayError::InvalidTemplate);
        }
        let array = match existing {
            Some(id) => {
                if !seen_member(seen, parent, field.number) {
                    return Err(GatewayError::ConflictingField);
                }
                id
            }
            None => insert_member(doc, parent, field, Value::Array(Vec::new()))?,
        };
        let id = doc.nodes.len();
        doc.nodes.push(scalar(field, text)?);
        let Value::Array(values) = &mut doc.nodes[array] else {
            return Err(GatewayError::ConflictingField);
        };
        values.push(id);
    } else {
        if seen_member(seen, parent, field.number) {
            return Err(GatewayError::InvalidQuery);
        }
        if let Some(id) = existing {
            if !agrees(&doc.nodes[id], text) {
                return Err(GatewayError::ConflictingField);
            }
        } else {
            insert_member(doc, parent, field, scalar(field, text)?)?;
        }
    }
    seen.push((parent, field.number));
    Ok(())
}

fn seen_member(seen: &[(usize, u32)], parent: usize, number: u32) -> bool {
    for pair in seen {
        if pair.0 == parent && pair.1 == number {
            return true;
        }
    }
    false
}

/// A field the body carries is not also a query parameter, and `*` leaves
/// none (google/api/http.proto). A repeated message has no such spelling.
fn check_parameter(body: &Option<String>, path: &[Column]) -> Result<()> {
    if path.is_empty() {
        return Err(GatewayError::UnknownField);
    }
    if let Some(field) = body {
        if matches!(field.as_str(), "*") || *field == path[0].json_name {
            return Err(GatewayError::ConflictingField);
        }
    }
    let leaf = &path[path.len() - 1];
    if leaf.repeated && is_message(leaf) {
        return Err(GatewayError::UnknownField);
    }
    Ok(())
}

/// Bind path captures, or query parameters beside the mapped body.
fn merge(
    schema: &Schema,
    method: &Method,
    doc: &mut Document,
    pairs: &[(String, String)],
    query: Option<&Option<String>>,
) -> Result<()> {
    let mut seen = Vec::new();
    for (name, text) in pairs {
        let path = resolve_path(schema, method, name)?;
        if let Some(body) = query {
            check_parameter(body, &path)?;
        }
        bind_value(doc, &path, text, &mut seen, query.is_some())?;
    }
    Ok(())
}

/// Open a container once and resume it after each child. The flat document
/// is a tree: parsing creates fresh children and merging only adds new nodes.
/// A complete traversal visits one node plus one return per edge.
fn render(doc: &Document) -> Result<Vec<u8>> {
    let mut stack = Vec::new();
    stack.push((doc.root, 0usize));
    let mut out = Vec::new();
    let mut steps = 0;
    while steps < doc.nodes.len() * 2 {
        if out.len() > json::max_bytes() {
            return Err(GatewayError::TooLarge);
        }
        let Some((id, i)) = stack.pop() else {
            return Ok(out);
        };
        render_node(&doc.nodes[id], id, i, &mut out, &mut stack);
        steps += 1;
    }
    Err(GatewayError::MalformedBody)
}

fn render_node(
    node: &Value,
    id: usize,
    i: usize,
    out: &mut Vec<u8>,
    stack: &mut Vec<(usize, usize)>,
) {
    match node {
        Value::Null => out.extend_from_slice(b"null"),
        Value::Bool(true) => out.extend_from_slice(b"true"),
        Value::Bool(false) => out.extend_from_slice(b"false"),
        Value::Number(bytes) => out.extend_from_slice(bytes),
        Value::String(s) => push_json_string(out, s.as_bytes()),
        Value::Array(items) => {
            if i == 0 {
                out.push(b'[');
            }
            if i == items.len() {
                out.push(b']');
            } else {
                if i > 0 {
                    out.push(b',');
                }
                stack.push((id, i + 1));
                stack.push((items[i], 0));
            }
        }
        Value::Object(fields) => {
            if i == 0 {
                out.push(b'{');
            }
            if i == fields.len() {
                out.push(b'}');
            } else {
                if i > 0 {
                    out.push(b',');
                }
                push_json_string(out, fields[i].0.as_bytes());
                out.push(b':');
                stack.push((id, i + 1));
                stack.push((fields[i].1, 0));
            }
        }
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

fn parse_query_pair(raw: &[u8], start: usize, end: usize, out: &mut Vec<(String, String)>) -> bool {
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
    let Ok(key_text) = String::from_utf8(key) else {
        return false;
    };
    let Ok(value_text) = String::from_utf8(value) else {
        return false;
    };
    out.push((key_text, value_text));
    true
}

fn query_pairs(raw: &[u8]) -> Option<Vec<(String, String)>> {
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

fn lower_header_key(key: &[u8]) -> Option<String> {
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

fn has_header_name(out: &[(String, String)], name: &String) -> bool {
    let mut k = 0;
    while k < out.len() {
        if out[k].0 == *name {
            return true;
        }
        k += 1;
    }
    false
}

fn normalize_headers(headers: &[(String, String)]) -> Option<Vec<(String, String)>> {
    let mut out: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    while i < headers.len() {
        let key = headers[i].0.as_bytes();
        if !valid_header_key(key) {
            return None;
        }
        let Some(name) = lower_header_key(key) else {
            return None;
        };
        if !matches!(name.as_str(), "min_snapshot_token" | "descriptor_etag") {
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
        let Some(name) = parse_text_opt(field_name) else {
            return None;
        };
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
        let Some(segment) = parse_gateway_part(part) else {
            return None;
        };
        let mut path = Vec::new();
        path.push(segment);
        Some(GatewayField {
            name: String::new(),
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

fn template_parts(template: &str) -> Option<(Vec<GatewayField>, Option<String>)> {
    let raw = template.as_bytes();
    if raw.is_empty() || raw[0] != b'/' {
        return None;
    }
    let (_, rest) = raw.split_at(1);
    let colon = find_byte(rest, b':');
    let (stem, suffix) = if colon < rest.len() {
        let (s, tail_with_colon) = rest.split_at(colon);
        let (_, tail) = tail_with_colon.split_at(1);
        if tail.is_empty() || !camel_suffix(tail) {
            return None;
        }
        (s, parse_text_opt(tail))
    } else {
        (rest, None)
    };
    let Some(fields) = parse_gateway_fields(stem) else {
        return None;
    };
    Some((fields, suffix))
}

impl Gateway<'_> {
    fn captures(&self, method: HttpMethod, target: &str) -> Option<Vec<(String, String)>> {
        if self.verb != method {
            return None;
        }
        let raw = target.as_bytes();
        if raw.is_empty() || raw[0] != b'/' || raw.len() > 4_194_304 {
            return None;
        }
        let path_end = find_byte(raw, b'?');
        let (_, after_slash) = raw.split_at(1);
        let (path_only, _) = after_slash.split_at(path_end - 1);
        let path_len = match &self.suffix {
            Some(suffix) => {
                let s = suffix.as_bytes();
                if path_only.len() < s.len() + 1 {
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
        if matches!(part[i], b'{' | b'}' | b'?' | b'#' | b'*') {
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
            if !component(part, true) {
                return false;
            }
            start = i + 1;
        }
        i += 1;
    }
    true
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
    if is_rest_bytes(part) && end != raw.len() {
        return None;
    }
    parse_gateway_part(part)
}

/// `*`, `**` or literal text. A literal is percent-encoded like the target it
/// has to match, so both are decoded before they are compared.
fn parse_gateway_part(part: &[u8]) -> Option<GatewaySegment> {
    if is_rest_bytes(part) {
        return Some(GatewaySegment::Rest);
    }
    if is_single_bytes(part) {
        return Some(GatewaySegment::Single);
    }
    if !literal_part(part) {
        return None;
    }
    let Some(text) = decode_segment(part) else {
        return None;
    };
    Some(GatewaySegment::Literal(text))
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

/// Whether every reader of a path sees one segment here, and the same one.
/// Whether a name may hold it is another question (§3.4): a policy of the
/// service's own can accept a percent sign, and no requirement does.
fn is_one_segment(part: &[u8]) -> bool {
    match part.len() {
        0 => return false,
        1 if part[0] == b'.' => return false,
        2 if part[0] == b'.' && part[1] == b'.' => return false,
        _ => {}
    }
    for &byte in part {
        if matches!(byte, b'/' | b'\\') {
            return false;
        }
    }
    true
}

/// Percent-encoding belongs to the URL, not the name: each raw segment is
/// decoded once (§3.4). A separator or dot segment that was encoded is no
/// segment, and an encoded percent sign is never decoded again.
fn decode_segment(raw: &[u8]) -> Option<String> {
    let Some(part) = percent_decode(raw, false) else {
        return None;
    };
    if !is_one_segment(&part) {
        return None;
    }
    parse_text_opt(&part)
}

fn push_gateway_segment(path: &[u8], start: usize, end: usize, segments: &mut Vec<String>) -> bool {
    let (_, tail) = path.split_at(start);
    let (part, _) = tail.split_at(end - start);
    let Some(text) = decode_segment(part) else {
        return false;
    };
    segments.push(text);
    true
}

fn split_gateway_segments(path: &[u8]) -> Option<Vec<String>> {
    let mut segments: Vec<String> = Vec::new();
    if path.is_empty() {
        return Some(segments);
    }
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

fn append_captured_segment(captured: &mut Vec<u8>, seg: &String) {
    if !captured.is_empty() {
        captured.push(b'/');
    }
    captured.extend_from_slice(seg.as_bytes());
}

fn append_rest_segments(
    segments: &[String],
    start: usize,
    is_capture: bool,
    captured: &mut Vec<u8>,
) {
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
    segments: &[String],
    cursor: &mut usize,
    out: &mut Vec<(String, String)>,
) -> bool {
    let spec = &field.path;
    let is_capture = !field.name.is_empty();
    let mut captured: Vec<u8> = Vec::new();
    let mut si = 0;
    while si < spec.len() {
        if matches!(&spec[si], GatewaySegment::Rest) {
            // `**` matches zero or more segments.
            append_rest_segments(segments, *cursor, is_capture, &mut captured);
            *cursor = segments.len();
            si += 1;
            break;
        }
        if *cursor >= segments.len() {
            return false;
        }
        let segment = &segments[*cursor];
        if let GatewaySegment::Literal(literal) = &spec[si] {
            if *literal != *segment {
                return false;
            }
        }
        if is_capture {
            append_captured_segment(&mut captured, segment);
        }
        *cursor += 1;
        si += 1;
    }
    if si != spec.len() {
        return false;
    }
    if is_capture {
        let Ok(value) = String::from_utf8(captured) else {
            return false;
        };
        out.push((field.name.clone(), value));
    }
    true
}

fn match_gateway_path(fields: &[GatewayField], path: &[u8]) -> Option<Vec<(String, String)>> {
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
