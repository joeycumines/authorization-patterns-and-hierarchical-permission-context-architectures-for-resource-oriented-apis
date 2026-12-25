//! The two wire encodings of the permission-context service (§4.1).
use super::{
    Context, ContextError, Group, KeySet, Kind, Profile, Query, Response, Scope, Stamp,
    utf16_compare,
};
use crate::json::scalar::{parse_integer, parse_timestamp};
use crate::json::{self, push_json_string};
use crate::wire::{self, Field, Value as WValue};
use crate::{Name, freshness::Timestamp};
use alloc::{string::String, vec::Vec};

impl Query {
    /// Encode `QueryPermissionContextsRequest` with its explicit profile.
    pub fn encode_protobuf(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_bytes_field(&mut out, 1, self.service.as_bytes());
        for anchor in self.anchors.iter() {
            let mut encoded = Vec::new();
            encode_anchor(&mut encoded, anchor);
            put_bytes_field_always(&mut out, 2, &encoded);
        }
        put_varint_field(&mut out, 3, profile_number(self.maximum));
        if let Some(floor) = &self.floor {
            put_bytes_field(&mut out, 4, floor.as_bytes());
        }
        out
    }

    /// Decode a binary query. Omitted or zero maximum means Grant-Shaped.
    /// Duplicate anchors are a request error, never silently deduplicated.
    pub fn decode_protobuf(input: &[u8]) -> Result<Self, ContextError> {
        if input.len() > 4_194_304 {
            return Err(ContextError::TooLarge);
        }
        let fields = message_fields(input)?;
        let Some(service) = decode_string(&fields, 1)? else {
            return Err(ContextError::InvalidQuery);
        };
        let raw = decode_bytes(&fields, 2);
        if raw.len() > 1024 {
            return Err(ContextError::InvalidQuery);
        }
        let anchors = match decode_anchors_list(&raw) {
            Ok(anchors) => anchors,
            Err(ContextError::InvalidContext) => return Err(ContextError::InvalidQuery),
            Err(error) => return Err(error),
        };
        let maximum = match decode_varint(&fields, 3) {
            None | Some(0 | 1) => Profile::GrantShaped,
            Some(2) => Profile::ScopedClaims,
            _ => return Err(ContextError::UnknownProfile),
        };
        let floor = decode_string(&fields, 4)?;
        decoded_query(service, anchors, maximum, floor)
    }

    /// Encode canonical ProtoJSON field names and enum spellings.
    pub fn encode_protojson(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"{\"service\":");
        push_json_string(&mut out, self.service.as_bytes());
        out.extend_from_slice(b",\"anchors\":");
        emit_anchor_array(&mut out, &self.anchors);
        out.extend_from_slice(b",\"maxProfile\":");
        out.extend_from_slice(profile_literal(self.maximum));
        if let Some(floor) = &self.floor
            && !floor.is_empty()
        {
            out.extend_from_slice(b",\"minSnapshotToken\":");
            push_json_string(&mut out, floor.as_bytes());
        }
        out.push(b'}');
        out
    }

    /// Decode ProtoJSON. `null` is absence and both field spellings are
    /// accepted, but not twice in the same object.
    pub fn decode_protojson(input: &[u8]) -> Result<Self, ContextError> {
        if input.len() > 4_194_304 {
            return Err(ContextError::TooLarge);
        }
        let Ok(doc) = json::parse(input, true) else {
            return Err(ContextError::MalformedWire);
        };
        let pairs = obj_pairs(&doc.nodes[doc.root])?;
        let service = json_field(&doc, pairs, b"service", b"service")?;
        let raw_anchors = json_field(&doc, pairs, b"anchors", b"anchors")?;
        let maximum = json_field(&doc, pairs, b"maxProfile", b"max_profile")?;
        let floor = json_field(&doc, pairs, b"minSnapshotToken", b"min_snapshot_token")?;
        let service = json_string_field(&doc, service)?;
        let list = json_items(&doc, raw_anchors)?;
        if list.len() > 1024 {
            return Err(ContextError::InvalidQuery);
        }
        let mut anchors = Vec::new();
        match parse_anchors_json(&doc, list, &mut anchors) {
            Ok(()) => {}
            Err(ContextError::InvalidContext) => return Err(ContextError::InvalidQuery),
            Err(error) => return Err(error),
        }
        let maximum = match maximum {
            Some(idx) => request_profile(&doc.nodes[idx])?,
            None => Profile::GrantShaped,
        };
        let floor = Some(json_string_field(&doc, floor)?);
        decoded_query(service, anchors, maximum, floor)
    }
}

fn request_profile(value: &json::Value) -> Result<Profile, ContextError> {
    if let json::Value::String(text) = value
        && matches!(text.as_str(), "PROFILE_UNSPECIFIED")
    {
        return Ok(Profile::GrantShaped);
    }
    if matches!(json_enum_number(value), Some(0)) {
        return Ok(Profile::GrantShaped);
    }
    parse_profile_value(value)
}

fn decoded_query(
    service: String,
    anchors: Vec<Name>,
    maximum: Profile,
    floor: Option<String>,
) -> Result<Query, ContextError> {
    if service.is_empty() || anchors.is_empty() {
        return Err(ContextError::InvalidQuery);
    }
    let mut seen = Vec::new();
    for anchor in anchors.iter() {
        if seen.contains(anchor) {
            return Err(ContextError::InvalidQuery);
        }
        seen.push(anchor.clone());
    }
    let floor = match floor {
        Some(text) if !text.is_empty() => Some(text),
        _ => None,
    };
    Ok(Query {
        service,
        anchors,
        maximum,
        floor,
    })
}

fn profile_number(profile: Profile) -> u64 {
    match profile {
        Profile::GrantShaped => 1,
        Profile::ScopedClaims => 2,
    }
}

fn profile_literal(profile: Profile) -> &'static [u8] {
    match profile {
        Profile::GrantShaped => b"\"PROFILE_GRANT_SHAPED\"",
        Profile::ScopedClaims => b"\"PROFILE_SCOPED_CLAIMS\"",
    }
}

fn put_varint(out: &mut Vec<u8>, mut value: u64) {
    let mut steps = 0usize;
    while value >= 128 && steps < 12 {
        out.push((value % 128) as u8 + 128);
        value /= 128;
        steps += 1;
    }
    out.push(value as u8);
}

fn put_tag(out: &mut Vec<u8>, number: u32, wire_type: u8) {
    put_varint(out, number as u64 * 8 + wire_type as u64);
}

fn put_bytes_field(out: &mut Vec<u8>, number: u32, bytes: &[u8]) {
    if bytes.is_empty() {
        return;
    }
    put_tag(out, number, 2);
    put_varint(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

fn put_bytes_field_always(out: &mut Vec<u8>, number: u32, bytes: &[u8]) {
    put_tag(out, number, 2);
    put_varint(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

fn put_varint_field(out: &mut Vec<u8>, number: u32, value: u64) {
    if value == 0 {
        return;
    }
    put_tag(out, number, 0);
    put_varint(out, value);
}

fn put_varint_field_always(out: &mut Vec<u8>, number: u32, value: u64) {
    put_tag(out, number, 0);
    put_varint(out, value);
}

fn encode_anchor(out: &mut Vec<u8>, anchor: &Name) {
    if anchor.is_root() {
        put_tag(out, 1, 2);
        put_varint(out, 0);
    } else {
        put_bytes_field(out, 2, anchor.as_str().as_bytes());
    }
}

fn encode_scope(out: &mut Vec<u8>, scope: &Scope) {
    match scope {
        Scope::Root => {
            put_tag(out, 1, 2);
            put_varint(out, 0);
        }
        Scope::Resource(name) => put_bytes_field(out, 2, name.as_str().as_bytes()),
        Scope::Collection(name) => put_bytes_field(out, 3, name.as_str().as_bytes()),
    }
}

fn encode_key_set(out: &mut Vec<u8>, set: &KeySet) {
    put_varint_field(out, 1, set.id as u64);
    for key in set.keys.iter() {
        // A repeated field states every element, an empty one too.
        put_bytes_field_always(out, 2, key.as_bytes());
    }
}

fn encode_claim(out: &mut Vec<u8>, group: &Group) {
    let mut scope = Vec::new();
    encode_scope(&mut scope, &group.scope);
    put_bytes_field_always(out, 1, &scope);
    put_varint_field(out, 2, group.key_set as u64);
    let kind = match group.kind {
        Kind::Allow => 1u64,
        Kind::Deny => 2,
        Kind::Conditional => 3,
    };
    put_varint_field(out, 3, kind);
    for hole in group.holes.iter() {
        let mut h = Vec::new();
        encode_scope(&mut h, hole);
        put_bytes_field_always(out, 4, &h);
    }
}

fn encode_context(out: &mut Vec<u8>, context: &Context) {
    let mut anchor = Vec::new();
    encode_anchor(&mut anchor, &context.anchor);
    put_bytes_field_always(out, 1, &anchor);
    for claim in context.claims.iter() {
        let mut c = Vec::new();
        encode_claim(&mut c, claim);
        put_bytes_field_always(out, 2, &c);
    }
    if context.descendants_omitted {
        put_varint_field(out, 3, 1);
    }
    for requested in context.requested_anchors.iter() {
        let mut a = Vec::new();
        encode_anchor(&mut a, requested);
        put_bytes_field_always(out, 4, &a);
    }
}

fn encode_timestamp(out: &mut Vec<u8>, ts: &Timestamp) {
    let mut inner = Vec::new();
    put_varint_field_always(&mut inner, 1, ts.seconds() as u64);
    if ts.nanos() != 0 {
        put_varint_field_always(&mut inner, 2, ts.nanos() as u64);
    }
    put_bytes_field_always(out, 5, &inner);
}

impl Response {
    /// Serialize the wire message. Only server-produced replies carry trusted local provenance.
    pub fn encode_protobuf(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_bytes_field(&mut out, 1, self.stamp.service.as_bytes());
        put_bytes_field(&mut out, 2, self.stamp.descriptor_etag.as_bytes());
        put_bytes_field(&mut out, 3, self.stamp.subject.as_bytes());
        put_bytes_field(&mut out, 4, self.stamp.token.as_bytes());
        encode_timestamp(&mut out, &self.stamp.expires);
        put_varint_field(&mut out, 6, profile_number(self.profile));
        for set in self.key_sets.iter() {
            let mut s = Vec::new();
            encode_key_set(&mut s, set);
            put_bytes_field_always(&mut out, 7, &s);
        }
        for context in self.contexts.iter() {
            let mut c = Vec::new();
            encode_context(&mut c, context);
            put_bytes_field_always(&mut out, 8, &c);
        }
        out
    }
}

/// The fields of one message. No context message declares a group, so a
/// group is an unknown field and nothing inside it belongs to the message.
fn message_fields(input: &[u8]) -> Result<Vec<Field>, ContextError> {
    let Ok(fields) = wire::decode(input, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let mut out = Vec::new();
    let mut depth = 0usize;
    for field in fields.iter() {
        match &field.value {
            WValue::Start => depth += 1,
            WValue::End => {
                if depth > 0 {
                    depth -= 1;
                }
            }
            _ => {
                if depth == 0 {
                    out.push(field.clone());
                }
            }
        }
    }
    Ok(out)
}

/// Every payload of a field, in order. A field number carrying another wire
/// type is an unknown field, as in any protobuf parser.
fn decode_bytes(fields: &[Field], number: u32) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for field in fields.iter() {
        if field.number == number
            && let WValue::Bytes(bytes) = &field.value
        {
            out.push(bytes.clone());
        }
    }
    out
}

/// A singular embedded message. Its occurrences merge, which for these
/// messages is reading their fields one after another.
fn decode_message(fields: &[Field], number: u32) -> Result<Option<Vec<Field>>, ContextError> {
    let raw = decode_bytes(fields, number);
    if raw.is_empty() {
        return Ok(None);
    }
    let mut merged = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        let inner = message_fields(&raw[i])?;
        append_fields(&mut merged, &inner);
        i += 1;
    }
    Ok(Some(merged))
}

fn append_fields(out: &mut Vec<Field>, fields: &[Field]) {
    for field in fields.iter() {
        out.push(field.clone());
    }
}

/// A singular string: the last occurrence, though every one must be UTF-8.
fn decode_string(fields: &[Field], number: u32) -> Result<Option<String>, ContextError> {
    let mut found: Option<String> = None;
    for field in fields.iter() {
        if field.number == number
            && let WValue::Bytes(bytes) = &field.value
        {
            let Ok(text) = String::from_utf8(bytes.to_vec()) else {
                return Err(ContextError::InvalidUtf8);
            };
            found = Some(text);
        }
    }
    Ok(found)
}

/// A singular number: the last occurrence.
fn decode_varint(fields: &[Field], number: u32) -> Option<u64> {
    let mut found: Option<u64> = None;
    for field in fields.iter() {
        if field.number == number
            && let WValue::Varint(value) = field.value
        {
            found = Some(value);
        }
    }
    found
}

fn decode_timestamp_field(fields: &[Field]) -> Result<Timestamp, ContextError> {
    let Some(inner) = decode_message(fields, 5)? else {
        return Err(ContextError::MalformedWire);
    };
    let seconds_raw = match decode_varint(&inner, 1) {
        Some(v) => v,
        None => 0,
    };
    let nanos_raw = match decode_varint(&inner, 2) {
        Some(v) => v,
        None => 0,
    };
    let seconds = seconds_raw as i64;
    if nanos_raw > u32::MAX as u64 {
        return Err(ContextError::MalformedWire);
    }
    match Timestamp::new(seconds, nanos_raw as u32) {
        Some(ts) => Ok(ts),
        None => Err(ContextError::MalformedWire),
    }
}

/// The arm a target ends up with. The last one on the wire wins; only a scope
/// declares the collection arm, so in an anchor it is an unknown field.
fn decode_target(fields: &[Field], collections: bool) -> Result<Scope, ContextError> {
    let mut arm = 0u32;
    let mut text = String::new();
    for field in fields.iter() {
        if let WValue::Bytes(bytes) = &field.value {
            if field.number == 1 {
                message_fields(bytes)?;
                arm = 1;
            } else if field.number == 2 || (field.number == 3 && collections) {
                let Ok(name) = String::from_utf8(bytes.to_vec()) else {
                    return Err(ContextError::InvalidUtf8);
                };
                text = name;
                arm = field.number;
            }
        }
    }
    if arm == 0 {
        return Err(ContextError::InvalidContext);
    }
    if arm == 1 {
        return Ok(Scope::Root);
    }
    let Ok(name) = Name::parse(&text) else {
        return Err(ContextError::InvalidContext);
    };
    Ok(make_scope(arm == 2, name))
}

fn decode_anchor(fields: &[Field]) -> Result<Name, ContextError> {
    match decode_target(fields, false)? {
        Scope::Root => Ok(Name::root()),
        Scope::Resource(name) | Scope::Collection(name) => Ok(name),
    }
}

fn decode_kind(value: u64) -> Result<Kind, ContextError> {
    match value {
        1 => Ok(Kind::Allow),
        2 => Ok(Kind::Deny),
        3 => Ok(Kind::Conditional),
        _ => Err(ContextError::InvalidContext),
    }
}

fn decode_group(bytes: &[u8]) -> Result<Group, ContextError> {
    let fields = message_fields(bytes)?;
    let Some(scope) = decode_message(&fields, 1)? else {
        return Err(ContextError::InvalidContext);
    };
    let scope = decode_target(&scope, true)?;
    let key_set = match decode_varint(&fields, 2) {
        Some(v) => {
            if v == 0 || v > 2_147_483_647u64 {
                return Err(ContextError::InvalidContext);
            }
            v as i32
        }
        None => return Err(ContextError::InvalidContext),
    };
    let kind_raw = match decode_varint(&fields, 3) {
        Some(v) => v,
        None => 0,
    };
    let kind = decode_kind(kind_raw)?;
    let raw_holes = decode_bytes(&fields, 4);
    let mut holes = Vec::new();
    let mut i = 0;
    while i < raw_holes.len() {
        let hole = message_fields(&raw_holes[i])?;
        holes.push(decode_target(&hole, true)?);
        i += 1;
    }
    Ok(Group {
        scope,
        key_set,
        kind,
        holes,
    })
}

fn decode_groups_list(raw: &[Vec<u8>]) -> Result<Vec<Group>, ContextError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        out.push(decode_group(&raw[i])?);
        i += 1;
    }
    Ok(out)
}

fn decode_anchors_list(raw: &[Vec<u8>]) -> Result<Vec<Name>, ContextError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        let anchor = message_fields(&raw[i])?;
        out.push(decode_anchor(&anchor)?);
        i += 1;
    }
    Ok(out)
}

/// Anchors must be distinct across a response even when another error drops
/// one of their contexts, so each is recorded before its claims are read
/// (§4.4).
fn decode_context(
    bytes: &[u8],
    anchors: &mut Vec<Name>,
    requested_anchors: &mut Vec<Name>,
) -> Result<Context, ContextError> {
    let fields = message_fields(bytes)?;
    let Some(anchor) = decode_message(&fields, 1)? else {
        return Err(ContextError::InvalidContext);
    };
    let anchor = decode_anchor(&anchor)?;
    record_anchor(&anchor, anchors)?;
    let req_bytes = decode_bytes(&fields, 4);
    let requested = decode_anchors_list(&req_bytes)?;
    record_requested_anchors(&requested, requested_anchors)?;
    let claim_bytes = decode_bytes(&fields, 2);
    let claims = decode_groups_list(&claim_bytes)?;
    let omitted = match decode_varint(&fields, 3) {
        Some(v) => v != 0,
        None => false,
    };
    Ok(Context {
        anchor,
        requested_anchors: requested,
        claims,
        descendants_omitted: omitted,
    })
}

fn decode_key_set(bytes: &[u8]) -> Result<KeySet, ContextError> {
    let fields = message_fields(bytes)?;
    let id = match decode_varint(&fields, 1) {
        Some(v) => {
            if v == 0 || v > 2_147_483_647u64 {
                return Err(ContextError::MalformedWire);
            }
            v as i32
        }
        None => return Err(ContextError::MalformedWire),
    };
    let raw_keys = decode_bytes(&fields, 2);
    let mut keys = Vec::new();
    let mut i = 0;
    while i < raw_keys.len() {
        let Ok(t) = String::from_utf8(raw_keys[i].to_vec()) else {
            return Err(ContextError::InvalidUtf8);
        };
        keys.push(t);
        i += 1;
    }
    Ok(KeySet { id, keys })
}

fn decode_key_sets_list(raw: &[Vec<u8>]) -> Result<Vec<KeySet>, ContextError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        out.push(decode_key_set(&raw[i])?);
        i += 1;
    }
    Ok(out)
}

/// The well-formed contexts, and how many were dropped.
fn decode_contexts_list(raw: &[Vec<u8>]) -> Result<(Vec<Context>, usize), ContextError> {
    let mut out = Vec::new();
    let mut discarded = 0;
    let mut anchors = Vec::new();
    let mut requested = Vec::new();
    let mut i = 0;
    while i < raw.len() {
        match decode_context(&raw[i], &mut anchors, &mut requested) {
            Ok(context) => out.push(context),
            Err(ContextError::InvalidContext) => discarded += 1,
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok((out, discarded))
}

fn response_key_set_sorted(keys: &[String]) -> bool {
    let mut i = 1;
    while i < keys.len() {
        if !matches!(
            utf16_compare(&keys[i - 1], &keys[i]),
            core::cmp::Ordering::Less
        ) {
            return false;
        }
        i += 1;
    }
    true
}

fn key_set_id_unused(sets: &[KeySet], index: usize) -> bool {
    let mut j = 0;
    while j < index {
        if sets[j].id == sets[index].id {
            return false;
        }
        j += 1;
    }
    true
}

pub(crate) fn validate_response_key_sets(sets: &[KeySet]) -> Result<(), ContextError> {
    let mut i = 0;
    while i < sets.len() {
        if sets[i].id <= 0 || !response_key_set_sorted(&sets[i].keys) || !key_set_id_unused(sets, i)
        {
            return Err(ContextError::MalformedWire);
        }
        i += 1;
    }
    Ok(())
}

fn record_anchor(anchor: &Name, seen: &mut Vec<Name>) -> Result<(), ContextError> {
    if seen.contains(anchor) {
        return Err(ContextError::MalformedWire);
    }
    seen.push(anchor.clone());
    Ok(())
}

/// One context may repeat a requested anchor; two contexts may not share one.
fn record_requested_anchors(
    anchors: &[Name],
    seen_requested: &mut Vec<Name>,
) -> Result<(), ContextError> {
    let mut local: Vec<Name> = Vec::new();
    let mut r = 0;
    while r < anchors.len() {
        let requested = anchors[r].clone();
        if !local.contains(&requested) {
            if seen_requested.contains(&requested) {
                return Err(ContextError::MalformedWire);
            }
            local.push(requested.clone());
            seen_requested.push(requested);
        }
        r += 1;
    }
    Ok(())
}

impl Response {
    /// Reject a bad envelope. Count local context errors without discarding good siblings.
    pub fn decode_protobuf(input: &[u8]) -> Result<Response, ContextError> {
        if input.len() > 4_194_304 {
            return Err(ContextError::TooLarge);
        }
        let fields = message_fields(input)?;
        let service = match decode_string(&fields, 1)? {
            Some(s) => s,
            None => String::new(),
        };
        let etag = match decode_string(&fields, 2)? {
            Some(s) => s,
            None => String::new(),
        };
        let subject = match decode_string(&fields, 3)? {
            Some(s) => s,
            None => String::new(),
        };
        let token = match decode_string(&fields, 4)? {
            Some(s) => s,
            None => String::new(),
        };
        let expires = decode_timestamp_field(&fields)?;
        let profile_raw = match decode_varint(&fields, 6) {
            Some(v) => v,
            None => 0,
        };
        let profile = match profile_raw {
            1 => Profile::GrantShaped,
            2 => Profile::ScopedClaims,
            _ => return Err(ContextError::UnknownProfile),
        };
        let ks_bytes = decode_bytes(&fields, 7);
        let key_sets = decode_key_sets_list(&ks_bytes)?;
        validate_response_key_sets(&key_sets)?;
        let ctx_bytes = decode_bytes(&fields, 8);
        let (contexts, discarded) = decode_contexts_list(&ctx_bytes)?;
        Ok(Response {
            stamp: Stamp {
                service,
                descriptor_etag: etag,
                subject,
                token,
                expires,
            },
            profile,
            key_sets,
            contexts,
            discarded,
        })
    }
}

// ---------------------------------------------------------------- ProtoJSON

fn json_text<'a>(value: &'a json::Value) -> Result<&'a String, ContextError> {
    match value {
        json::Value::String(text) => Ok(text),
        _ => Err(ContextError::MalformedWire),
    }
}

fn json_enum_number(value: &json::Value) -> Option<u64> {
    let json::Value::Number(raw) = value else {
        return None;
    };
    match parse_integer(raw, 32, false) {
        Ok(number) => Some(number),
        Err(_) => None,
    }
}

fn json_kind(value: &json::Value) -> Result<Kind, ContextError> {
    match value {
        json::Value::String(text) => match text.as_str() {
            "ALLOW" | "CLAIM_KIND_ALLOW" => Ok(Kind::Allow),
            "DENY" | "CLAIM_KIND_DENY" => Ok(Kind::Deny),
            "CONDITIONAL" | "CLAIM_KIND_CONDITIONAL" => Ok(Kind::Conditional),
            _ => Err(ContextError::InvalidContext),
        },
        _ => match json_enum_number(value) {
            Some(1) => Ok(Kind::Allow),
            Some(2) => Ok(Kind::Deny),
            Some(3) => Ok(Kind::Conditional),
            _ => Err(ContextError::InvalidContext),
        },
    }
}

/// Quoted and unquoted integers share the request decoder's grammar (§4.1).
fn json_i32(value: &json::Value) -> Result<i32, ContextError> {
    let raw = match value {
        json::Value::String(text) => text.as_bytes(),
        json::Value::Number(raw) => raw,
        _ => return Err(ContextError::MalformedWire),
    };
    match parse_integer(raw, 32, false) {
        Ok(word) => Ok(word as u32 as i32),
        Err(_) => Err(ContextError::MalformedWire),
    }
}

fn parse_ts_text(text: &String) -> Result<Timestamp, ContextError> {
    let Ok((seconds, nanos)) = parse_timestamp(text.as_bytes()) else {
        return Err(ContextError::MalformedWire);
    };
    match Timestamp::new(seconds, nanos as u32) {
        Some(ts) => Ok(ts),
        None => Err(ContextError::MalformedWire),
    }
}

pub(super) fn format_ts(ts: Timestamp) -> Vec<u8> {
    let total = ts.seconds();
    let days = if total >= 0 {
        total / 86_400
    } else {
        (total - 86_399) / 86_400
    };
    let rem = total - days * 86_400;
    let hour = rem / 3600;
    let minute = (rem / 60) % 60;
    let second = rem % 60;
    let z = days + 719_468;
    let era = if z >= 0 {
        z / 146_097
    } else {
        (z - 146_096) / 146_097
    };
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let month = mp + if mp < 10 { 3 } else { -9 };
    let day = doy - (153 * mp + 2) / 5 + 1;
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    let mut out = Vec::new();
    push_four_digits(&mut out, year);
    out.push(b'-');
    push_two_digits(&mut out, month);
    out.push(b'-');
    push_two_digits(&mut out, day);
    out.push(b'T');
    push_two_digits(&mut out, hour);
    out.push(b':');
    push_two_digits(&mut out, minute);
    out.push(b':');
    push_two_digits(&mut out, second);
    // ProtoJSON uses 0, 3, 6 or 9 fractional digits. A shortened expiry
    // changes which snapshots are live, including just before the epoch.
    let nanos = ts.nanos();
    if nanos != 0 {
        out.push(b'.');
        push_three_digits(&mut out, nanos / 1_000_000);
        if nanos % 1_000_000 != 0 {
            push_three_digits(&mut out, (nanos / 1000) % 1000);
            if nanos % 1000 != 0 {
                push_three_digits(&mut out, nanos % 1000);
            }
        }
    }
    out.push(b'Z');
    out
}

fn push_three_digits(out: &mut Vec<u8>, value: u32) {
    out.push(b'0' + (value / 100) as u8);
    out.push(b'0' + ((value / 10) % 10) as u8);
    out.push(b'0' + (value % 10) as u8);
}

fn push_digit(out: &mut Vec<u8>, value: i64) {
    out.push(b'0' + (value % 10) as u8);
}

fn push_two_digits(out: &mut Vec<u8>, value: i64) {
    push_digit(out, value / 10);
    push_digit(out, value % 10);
}

fn push_four_digits(out: &mut Vec<u8>, value: i64) {
    push_digit(out, value / 1000);
    push_digit(out, (value / 100) % 10);
    push_digit(out, (value / 10) % 10);
    push_digit(out, value % 10);
}

fn push_i32_decimal(out: &mut Vec<u8>, value: i32) {
    let mut mag: u64 = if value < 0 {
        out.push(b'-');
        (0i64 - value as i64) as u64
    } else {
        value as u64
    };
    if mag == 0 {
        out.push(b'0');
        return;
    }
    let mut digits = Vec::new();
    let mut steps = 0usize;
    while mag > 0 && steps < 12 {
        digits.push(b'0' + (mag % 10) as u8);
        mag /= 10;
        steps += 1;
    }
    let mut i = digits.len();
    while i > 0 {
        i -= 1;
        out.push(digits[i]);
    }
}

fn emit_anchor(out: &mut Vec<u8>, anchor: &Name) {
    out.push(b'{');
    if anchor.is_root() {
        out.extend_from_slice(b"\"serviceRoot\":{}}");
    } else {
        out.extend_from_slice(b"\"resource\":");
        push_json_string(out, anchor.as_str().as_bytes());
        out.push(b'}');
    }
}

fn emit_scope(out: &mut Vec<u8>, scope: &Scope) {
    out.push(b'{');
    match scope {
        Scope::Root => out.extend_from_slice(b"\"serviceRoot\":{}"),
        Scope::Resource(name) => {
            out.extend_from_slice(b"\"resource\":");
            push_json_string(out, name.as_str().as_bytes());
        }
        Scope::Collection(name) => {
            out.extend_from_slice(b"\"collection\":");
            push_json_string(out, name.as_str().as_bytes());
        }
    }
    out.push(b'}');
}

fn emit_kind(kind: Kind) -> &'static [u8] {
    match kind {
        Kind::Allow => b"\"ALLOW\"",
        Kind::Deny => b"\"DENY\"",
        Kind::Conditional => b"\"CONDITIONAL\"",
    }
}

fn emit_anchor_array(out: &mut Vec<u8>, anchors: &[Name]) {
    out.push(b'[');
    let mut i = 0;
    while i < anchors.len() {
        if i != 0 {
            out.push(b',');
        }
        emit_anchor(out, &anchors[i]);
        i += 1;
    }
    out.push(b']');
}

fn emit_scope_array(out: &mut Vec<u8>, scopes: &[Scope]) {
    out.push(b'[');
    let mut i = 0;
    while i < scopes.len() {
        if i != 0 {
            out.push(b',');
        }
        emit_scope(out, &scopes[i]);
        i += 1;
    }
    out.push(b']');
}

fn emit_claim(out: &mut Vec<u8>, group: &Group) {
    out.extend_from_slice(b"{\"keySet\":");
    push_i32_decimal(out, group.key_set);
    out.extend_from_slice(b",\"kind\":");
    out.extend_from_slice(emit_kind(group.kind));
    out.extend_from_slice(b",\"scope\":");
    emit_scope(out, &group.scope);
    out.extend_from_slice(b",\"holes\":");
    emit_scope_array(out, &group.holes);
    out.push(b'}');
}

fn emit_context(out: &mut Vec<u8>, context: &Context) {
    out.extend_from_slice(b"{\"anchor\":");
    emit_anchor(out, &context.anchor);
    out.extend_from_slice(b",\"claims\":[");
    let mut i = 0;
    while i < context.claims.len() {
        if i != 0 {
            out.push(b',');
        }
        emit_claim(out, &context.claims[i]);
        i += 1;
    }
    out.extend_from_slice(b"],\"descendantsOmitted\":");
    out.extend_from_slice(if context.descendants_omitted {
        b"true"
    } else {
        b"false"
    });
    out.extend_from_slice(b",\"requestedAnchors\":");
    emit_anchor_array(out, &context.requested_anchors);
    out.push(b'}');
}

fn emit_key_set(out: &mut Vec<u8>, set: &KeySet) {
    out.extend_from_slice(b"{\"id\":");
    push_i32_decimal(out, set.id);
    out.extend_from_slice(b",\"keys\":[");
    let mut k = 0;
    while k < set.keys.len() {
        if k != 0 {
            out.push(b',');
        }
        push_json_string(out, set.keys[k].as_bytes());
        k += 1;
    }
    out.extend_from_slice(b"]}");
}

fn emit_key_sets(out: &mut Vec<u8>, key_sets: &[KeySet]) {
    out.extend_from_slice(b",\"keySets\":[");
    let mut s = 0;
    while s < key_sets.len() {
        if s != 0 {
            out.push(b',');
        }
        emit_key_set(out, &key_sets[s]);
        s += 1;
    }
}

fn emit_contexts(out: &mut Vec<u8>, contexts: &[Context]) {
    out.extend_from_slice(b"],\"contexts\":[");
    let mut c = 0;
    while c < contexts.len() {
        if c != 0 {
            out.push(b',');
        }
        emit_context(out, &contexts[c]);
        c += 1;
    }
    out.extend_from_slice(b"]}");
}

impl Response {
    /// Serialize the wire message. Only server-produced replies carry trusted local provenance.
    pub fn encode_protojson(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(b'{');
        out.extend_from_slice(b"\"service\":");
        push_json_string(&mut out, self.stamp.service.as_bytes());
        out.extend_from_slice(b",\"descriptorEtag\":");
        push_json_string(&mut out, self.stamp.descriptor_etag.as_bytes());
        out.extend_from_slice(b",\"subjectContextId\":");
        push_json_string(&mut out, self.stamp.subject.as_bytes());
        out.extend_from_slice(b",\"snapshotToken\":");
        push_json_string(&mut out, self.stamp.token.as_bytes());
        out.extend_from_slice(b",\"expireTime\":");
        push_json_string(&mut out, &format_ts(self.stamp.expires));
        out.extend_from_slice(b",\"profile\":");
        out.extend_from_slice(profile_literal(self.profile));
        emit_key_sets(&mut out, &self.key_sets);
        emit_contexts(&mut out, &self.contexts);
        out
    }
}

fn json_array(value: &json::Value) -> Result<&[usize], ContextError> {
    match value {
        json::Value::Array(items) => Ok(items),
        _ => Err(ContextError::MalformedWire),
    }
}

/// The value of a field, or `None` when it is absent or `null`. Either
/// spelling is accepted, but not twice in one object (§4.1). Names no field
/// has are ignored.
fn json_field(
    doc: &json::Document,
    pairs: &[(String, usize)],
    camel: &[u8],
    snake: &[u8],
) -> Result<Option<usize>, ContextError> {
    let mut found = None;
    let mut seen = false;
    for pair in pairs.iter() {
        if crate::name::equal(pair.0.as_bytes(), camel)
            || crate::name::equal(pair.0.as_bytes(), snake)
        {
            if seen {
                return Err(ContextError::MalformedWire);
            }
            seen = true;
            if !is_json_null(doc, pair.1) {
                found = Some(pair.1);
            }
        }
    }
    Ok(found)
}

fn json_string_field(doc: &json::Document, idx: Option<usize>) -> Result<String, ContextError> {
    match idx {
        Some(idx) => Ok(json_text(&doc.nodes[idx])?.clone()),
        None => Ok(String::new()),
    }
}

/// The items of a repeated field that may be absent.
fn json_items(doc: &json::Document, idx: Option<usize>) -> Result<&[usize], ContextError> {
    match idx {
        Some(idx) => json_array(&doc.nodes[idx]),
        None => Ok(&[]),
    }
}

fn is_json_null(doc: &json::Document, idx: usize) -> bool {
    matches!(&doc.nodes[idx], json::Value::Null)
}

/// An anchor is a scope without the collection arm.
fn parse_anchor_json(doc: &json::Document, node_idx: usize) -> Result<Name, ContextError> {
    match parse_scope_json(doc, node_idx)? {
        Scope::Root => Ok(Name::root()),
        Scope::Resource(name) => Ok(name),
        Scope::Collection(_) => Err(ContextError::InvalidContext),
    }
}

fn obj_pairs<'a>(value: &'a json::Value) -> Result<&'a [(String, usize)], ContextError> {
    match value {
        json::Value::Object(pairs) => Ok(pairs),
        _ => Err(ContextError::MalformedWire),
    }
}

fn make_scope(is_resource: bool, name: Name) -> Scope {
    if is_resource {
        Scope::Resource(name)
    } else {
        Scope::Collection(name)
    }
}

fn parse_scope_json(doc: &json::Document, node_idx: usize) -> Result<Scope, ContextError> {
    let pairs = obj_pairs(&doc.nodes[node_idx])?;
    let root = json_field(doc, pairs, b"serviceRoot", b"service_root")?;
    let resource = json_field(doc, pairs, b"resource", b"resource")?;
    let collection = json_field(doc, pairs, b"collection", b"collection")?;
    let (is_resource, idx) = match (root, resource, collection) {
        (None, None, None) => return Err(ContextError::InvalidContext),
        (Some(idx), None, None) => {
            return if obj_pairs(&doc.nodes[idx])?.is_empty() {
                Ok(Scope::Root)
            } else {
                Err(ContextError::MalformedWire)
            };
        }
        (None, Some(idx), None) => (true, idx),
        (None, None, Some(idx)) => (false, idx),
        _ => return Err(ContextError::MalformedWire),
    };
    let Ok(name) = Name::parse(json_text(&doc.nodes[idx])?) else {
        return Err(ContextError::InvalidContext);
    };
    Ok(make_scope(is_resource, name))
}

fn parse_holes_json(
    doc: &json::Document,
    list: &[usize],
    holes: &mut Vec<Scope>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        holes.push(parse_scope_json(doc, *item)?);
    }
    Ok(())
}

/// Reads fields in the same order as `decode_group`, whatever order the
/// document gives them.
fn parse_group_json(doc: &json::Document, node_idx: usize) -> Result<Group, ContextError> {
    let pairs = obj_pairs(&doc.nodes[node_idx])?;
    let scope = json_field(doc, pairs, b"scope", b"scope")?;
    let key_set = json_field(doc, pairs, b"keySet", b"key_set")?;
    let kind = json_field(doc, pairs, b"kind", b"kind")?;
    let raw_holes = json_field(doc, pairs, b"holes", b"holes")?;
    let Some(scope) = scope else {
        return Err(ContextError::InvalidContext);
    };
    let scope = parse_scope_json(doc, scope)?;
    let Some(key_set) = key_set else {
        return Err(ContextError::InvalidContext);
    };
    let key_set = json_i32(&doc.nodes[key_set])?;
    if key_set <= 0 {
        return Err(ContextError::InvalidContext);
    }
    let Some(kind) = kind else {
        return Err(ContextError::InvalidContext);
    };
    let kind = json_kind(&doc.nodes[kind])?;
    let mut holes = Vec::new();
    parse_holes_json(doc, json_items(doc, raw_holes)?, &mut holes)?;
    Ok(Group {
        scope,
        key_set,
        kind,
        holes,
    })
}

fn parse_groups_json(
    doc: &json::Document,
    list: &[usize],
    claims: &mut Vec<Group>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        claims.push(parse_group_json(doc, *item)?);
    }
    Ok(())
}

fn parse_anchors_json(
    doc: &json::Document,
    list: &[usize],
    requested: &mut Vec<Name>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        requested.push(parse_anchor_json(doc, *item)?);
    }
    Ok(())
}

/// Reads fields in the same order as `decode_context`, whatever order the
/// document gives them.
fn parse_context_json(
    doc: &json::Document,
    node_idx: usize,
    anchors: &mut Vec<Name>,
    requested_anchors: &mut Vec<Name>,
) -> Result<Context, ContextError> {
    let pairs = obj_pairs(&doc.nodes[node_idx])?;
    let anchor = json_field(doc, pairs, b"anchor", b"anchor")?;
    let asked = json_field(doc, pairs, b"requestedAnchors", b"requested_anchors")?;
    let groups = json_field(doc, pairs, b"claims", b"claims")?;
    let omitted = json_field(doc, pairs, b"descendantsOmitted", b"descendants_omitted")?;
    let Some(anchor) = anchor else {
        return Err(ContextError::InvalidContext);
    };
    let anchor = parse_anchor_json(doc, anchor)?;
    record_anchor(&anchor, anchors)?;
    let mut requested = Vec::new();
    parse_anchors_json(doc, json_items(doc, asked)?, &mut requested)?;
    record_requested_anchors(&requested, requested_anchors)?;
    let mut claims = Vec::new();
    parse_groups_json(doc, json_items(doc, groups)?, &mut claims)?;
    let omitted = match omitted {
        None => false,
        Some(idx) => match &doc.nodes[idx] {
            json::Value::Bool(value) => *value,
            _ => return Err(ContextError::MalformedWire),
        },
    };
    Ok(Context {
        anchor,
        requested_anchors: requested,
        claims,
        descendants_omitted: omitted,
    })
}

fn parse_profile_value(value: &json::Value) -> Result<Profile, ContextError> {
    match value {
        json::Value::Null => Err(ContextError::UnknownProfile),
        json::Value::String(text) => match text.as_str() {
            "PROFILE_GRANT_SHAPED" | "GRANT_SHAPED" => Ok(Profile::GrantShaped),
            "PROFILE_SCOPED_CLAIMS" | "SCOPED_CLAIMS" => Ok(Profile::ScopedClaims),
            _ => Err(ContextError::UnknownProfile),
        },
        _ => match json_enum_number(value) {
            Some(1) => Ok(Profile::GrantShaped),
            Some(2) => Ok(Profile::ScopedClaims),
            _ => Err(ContextError::UnknownProfile),
        },
    }
}

fn parse_key_set_keys_json(
    doc: &json::Document,
    arr: &[usize],
    keys: &mut Vec<String>,
) -> Result<(), ContextError> {
    for k in arr.iter() {
        keys.push(json_text(&doc.nodes[*k])?.clone());
    }
    Ok(())
}

fn parse_one_key_set_json(doc: &json::Document, node_idx: usize) -> Result<KeySet, ContextError> {
    let pairs = obj_pairs(&doc.nodes[node_idx])?;
    let id = json_field(doc, pairs, b"id", b"id")?;
    let raw_keys = json_field(doc, pairs, b"keys", b"keys")?;
    let Some(id) = id else {
        return Err(ContextError::MalformedWire);
    };
    let id = json_i32(&doc.nodes[id])?;
    if id <= 0 {
        return Err(ContextError::MalformedWire);
    }
    let mut keys = Vec::new();
    parse_key_set_keys_json(doc, json_items(doc, raw_keys)?, &mut keys)?;
    Ok(KeySet { id, keys })
}

fn parse_key_sets_json(
    doc: &json::Document,
    list: &[usize],
    key_sets: &mut Vec<KeySet>,
) -> Result<(), ContextError> {
    for item in list.iter() {
        key_sets.push(parse_one_key_set_json(doc, *item)?);
    }
    Ok(())
}

fn parse_contexts_json(
    doc: &json::Document,
    list: &[usize],
    contexts: &mut Vec<Context>,
    discarded: &mut usize,
) -> Result<(), ContextError> {
    let mut anchors = Vec::new();
    let mut requested = Vec::new();
    for item in list.iter() {
        match parse_context_json(doc, *item, &mut anchors, &mut requested) {
            Ok(context) => contexts.push(context),
            Err(ContextError::InvalidContext) => *discarded += 1,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

impl Response {
    /// Reject a bad envelope. Count local context errors without discarding good siblings.
    pub fn decode_protojson(input: &[u8]) -> Result<Response, ContextError> {
        if input.len() > 4_194_304 {
            return Err(ContextError::TooLarge);
        }
        let Ok(doc) = json::parse(input, true) else {
            return Err(ContextError::MalformedWire);
        };
        let pairs = obj_pairs(&doc.nodes[doc.root])?;
        let service = json_field(&doc, pairs, b"service", b"service")?;
        let etag = json_field(&doc, pairs, b"descriptorEtag", b"descriptor_etag")?;
        let subject = json_field(&doc, pairs, b"subjectContextId", b"subject_context_id")?;
        let token = json_field(&doc, pairs, b"snapshotToken", b"snapshot_token")?;
        let expires = json_field(&doc, pairs, b"expireTime", b"expire_time")?;
        let profile = json_field(&doc, pairs, b"profile", b"profile")?;
        let raw_sets = json_field(&doc, pairs, b"keySets", b"key_sets")?;
        let raw_contexts = json_field(&doc, pairs, b"contexts", b"contexts")?;
        let service = json_string_field(&doc, service)?;
        let etag = json_string_field(&doc, etag)?;
        let subject = json_string_field(&doc, subject)?;
        let token = json_string_field(&doc, token)?;
        let Some(expires) = expires else {
            return Err(ContextError::MalformedWire);
        };
        let expires = parse_ts_text(json_text(&doc.nodes[expires])?)?;
        // Only a request may leave its profile out (§4.1).
        let Some(profile) = profile else {
            return Err(ContextError::UnknownProfile);
        };
        let profile = parse_profile_value(&doc.nodes[profile])?;
        let mut key_sets = Vec::new();
        parse_key_sets_json(&doc, json_items(&doc, raw_sets)?, &mut key_sets)?;
        validate_response_key_sets(&key_sets)?;
        let mut contexts = Vec::new();
        let mut discarded = 0usize;
        parse_contexts_json(
            &doc,
            json_items(&doc, raw_contexts)?,
            &mut contexts,
            &mut discarded,
        )?;
        Ok(Response {
            stamp: Stamp {
                service,
                descriptor_etag: etag,
                subject,
                token,
                expires,
            },
            profile,
            key_sets,
            contexts,
            discarded,
        })
    }
}
