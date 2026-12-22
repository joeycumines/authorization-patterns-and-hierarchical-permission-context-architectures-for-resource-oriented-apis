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
        let Ok(fields) = wire::decode(input, wire::Frame::Message) else {
            return Err(ContextError::MalformedWire);
        };
        let Some(service) = decode_string(&fields, 1)? else {
            return Err(ContextError::InvalidQuery);
        };
        let raw = decode_bytes(&fields, 2)?;
        if raw.len() > 1024 {
            return Err(ContextError::InvalidQuery);
        }
        let anchors = match decode_anchors_list(&raw) {
            Ok(anchors) => anchors,
            Err(ContextError::InvalidContext) => return Err(ContextError::InvalidQuery),
            Err(error) => return Err(error),
        };
        let maximum = match decode_varint(&fields, 3)? {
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
        check_distinct_fields(pairs)?;
        let mut service = String::new();
        let mut anchors = Vec::new();
        let mut maximum = Profile::GrantShaped;
        let mut floor = None;
        for (name, idx) in pairs.iter() {
            if is_json_null(&doc, *idx) {
                continue;
            }
            let value = &doc.nodes[*idx];
            match name.as_str() {
                "service" => service = json_text(value)?.clone(),
                "anchors" => {
                    let list = json_array(value, true)?;
                    if list.len() > 1024 {
                        return Err(ContextError::InvalidQuery);
                    }
                    match parse_anchors_json(&doc, list, &mut anchors) {
                        Ok(()) => {}
                        Err(ContextError::InvalidContext) => {
                            return Err(ContextError::InvalidQuery);
                        }
                        Err(error) => return Err(error),
                    }
                }
                "minSnapshotToken" | "min_snapshot_token" => {
                    floor = Some(json_text(value)?.clone())
                }
                "maxProfile" | "max_profile" => maximum = request_profile(value)?,
                _ => {}
            }
        }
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
        put_bytes_field(out, 2, key.as_bytes());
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

fn decode_bytes(fields: &[Field], number: u32) -> Result<Vec<Vec<u8>>, ContextError> {
    let mut out = Vec::new();
    for field in fields.iter() {
        if field.number == number {
            match &field.value {
                WValue::Bytes(bytes) => out.push(bytes.clone()),
                _ => return Err(ContextError::MalformedWire),
            }
        }
    }
    Ok(out)
}

fn decode_string(fields: &[Field], number: u32) -> Result<Option<String>, ContextError> {
    let mut found: Option<String> = None;
    for field in fields.iter() {
        if field.number == number {
            let WValue::Bytes(bytes) = &field.value else {
                return Err(ContextError::MalformedWire);
            };
            let Ok(text) = String::from_utf8(bytes.to_vec()) else {
                return Err(ContextError::InvalidUtf8);
            };
            if found.is_some() {
                return Err(ContextError::MalformedWire);
            }
            found = Some(text);
        }
    }
    Ok(found)
}

fn decode_varint(fields: &[Field], number: u32) -> Result<Option<u64>, ContextError> {
    let mut found: Option<u64> = None;
    for field in fields.iter() {
        if field.number == number {
            let WValue::Varint(v) = field.value else {
                return Err(ContextError::MalformedWire);
            };
            if found.is_some() {
                return Err(ContextError::MalformedWire);
            }
            found = Some(v);
        }
    }
    Ok(found)
}

fn decode_timestamp_field(fields: &[Field]) -> Result<Timestamp, ContextError> {
    let bytes = decode_bytes(fields, 5)?;
    if bytes.len() != 1 {
        return Err(ContextError::MalformedWire);
    }
    let Ok(inner) = wire::decode(&bytes[0], wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let seconds_raw = match decode_varint(&inner, 1)? {
        Some(v) => v,
        None => 0,
    };
    let nanos_raw = match decode_varint(&inner, 2)? {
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

fn decode_scope_bytes(bytes: &[u8]) -> Result<Scope, ContextError> {
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let has_root = decode_bytes(&fields, 1)?.len();
    let resource = decode_string(&fields, 2)?;
    let collection = decode_string(&fields, 3)?;
    let arms = has_root
        + if resource.is_some() { 1 } else { 0 }
        + if collection.is_some() { 1 } else { 0 };
    if arms != 1 {
        return Err(ContextError::InvalidContext);
    }
    if has_root == 1 {
        let root_bytes = decode_bytes(&fields, 1)?;
        if !root_bytes[0].is_empty() {
            return Err(ContextError::MalformedWire);
        }
        return Ok(Scope::Root);
    }
    if let Some(name) = resource {
        let parsed = parse_name(&name)?;
        return Ok(Scope::Resource(parsed));
    }
    let Some(name) = collection else {
        return Err(ContextError::MalformedWire);
    };
    let parsed = parse_name(&name)?;
    Ok(Scope::Collection(parsed))
}

fn parse_name(text: &str) -> Result<Name, ContextError> {
    match Name::parse(text) {
        Ok(name) => Ok(name),
        Err(_) => Err(ContextError::InvalidContext),
    }
}

fn decode_anchor_bytes(bytes: &[u8]) -> Result<Name, ContextError> {
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let roots = decode_bytes(&fields, 1)?;
    let resources = decode_bytes(&fields, 2)?;
    if roots.len() + resources.len() != 1 {
        return Err(ContextError::InvalidContext);
    }
    if roots.len() == 1 {
        if !roots[0].is_empty() {
            return Err(ContextError::MalformedWire);
        }
        return Ok(Name::root());
    }
    let Ok(text) = String::from_utf8(resources[0].to_vec()) else {
        return Err(ContextError::InvalidUtf8);
    };
    match Name::parse(&text) {
        Ok(name) => Ok(name),
        Err(_) => Err(ContextError::InvalidContext),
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
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let scopes = decode_bytes(&fields, 1)?;
    if scopes.len() != 1 {
        return Err(ContextError::InvalidContext);
    }
    let scope = decode_scope_bytes(&scopes[0])?;
    let key_set = match decode_varint(&fields, 2)? {
        Some(v) => {
            if v == 0 || v > 2_147_483_647u64 {
                return Err(ContextError::InvalidContext);
            }
            v as i32
        }
        None => return Err(ContextError::InvalidContext),
    };
    let kind_raw = match decode_varint(&fields, 3)? {
        Some(v) => v,
        None => 0,
    };
    let kind = decode_kind(kind_raw)?;
    let raw_holes = decode_bytes(&fields, 4)?;
    let mut holes = Vec::new();
    let mut i = 0;
    while i < raw_holes.len() {
        holes.push(decode_scope_bytes(&raw_holes[i])?);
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
        out.push(decode_anchor_bytes(&raw[i])?);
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
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let raw_anchors = decode_bytes(&fields, 1)?;
    if raw_anchors.len() != 1 {
        return Err(ContextError::InvalidContext);
    }
    let anchor = decode_anchor_bytes(&raw_anchors[0])?;
    record_anchor(&anchor, anchors)?;
    let req_bytes = decode_bytes(&fields, 4)?;
    let requested = decode_anchors_list(&req_bytes)?;
    record_requested_anchors(&requested, requested_anchors)?;
    let claim_bytes = decode_bytes(&fields, 2)?;
    let claims = decode_groups_list(&claim_bytes)?;
    let omitted = match decode_varint(&fields, 3)? {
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
    let Ok(fields) = wire::decode(bytes, wire::Frame::Message) else {
        return Err(ContextError::MalformedWire);
    };
    let id = match decode_varint(&fields, 1)? {
        Some(v) => {
            if v == 0 || v > 2_147_483_647u64 {
                return Err(ContextError::MalformedWire);
            }
            v as i32
        }
        None => return Err(ContextError::MalformedWire),
    };
    let raw_keys = decode_bytes(&fields, 2)?;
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
        let Ok(fields) = wire::decode(input, wire::Frame::Message) else {
            return Err(ContextError::MalformedWire);
        };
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
        let profile_raw = match decode_varint(&fields, 6)? {
            Some(v) => v,
            None => 0,
        };
        let profile = match profile_raw {
            1 => Profile::GrantShaped,
            2 => Profile::ScopedClaims,
            _ => return Err(ContextError::UnknownProfile),
        };
        let ks_bytes = decode_bytes(&fields, 7)?;
        let key_sets = decode_key_sets_list(&ks_bytes)?;
        validate_response_key_sets(&key_sets)?;
        let ctx_bytes = decode_bytes(&fields, 8)?;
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
            "ALLOW" | "CLAIM_KIND_ALLOW" | "allow" => Ok(Kind::Allow),
            "DENY" | "CLAIM_KIND_DENY" | "deny" => Ok(Kind::Deny),
            "CONDITIONAL" | "CLAIM_KIND_CONDITIONAL" | "conditional" => Ok(Kind::Conditional),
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

fn json_array<'a>(value: &'a json::Value, required: bool) -> Result<&'a [usize], ContextError> {
    match value {
        json::Value::Null if !required => Ok(&[]),
        json::Value::Array(items) => Ok(items),
        _ => Err(ContextError::MalformedWire),
    }
}

/// Reject two spellings of one field in an object (§4.1). Both spellings of a
/// protobuf name share its camelCase form.
fn check_distinct_fields(pairs: &[(String, usize)]) -> Result<(), ContextError> {
    let mut seen: Vec<String> = Vec::new();
    for (name, _) in pairs.iter() {
        let canonical = json::field_name(name);
        if seen.contains(&canonical) {
            return Err(ContextError::MalformedWire);
        }
        seen.push(canonical);
    }
    Ok(())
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

fn parse_scope_pair(
    doc: &json::Document,
    key: &String,
    idx: usize,
    arm: &mut Option<Scope>,
) -> Result<(), ContextError> {
    if key.as_str() == "serviceRoot" || key.as_str() == "service_root" {
        match &doc.nodes[idx] {
            json::Value::Object(m) if m.is_empty() => {}
            json::Value::Null => return Ok(()),
            _ => return Err(ContextError::MalformedWire),
        }
        if arm.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *arm = Some(Scope::Root);
    } else if key.as_str() == "resource" || key.as_str() == "collection" {
        let text = match &doc.nodes[idx] {
            json::Value::Null => return Ok(()),
            json::Value::String(text) => text,
            _ => return Err(ContextError::MalformedWire),
        };
        let Ok(name) = Name::parse(text) else {
            return Err(ContextError::InvalidContext);
        };
        let chosen = make_scope(key.as_str() == "resource", name);
        if arm.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *arm = Some(chosen);
    }
    Ok(())
}

/// The number of fields in an object whose fields are all distinct.
fn obj_pair_count(doc: &json::Document, node_idx: usize) -> Result<usize, ContextError> {
    match &doc.nodes[node_idx] {
        json::Value::Object(pairs) => {
            check_distinct_fields(pairs)?;
            Ok(pairs.len())
        }
        _ => Err(ContextError::MalformedWire),
    }
}

fn obj_pair_at(doc: &json::Document, node_idx: usize, i: usize) -> (String, usize) {
    match &doc.nodes[node_idx] {
        json::Value::Object(pairs) => (pairs[i].0.clone(), pairs[i].1),
        _ => (String::new(), 0),
    }
}

fn parse_scope_json(doc: &json::Document, node_idx: usize) -> Result<Scope, ContextError> {
    let len = obj_pair_count(doc, node_idx)?;
    let mut arm: Option<Scope> = None;
    let mut i = 0;
    while i < len {
        let (key, val_idx) = obj_pair_at(doc, node_idx, i);
        parse_scope_pair(doc, &key, val_idx, &mut arm)?;
        i += 1;
    }
    match arm {
        Some(scope) => Ok(scope),
        None => Err(ContextError::InvalidContext),
    }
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

fn parse_group_pair(
    doc: &json::Document,
    name: &String,
    idx: usize,
    scope: &mut Option<Scope>,
    seen_key_set: &mut bool,
    key_set: &mut i32,
    kind: &mut Option<Kind>,
    holes: &mut Vec<Scope>,
) -> Result<(), ContextError> {
    if is_json_null(doc, idx) {
        return Ok(());
    }
    if name.as_str() == "scope" {
        if scope.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *scope = Some(parse_scope_json(doc, idx)?);
    } else if name.as_str() == "keySet" || name.as_str() == "key_set" {
        if *seen_key_set {
            return Err(ContextError::MalformedWire);
        }
        *seen_key_set = true;
        *key_set = json_i32(&doc.nodes[idx])?;
        if *key_set <= 0 {
            return Err(ContextError::InvalidContext);
        }
    } else if name.as_str() == "kind" {
        if kind.is_some() {
            return Err(ContextError::MalformedWire);
        }
        *kind = Some(json_kind(&doc.nodes[idx])?);
    } else if name.as_str() == "holes" {
        let list = json_array(&doc.nodes[idx], false)?;
        parse_holes_json(doc, list, holes)?;
    }
    Ok(())
}

fn parse_group_json(doc: &json::Document, node_idx: usize) -> Result<Group, ContextError> {
    let len = obj_pair_count(doc, node_idx)?;
    let mut scope: Option<Scope> = None;
    let mut seen_key_set = false;
    let mut key_set = 0i32;
    let mut kind: Option<Kind> = None;
    let mut holes = Vec::new();
    let mut i = 0;
    while i < len {
        let (name, val_idx) = obj_pair_at(doc, node_idx, i);
        parse_group_pair(
            doc,
            &name,
            val_idx,
            &mut scope,
            &mut seen_key_set,
            &mut key_set,
            &mut kind,
            &mut holes,
        )?;
        i += 1;
    }
    if !seen_key_set || key_set <= 0 {
        return Err(ContextError::InvalidContext);
    }
    let Some(scope) = scope else {
        return Err(ContextError::InvalidContext);
    };
    let Some(kind) = kind else {
        return Err(ContextError::InvalidContext);
    };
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

/// The value of a field, or `None` when it is absent or `null`. The object's
/// fields are distinct, so at most one spelling is present.
fn set_field(doc: &json::Document, node_idx: usize, camel: &[u8], snake: &[u8]) -> Option<usize> {
    match &doc.nodes[node_idx] {
        json::Value::Object(pairs) => find_set_field(doc, pairs, camel, snake),
        _ => None,
    }
}

fn find_set_field(
    doc: &json::Document,
    pairs: &[(String, usize)],
    camel: &[u8],
    snake: &[u8],
) -> Option<usize> {
    for pair in pairs.iter() {
        let named = crate::name::equal(pair.0.as_bytes(), camel)
            || crate::name::equal(pair.0.as_bytes(), snake);
        if named && !is_json_null(doc, pair.1) {
            return Some(pair.1);
        }
    }
    None
}

/// Reads fields in the same order as `decode_context`, whatever order the
/// document gives them.
fn parse_context_json(
    doc: &json::Document,
    node_idx: usize,
    anchors: &mut Vec<Name>,
    requested_anchors: &mut Vec<Name>,
) -> Result<Context, ContextError> {
    obj_pair_count(doc, node_idx)?;
    let Some(anchor_idx) = set_field(doc, node_idx, b"anchor", b"anchor") else {
        return Err(ContextError::InvalidContext);
    };
    let anchor = parse_anchor_json(doc, anchor_idx)?;
    record_anchor(&anchor, anchors)?;
    let mut requested = Vec::new();
    if let Some(idx) = set_field(doc, node_idx, b"requestedAnchors", b"requested_anchors") {
        let list = json_array(&doc.nodes[idx], false)?;
        parse_anchors_json(doc, list, &mut requested)?;
    }
    record_requested_anchors(&requested, requested_anchors)?;
    let mut claims = Vec::new();
    if let Some(idx) = set_field(doc, node_idx, b"claims", b"claims") {
        let list = json_array(&doc.nodes[idx], false)?;
        parse_groups_json(doc, list, &mut claims)?;
    }
    let omitted = match set_field(doc, node_idx, b"descendantsOmitted", b"descendants_omitted") {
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
            "PROFILE_GRANT_SHAPED" | "GRANT_SHAPED" | "grantShaped" => Ok(Profile::GrantShaped),
            "PROFILE_SCOPED_CLAIMS" | "SCOPED_CLAIMS" | "scopedClaims" => Ok(Profile::ScopedClaims),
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

fn parse_key_set_pair(
    doc: &json::Document,
    kn: &String,
    ki: usize,
    id: &mut i32,
    seen_id: &mut bool,
    keys: &mut Vec<String>,
    seen_keys: &mut bool,
) -> Result<(), ContextError> {
    if is_json_null(doc, ki) {
        return Ok(());
    }
    if kn.as_str() == "id" {
        if *seen_id {
            return Err(ContextError::MalformedWire);
        }
        *seen_id = true;
        let value = json_i32(&doc.nodes[ki])?;
        if value <= 0 {
            return Err(ContextError::MalformedWire);
        }
        *id = value;
    } else if kn.as_str() == "keys" {
        if *seen_keys {
            return Err(ContextError::MalformedWire);
        }
        *seen_keys = true;
        let arr = json_array(&doc.nodes[ki], false)?;
        parse_key_set_keys_json(doc, arr, keys)?;
    }
    Ok(())
}

fn parse_one_key_set_json(doc: &json::Document, node_idx: usize) -> Result<KeySet, ContextError> {
    let len = obj_pair_count(doc, node_idx)?;
    let mut id = 0i32;
    let mut seen_id = false;
    let mut keys = Vec::new();
    let mut seen_keys = false;
    let mut i = 0;
    while i < len {
        let (kn, ki) = obj_pair_at(doc, node_idx, i);
        parse_key_set_pair(
            doc,
            &kn,
            ki,
            &mut id,
            &mut seen_id,
            &mut keys,
            &mut seen_keys,
        )?;
        i += 1;
    }
    if !seen_id || id <= 0 {
        return Err(ContextError::MalformedWire);
    }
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
        let root = doc.root;
        let mut service = String::new();
        let mut etag = String::new();
        let mut subject = String::new();
        let mut token = String::new();
        let mut expires: Option<Timestamp> = None;
        let mut profile: Option<Profile> = None;
        let mut key_sets = Vec::new();
        let mut contexts = Vec::new();
        let mut discarded = 0usize;
        let pairs = obj_pairs(&doc.nodes[root])?;
        check_distinct_fields(pairs)?;
        for (name, idx) in pairs.iter() {
            if is_json_null(&doc, *idx) {
                continue;
            }
            let value = &doc.nodes[*idx];
            match name.as_str() {
                "service" => service = json_text(value)?.clone(),
                "descriptorEtag" | "descriptor_etag" => etag = json_text(value)?.clone(),
                "subjectContextId" | "subject_context_id" => subject = json_text(value)?.clone(),
                "snapshotToken" | "snapshot_token" => token = json_text(value)?.clone(),
                "expireTime" | "expire_time" => expires = Some(parse_ts_text(json_text(value)?)?),
                "profile" => profile = Some(parse_profile_value(value)?),
                "keySets" | "key_sets" => {
                    parse_key_sets_json(&doc, json_array(value, false)?, &mut key_sets)?
                }
                "contexts" => parse_contexts_json(
                    &doc,
                    json_array(value, false)?,
                    &mut contexts,
                    &mut discarded,
                )?,
                _ => {}
            }
        }
        let Some(expires) = expires else {
            return Err(ContextError::MalformedWire);
        };
        // Only a request may leave its profile out (§4.1).
        let Some(profile) = profile else {
            return Err(ContextError::UnknownProfile);
        };
        validate_response_key_sets(&key_sets)?;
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
