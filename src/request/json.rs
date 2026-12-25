//! Schema-driven ProtoJSON decoder feeding `request::Message` (§§4.1, 4.4).
//! Uses an explicit work stack so neither parsing nor dropping needs recursion.

use super::{DecodeError as Error, Field, Message, Method, Row, Schema, Value};
use crate::descriptor::schema::Column;
use crate::json::{self, Value as JVal};
use alloc::string::String;
use alloc::vec::Vec;

fn map_json_error(err: json::Error) -> Error {
    match err {
        json::Error::TooLarge => Error::TooLarge,
        json::Error::TooManyItems => Error::TooManyItems,
        json::Error::InvalidUtf8 => Error::InvalidUtf8,
        _ => Error::Malformed,
    }
}

fn message_id(schema: &Schema, name: &str) -> Result<usize, Error> {
    match schema.message_index(name) {
        Some(index) => Ok(index),
        None => Err(Error::UnknownType),
    }
}

use crate::json::scalar::{max_exponent, parse_duration, parse_integer, parse_timestamp};

fn decimal_is_zero(raw: &[u8]) -> bool {
    for &b in raw {
        if b == b'e' || b == b'E' {
            return true;
        }
        if b >= b'1' && b <= b'9' {
            return false;
        }
    }
    true
}

fn compare_over_threshold(digit: u8, at: &mut usize, threshold: &[u8]) -> u8 {
    let index = *at;
    if index < threshold.len() {
        *at = index + 1;
        let limit = threshold[index] - b'0';
        if digit != limit {
            if digit > limit {
                return 1;
            }
            return 2;
        }
        0
    } else if digit != 0 {
        1
    } else {
        0
    }
}

fn compare_threshold_digits(
    raw: &[u8],
    start: usize,
    end: usize,
    at: &mut usize,
    threshold: &[u8],
) -> u8 {
    let mut p = start;
    while p < end {
        let outcome = compare_over_threshold(raw[p] - b'0', at, threshold);
        if outcome != 0 {
            return outcome;
        }
        p += 1;
    }
    0
}

struct DoubleParts {
    int_start: usize,
    int_end: usize,
    frac_start: usize,
    frac_end: usize,
    exponent: i64,
    valid: bool,
}

fn scan_digit_run(raw: &[u8], mut at: usize) -> usize {
    while at < raw.len() && raw[at] >= b'0' && raw[at] <= b'9' {
        at += 1;
    }
    at
}

fn scan_float_exponent(raw: &[u8], start: usize) -> (bool, i64) {
    let mut at = start;
    let mut any = false;
    let mut exp: i64 = 0;
    while at < raw.len() && raw[at] >= b'0' && raw[at] <= b'9' {
        any = true;
        if exp < max_exponent() {
            exp = exp * 10 + (raw[at] - b'0') as i64;
        }
        at += 1;
    }
    (any, exp)
}

fn json_double_parts(raw: &[u8]) -> DoubleParts {
    let len = raw.len();
    let mut i = 0;
    if raw[0] == b'-' {
        i = 1;
    }
    let int_start = i;
    i = scan_digit_run(raw, i);
    let int_end = i;
    let mut frac_start = i;
    if i < len && raw[i] == b'.' {
        i += 1;
        frac_start = i;
        i = scan_digit_run(raw, i);
    }
    let frac_end = i;
    let mut exponent: i64 = 0;
    let mut valid = true;
    if i < len && (raw[i] == b'e' || raw[i] == b'E') {
        i += 1;
        let mut negative = false;
        if i < len && (raw[i] == b'+' || raw[i] == b'-') {
            if raw[i] == b'-' {
                negative = true;
            }
            i += 1;
        }
        let parsed = scan_float_exponent(raw, i);
        if !parsed.0 {
            valid = false;
        } else if negative {
            exponent = 0 - parsed.1;
        } else {
            exponent = parsed.1;
        }
    }
    DoubleParts {
        int_start,
        int_end,
        frac_start,
        frac_end,
        exponent,
        valid,
    }
}

fn skip_zero_digits(raw: &[u8], mut at: usize, end: usize) -> usize {
    while at < end && raw[at] == b'0' {
        at += 1;
    }
    at
}

fn json_number_overflows_double(raw: &[u8]) -> bool {
    if raw.is_empty() {
        return false;
    }
    let parts = json_double_parts(raw);
    if !parts.valid {
        return false;
    }
    let int_significant = skip_zero_digits(raw, parts.int_start, parts.int_end);
    let mut sig_int_start = parts.int_end;
    let mut sig_int_end = parts.int_end;
    let mut sig_frac_start = parts.frac_start;
    let mut sig_frac_end = parts.frac_end;
    let effective_exp: i64;
    if int_significant < parts.int_end {
        sig_int_start = int_significant;
        sig_int_end = parts.int_end;
        effective_exp = (parts.int_end - int_significant) as i64 - 1 + parts.exponent;
    } else {
        let frac_significant = skip_zero_digits(raw, parts.frac_start, parts.frac_end);
        if frac_significant == parts.frac_end {
            return false;
        }
        sig_frac_start = frac_significant;
        sig_frac_end = parts.frac_end;
        effective_exp = 0 - ((frac_significant - parts.frac_start) as i64) - 1 + parts.exponent;
    }
    if effective_exp > 308 {
        return true;
    }
    if effective_exp < 308 {
        return false;
    }
    let threshold: &[u8] = b"179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792";
    let mut at = 0usize;
    let int_cmp = compare_threshold_digits(raw, sig_int_start, sig_int_end, &mut at, threshold);
    if int_cmp != 0 {
        return int_cmp == 1;
    }
    let frac_cmp = compare_threshold_digits(raw, sig_frac_start, sig_frac_end, &mut at, threshold);
    if frac_cmp != 0 {
        return frac_cmp == 1;
    }
    at == threshold.len()
}

/// Negative zero counts as a value, as it does in the binary encoding.
fn is_default_float(raw: &[u8]) -> bool {
    raw.is_empty() || (decimal_is_zero(raw) && raw[0] != b'-')
}

/// Whether the number is anything but the default of its type.
fn validate_float(val: &JVal) -> Result<bool, Error> {
    match val {
        JVal::Number(raw) => {
            if json_number_overflows_double(raw) {
                return Err(Error::Malformed);
            }
            Ok(!is_default_float(raw))
        }
        JVal::String(s) => {
            if s.as_str() == "NaN" || s.as_str() == "Infinity" || s.as_str() == "-Infinity" {
                return Ok(true);
            }
            let Ok(end) = json::scan_number(s.as_bytes(), 0) else {
                return Err(Error::Malformed);
            };
            if end != s.len() || json_number_overflows_double(s.as_bytes()) {
                return Err(Error::Malformed);
            }
            Ok(!is_default_float(s.as_bytes()))
        }
        _ => Err(Error::Malformed),
    }
}

fn b64_val(b: u8) -> Option<(u8, u8)> {
    match b {
        b'A'..=b'Z' => Some((b - b'A', 0)),
        b'a'..=b'z' => Some((b - b'a' + 26, 0)),
        b'0'..=b'9' => Some((b - b'0' + 52, 0)),
        b'+' => Some((62, 1)),
        b'/' => Some((63, 1)),
        b'-' => Some((62, 2)),
        b'_' => Some((63, 2)),
        _ => None,
    }
}

fn decode_base64(input: &[u8]) -> Result<Vec<u8>, Error> {
    let mut len = input.len();
    let mut pad = 0_usize;
    while len > 0 && input[len - 1] == b'=' {
        len -= 1;
        pad += 1;
    }
    if pad > 2 || len % 4 == 1 {
        return Err(Error::Malformed);
    }
    if pad != 0 && (input.len() % 4 != 0 || len % 4 != 4 - pad) {
        return Err(Error::Malformed);
    }
    let mut std_seen = false;
    let mut url_seen = false;
    let mut vals = Vec::new();
    let mut i = 0;
    while i < len {
        let Some((v, kind)) = b64_val(input[i]) else {
            return Err(Error::Malformed);
        };
        if kind == 1 {
            std_seen = true;
        } else if kind == 2 {
            url_seen = true;
        }
        if std_seen && url_seen {
            return Err(Error::Malformed);
        }
        vals.push(v);
        i += 1;
    }
    let mut out = Vec::new();
    let mut j = 0;
    while j + 4 <= vals.len() {
        let a = vals[j];
        let b = vals[j + 1];
        let c = vals[j + 2];
        let d = vals[j + 3];
        out.push(a * 4 + b / 16);
        out.push((b % 16) * 16 + c / 4);
        out.push((c % 4) * 64 + d);
        j += 4;
    }
    let rem = vals.len() - j;
    if rem == 2 {
        let a = vals[j];
        let b = vals[j + 1];
        out.push(a * 4 + b / 16);
    } else if rem == 3 {
        let a = vals[j];
        let b = vals[j + 1];
        let c = vals[j + 2];
        out.push(a * 4 + b / 16);
        out.push((b % 16) * 16 + c / 4);
    }
    if out.len() > json::max_bytes() {
        return Err(Error::TooLarge);
    }
    Ok(out)
}

/// What may follow the bytes of a mask path read so far.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MaskState {
    /// A segment must begin here.
    Start,
    /// Inside a camelCase field name.
    Name,
    /// Inside a backtick-quoted map key, which is copied as written.
    Quoted,
    /// After a `*` or a closing backtick: only a dot may follow.
    Closed,
}

fn step_mask(state: MaskState, b: u8, out: &mut Vec<u8>) -> Result<MaskState, Error> {
    match state {
        MaskState::Quoted => {
            out.push(b);
            if b == b'`' {
                return Ok(MaskState::Closed);
            }
            Ok(MaskState::Quoted)
        }
        MaskState::Start => {
            let next = match b {
                b'a'..=b'z' => MaskState::Name,
                b'*' => MaskState::Closed,
                b'`' => MaskState::Quoted,
                _ => return Err(Error::InvalidMask),
            };
            out.push(b);
            Ok(next)
        }
        MaskState::Name | MaskState::Closed => {
            if b == b'.' {
                out.push(b);
                return Ok(MaskState::Start);
            }
            if state == MaskState::Closed {
                return Err(Error::InvalidMask);
            }
            if b >= b'A' && b <= b'Z' {
                out.push(b'_');
                out.push(b + 32);
            } else if (b >= b'a' && b <= b'z') || (b >= b'0' && b <= b'9') {
                out.push(b);
            } else {
                return Err(Error::InvalidMask);
            }
            Ok(MaskState::Name)
        }
    }
}

/// Convert one path to the spelling a binary FieldMask carries. Besides
/// camelCase names this accepts `*` and quoted map keys, which a service
/// with Field Guards reads itself because protobuf libraries do not (§4.5).
fn normalize_mask_segment(seg: &[u8]) -> Result<Vec<u8>, Error> {
    let mut normalized = Vec::new();
    let mut state = MaskState::Start;
    for &b in seg {
        state = step_mask(state, b, &mut normalized)?;
    }
    if state == MaskState::Start || state == MaskState::Quoted {
        return Err(Error::InvalidMask);
    }
    Ok(normalized)
}

/// Split a mask at the commas between its paths, not at those inside a key.
fn parse_field_mask(raw: &[u8]) -> Result<Vec<Vec<u8>>, Error> {
    if raw.is_empty() {
        return Ok(Vec::new());
    }
    let mut paths = Vec::new();
    let mut start = 0;
    let mut quoted = false;
    let mut i = 0;
    while i <= raw.len() {
        if i < raw.len() && raw[i] == b'`' {
            quoted = !quoted;
        }
        if i == raw.len() || (raw[i] == b',' && !quoted) {
            if paths.len() == json::max_array_items() {
                return Err(Error::TooManyItems);
            }
            let (pre, _) = raw.split_at(i);
            let (_, seg) = pre.split_at(start);
            paths.push(normalize_mask_segment(seg)?);
            start = i + 1;
        }
        i += 1;
    }
    Ok(paths)
}

pub(super) fn resolve_column(fields: &[Column], spelling: &String) -> Result<usize, Error> {
    let mut found: Option<usize> = None;
    let mut i = 0;
    while i < fields.len() {
        if fields[i].name == *spelling || fields[i].json_name == *spelling {
            if found.is_some() {
                return Err(Error::Malformed);
            }
            found = Some(i);
        }
        i += 1;
    }
    match found {
        Some(idx) => Ok(idx),
        None => Err(Error::Malformed),
    }
}

fn is_null_present(column: &Column) -> bool {
    if let Some(name) = &column.type_name {
        name.as_str() == "google.protobuf.NullValue" || name.as_str() == "google.protobuf.Value"
    } else {
        false
    }
}

fn is_wrapper(name: &String) -> bool {
    name.as_str() == "google.protobuf.DoubleValue"
        || name.as_str() == "google.protobuf.FloatValue"
        || name.as_str() == "google.protobuf.Int64Value"
        || name.as_str() == "google.protobuf.UInt64Value"
        || name.as_str() == "google.protobuf.Int32Value"
        || name.as_str() == "google.protobuf.UInt32Value"
        || name.as_str() == "google.protobuf.BoolValue"
        || name.as_str() == "google.protobuf.StringValue"
        || name.as_str() == "google.protobuf.BytesValue"
}

fn enum_by_name(values: &[(String, i32)], name: &String) -> Option<i32> {
    for (entry_name, entry_val) in values.iter() {
        if *entry_name == *name {
            return Some(*entry_val);
        }
    }
    None
}

fn enum_has_value(values: &[(String, i32)], n: i32) -> bool {
    for (_, entry_val) in values.iter() {
        if *entry_val == n {
            return true;
        }
    }
    false
}

fn decode_enum(schema: &Schema, column: &Column, val: &JVal) -> Result<(Value, bool), Error> {
    let Some(type_name) = &column.type_name else {
        return Err(Error::UnknownType);
    };
    let Some(enumeration) = schema.enumeration(type_name) else {
        return Err(Error::UnknownType);
    };
    match val {
        JVal::Null => {
            if type_name.as_str() == "google.protobuf.NullValue" {
                Ok((Value::Word(0), column.explicit || column.repeated))
            } else {
                Err(Error::Malformed)
            }
        }
        JVal::String(name) => {
            let Some(entry_val) = enum_by_name(&enumeration.values, name) else {
                return Err(Error::Malformed);
            };
            let w = (entry_val as u32) as u64;
            Ok((
                Value::Word(w),
                column.explicit || column.repeated || entry_val != 0,
            ))
        }
        JVal::Number(raw) => {
            let w = parse_integer(raw, 32, false)?;
            let n = w as u32 as i32;
            if enumeration.closed && !enum_has_value(&enumeration.values, n) {
                return Err(Error::Malformed);
            }
            Ok((Value::Word(w), column.explicit || column.repeated || n != 0))
        }
        _ => Err(Error::Malformed),
    }
}

fn decode_scalar(schema: &Schema, column: &Column, val: &JVal) -> Result<(Value, bool), Error> {
    match column.kind {
        1 | 2 => {
            let nonzero = validate_float(val)?;
            let word = if nonzero { 1_u64 } else { 0_u64 };
            Ok((
                Value::Word(word),
                column.explicit || column.repeated || nonzero,
            ))
        }
        8 => {
            let JVal::Bool(b) = val else {
                return Err(Error::Malformed);
            };
            let word = if *b { 1_u64 } else { 0_u64 };
            Ok((Value::Word(word), column.explicit || column.repeated || *b))
        }
        9 => {
            let JVal::String(text) = val else {
                return Err(Error::Malformed);
            };
            let nonempty = !text.is_empty();
            Ok((
                Value::Bytes(text.as_bytes().to_vec()),
                column.explicit || column.repeated || nonempty,
            ))
        }
        12 => {
            let JVal::String(text) = val else {
                return Err(Error::Malformed);
            };
            let bytes = decode_base64(text.as_bytes())?;
            let nonempty = !bytes.is_empty();
            Ok((
                Value::Bytes(bytes),
                column.explicit || column.repeated || nonempty,
            ))
        }
        14 => decode_enum(schema, column, val),
        3..=7 | 13 | 15..=18 => {
            let width = if matches!(column.kind, 5 | 7 | 13 | 15 | 17) {
                32
            } else {
                64
            };
            let unsigned = matches!(column.kind, 4 | 6 | 7 | 13);
            let w = match val {
                JVal::Number(b) => parse_integer(b, width, unsigned)?,
                JVal::String(s) => parse_integer(s.as_bytes(), width, unsigned)?,
                _ => return Err(Error::Malformed),
            };
            Ok((Value::Word(w), column.explicit || column.repeated || w != 0))
        }
        _ => Err(Error::UnknownType),
    }
}

fn push_field(row: &mut Row, column: &Column, value: Value, populated: bool) {
    let mut i = 0;
    while i < row.fields.len() {
        if row.fields[i].name == column.name {
            row.fields[i].values.push(value);
            row.fields[i].occurrences += 1;
            if populated {
                row.fields[i].populated = true;
            }
            return;
        }
        i += 1;
    }
    let mut values = Vec::new();
    values.push(value);
    row.fields.push(Field {
        name: column.name.clone(),
        values,
        populated,
        oneof: column.real_oneof.clone(),
        occurrences: 1,
    });
}

fn push_synthetic_field(row: &mut Row, name: &str, values: Vec<Value>, populated: bool) {
    let count = values.len();
    row.fields.push(Field {
        name: String::from(name),
        values,
        populated,
        oneof: None,
        occurrences: count,
    });
}

struct Task {
    message_idx: usize,
    row_idx: usize,
    node_idx: usize,
}

fn rsplit_slash(bytes: &[u8]) -> Option<usize> {
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        if bytes[i] == b'/' {
            if i + 1 >= bytes.len() {
                return None;
            }
            return Some(i + 1);
        }
    }
    None
}

fn decode_map_entries(
    schema: &Schema,
    doc: &json::Document,
    rows: &mut Vec<Row>,
    work: &mut Vec<Task>,
    row_idx: usize,
    col: &Column,
    cid: usize,
    map_entries: &[(String, usize)],
    limit: usize,
) -> Result<(), Error> {
    if map_entries.len() > limit {
        return Err(Error::TooManyItems);
    }
    let entry_msg = &schema.messages[cid];
    let Some(key_col) = entry_msg.field(1) else {
        return Err(Error::UnknownType);
    };
    let Some(val_col) = entry_msg.field(2) else {
        return Err(Error::UnknownType);
    };
    for (k_text, v_node_idx) in map_entries.iter() {
        let k_val = match key_col.kind {
            8 => match k_text.as_str() {
                "true" => Value::Word(1),
                "false" => Value::Word(0),
                _ => return Err(Error::Malformed),
            },
            9 => Value::Bytes(k_text.as_bytes().to_vec()),
            3..=7 | 13 | 15..=18 => {
                let w = if matches!(key_col.kind, 5 | 7 | 13 | 15 | 17) {
                    32
                } else {
                    64
                };
                let u = matches!(key_col.kind, 4 | 6 | 7 | 13);
                Value::Word(parse_integer(k_text.as_bytes(), w, u)?)
            }
            _ => return Err(Error::UnknownType),
        };
        let entry_row_idx = rows.len();
        rows.push(Row {
            fields: Vec::new(),
            unknown: false,
        });
        push_field(&mut rows[entry_row_idx], key_col, k_val, true);
        let v_node = &doc.nodes[*v_node_idx];
        if matches!(v_node, JVal::Null) && !is_null_present(val_col) {
            return Err(Error::Malformed);
        }
        if val_col.kind == 11 {
            let Some(vtn) = &val_col.type_name else {
                return Err(Error::UnknownType);
            };
            let vcid = message_id(schema, vtn)?;
            let child_row_idx = rows.len();
            rows.push(Row {
                fields: Vec::new(),
                unknown: false,
            });
            push_field(
                &mut rows[entry_row_idx],
                val_col,
                Value::Message(child_row_idx),
                true,
            );
            work.push(Task {
                message_idx: vcid,
                row_idx: child_row_idx,
                node_idx: *v_node_idx,
            });
        } else {
            let (sv, sp) = decode_scalar(schema, val_col, v_node)?;
            push_field(&mut rows[entry_row_idx], val_col, sv, sp);
        }
        push_field(&mut rows[row_idx], col, Value::Message(entry_row_idx), true);
    }
    Ok(())
}

fn decode_array_items(
    schema: &Schema,
    doc: &json::Document,
    rows: &mut Vec<Row>,
    work: &mut Vec<Task>,
    row_idx: usize,
    col: &Column,
    child_msg: Option<usize>,
    items: &[usize],
    limit: usize,
) -> Result<(), Error> {
    if items.len() > limit {
        return Err(Error::TooManyItems);
    }
    for &item_idx in items.iter() {
        let item_val = &doc.nodes[item_idx];
        if matches!(item_val, JVal::Null) && !is_null_present(col) {
            return Err(Error::Malformed);
        }
        if let Some(cid) = child_msg {
            let child_row_idx = rows.len();
            rows.push(Row {
                fields: Vec::new(),
                unknown: false,
            });
            push_field(&mut rows[row_idx], col, Value::Message(child_row_idx), true);
            work.push(Task {
                message_idx: cid,
                row_idx: child_row_idx,
                node_idx: item_idx,
            });
        } else {
            let (sv, _) = decode_scalar(schema, col, item_val)?;
            push_field(&mut rows[row_idx], col, sv, true);
        }
    }
    Ok(())
}

fn is_json_string(doc: &json::Document, idx: usize) -> bool {
    matches!(&doc.nodes[idx], JVal::String(_))
}

fn find_any_type(doc: &json::Document, entries: &[(String, usize)]) -> Result<usize, Error> {
    let mut type_url: Option<usize> = None;
    let mut i = 0;
    while i < entries.len() {
        if matches!(entries[i].0.as_str(), "@type") {
            if type_url.is_some() {
                return Err(Error::Malformed);
            }
            let v_idx = entries[i].1;
            if !is_json_string(doc, v_idx) {
                return Err(Error::Malformed);
            }
            type_url = Some(v_idx);
        }
        i += 1;
    }
    match type_url {
        Some(idx) => Ok(idx),
        None => Err(Error::Malformed),
    }
}

// Both JSON spellings identify the same field, even for an ignored null.
// Only values that establish presence, however, occupy a oneof.
fn field_present(
    col: &Column,
    value: &JVal,
    fields: &mut Vec<u32>,
    oneofs: &mut Vec<String>,
) -> Result<bool, Error> {
    if fields.contains(&col.number) {
        return Err(Error::Malformed);
    }
    fields.push(col.number);
    if matches!(value, JVal::Null) && (col.repeated || !is_null_present(col)) {
        return Ok(false);
    }
    if let Some(oneof) = &col.real_oneof {
        if oneofs.contains(oneof) {
            return Err(Error::Malformed);
        }
        oneofs.push(oneof.clone());
    }
    Ok(true)
}

fn decode_object_fields(
    schema: &Schema,
    method: &Method,
    doc: &json::Document,
    rows: &mut Vec<Row>,
    work: &mut Vec<Task>,
    message_idx: usize,
    row_idx: usize,
    entries: &[(String, usize)],
) -> Result<(), Error> {
    let msg = &schema.messages[message_idx];
    let mut seen_fields: Vec<u32> = Vec::new();
    let mut seen_oneofs: Vec<String> = Vec::new();
    for (spelling, val_idx) in entries.iter() {
        let col_idx = resolve_column(&msg.fields, spelling)?;
        let col = &msg.fields[col_idx];
        let val = &doc.nodes[*val_idx];
        if !field_present(col, val, &mut seen_fields, &mut seen_oneofs)? {
            continue;
        }
        let limit = method.item_limit(row_idx, &col.name);
        if col.repeated {
            let child_msg = if col.kind == 11 {
                let Some(tn) = &col.type_name else {
                    return Err(Error::UnknownType);
                };
                Some(message_id(schema, tn)?)
            } else {
                None
            };
            let is_map = match child_msg {
                Some(cid) => schema.messages[cid].map_entry,
                None => false,
            };
            if is_map {
                let Some(cid) = child_msg else {
                    return Err(Error::UnknownType);
                };
                let JVal::Object(map_entries) = val else {
                    return Err(Error::Malformed);
                };
                decode_map_entries(
                    schema,
                    doc,
                    rows,
                    work,
                    row_idx,
                    col,
                    cid,
                    map_entries,
                    limit,
                )?;
            } else {
                let JVal::Array(items) = val else {
                    return Err(Error::Malformed);
                };
                decode_array_items(
                    schema, doc, rows, work, row_idx, col, child_msg, items, limit,
                )?;
            }
        } else if col.kind == 11 {
            let Some(tn) = &col.type_name else {
                return Err(Error::UnknownType);
            };
            let cid = message_id(schema, tn)?;
            let child_row_idx = rows.len();
            rows.push(Row {
                fields: Vec::new(),
                unknown: false,
            });
            push_field(&mut rows[row_idx], col, Value::Message(child_row_idx), true);
            work.push(Task {
                message_idx: cid,
                row_idx: child_row_idx,
                node_idx: *val_idx,
            });
        } else {
            let (sv, pop) = decode_scalar(schema, col, val)?;
            push_field(&mut rows[row_idx], col, sv, pop);
        }
    }
    Ok(())
}

fn value_arm_name(node: &JVal) -> String {
    match node {
        JVal::Null => String::from("null_value"),
        JVal::Bool(_) => String::from("bool_value"),
        JVal::Number(_) => String::from("number_value"),
        JVal::String(_) => String::from("string_value"),
        JVal::Array(_) => String::from("list_value"),
        JVal::Object(_) => String::from("struct_value"),
    }
}

fn push_synthetic_text_field(row: &mut Row, name: String, values: Vec<Value>, populated: bool) {
    let count = values.len();
    row.fields.push(Field {
        name,
        values,
        populated,
        oneof: None,
        occurrences: count,
    });
}

/// The members need no rows, because a guard cannot name anything inside a
/// dynamic value. Whether there are any decides whether the value is written.
fn push_container_field(row: &mut Row, name: &str, populated: bool) {
    let mut values = Vec::new();
    values.push(Value::Word(1));
    push_synthetic_field(row, name, values, populated);
}

/// The row of a list or a struct that a dynamic value holds.
fn container_row(name: &str, populated: bool) -> Row {
    let mut row = Row {
        fields: Vec::new(),
        unknown: false,
    };
    push_container_field(&mut row, name, populated);
    row
}

enum Wkt {
    Timestamp,
    Duration,
    FieldMask,
    Wrapper,
    Any,
    Value,
    ListValue,
    Struct,
    Ordinary,
}

fn classify_wkt(name: &String) -> Wkt {
    if name.as_str() == "google.protobuf.Timestamp" {
        Wkt::Timestamp
    } else if name.as_str() == "google.protobuf.Duration" {
        Wkt::Duration
    } else if name.as_str() == "google.protobuf.FieldMask" {
        Wkt::FieldMask
    } else if is_wrapper(name) {
        Wkt::Wrapper
    } else if name.as_str() == "google.protobuf.Any" {
        Wkt::Any
    } else if name.as_str() == "google.protobuf.Value" {
        Wkt::Value
    } else if name.as_str() == "google.protobuf.ListValue" {
        Wkt::ListValue
    } else if name.as_str() == "google.protobuf.Struct" {
        Wkt::Struct
    } else {
        Wkt::Ordinary
    }
}

fn decode_task(
    schema: &Schema,
    method: &Method,
    doc: &json::Document,
    rows: &mut Vec<Row>,
    work: &mut Vec<Task>,
    task: Task,
) -> Result<(), Error> {
    let msg = &schema.messages[task.message_idx];
    let node = &doc.nodes[task.node_idx];

    match classify_wkt(&msg.name) {
        Wkt::Timestamp => {
            let JVal::String(s) = node else {
                return Err(Error::Malformed);
            };
            let (secs, ns) = parse_timestamp(s.as_bytes())?;
            let mut sv = Vec::new();
            sv.push(Value::Word(secs as u64));
            push_synthetic_field(&mut rows[task.row_idx], "seconds", sv, secs != 0);
            let mut nv = Vec::new();
            nv.push(Value::Word(ns as u32 as u64));
            push_synthetic_field(&mut rows[task.row_idx], "nanos", nv, ns != 0);
            Ok(())
        }
        Wkt::Duration => {
            let JVal::String(s) = node else {
                return Err(Error::Malformed);
            };
            let (secs, ns) = parse_duration(s.as_bytes())?;
            let mut sv = Vec::new();
            sv.push(Value::Word(secs as u64));
            push_synthetic_field(&mut rows[task.row_idx], "seconds", sv, secs != 0);
            let mut nv = Vec::new();
            nv.push(Value::Word(ns as u32 as u64));
            push_synthetic_field(&mut rows[task.row_idx], "nanos", nv, ns != 0);
            Ok(())
        }
        Wkt::FieldMask => {
            let JVal::String(s) = node else {
                return Err(Error::Malformed);
            };
            let paths = parse_field_mask(s.as_bytes())?;
            let mut pv = Vec::new();
            for p in paths.iter() {
                pv.push(Value::Bytes(p.clone()));
            }
            let populated = !pv.is_empty();
            push_synthetic_field(&mut rows[task.row_idx], "paths", pv, populated);
            Ok(())
        }
        Wkt::Wrapper => {
            let Some(col) = msg.field(1) else {
                return Err(Error::UnknownType);
            };
            let (val, pop) = decode_scalar(schema, col, node)?;
            push_field(&mut rows[task.row_idx], col, val, pop);
            Ok(())
        }
        Wkt::Any => {
            let JVal::Object(entries) = node else {
                return Err(Error::Malformed);
            };
            // With no type, there is nothing it could hold.
            if entries.is_empty() {
                return Ok(());
            }
            let url_idx = find_any_type(doc, entries)?;
            let JVal::String(url) = &doc.nodes[url_idx] else {
                return Err(Error::Malformed);
            };
            let Some(slash_after) = rsplit_slash(url.as_bytes()) else {
                return Err(Error::Malformed);
            };
            let (_, type_suffix) = url.as_bytes().split_at(slash_after);
            let Ok(target_name) = String::from_utf8(type_suffix.to_vec()) else {
                return Err(Error::Malformed);
            };
            let _ = message_id(schema, &target_name)?;
            if target_name.as_str() == "google.protobuf.Empty" && entries.len() != 1 {
                return Err(Error::Malformed);
            }
            let mut tv = Vec::new();
            tv.push(Value::Bytes(url.as_bytes().to_vec()));
            push_synthetic_field(&mut rows[task.row_idx], "type_url", tv, true);
            // The contents are not read, so they count as written.
            if entries.len() > 1 {
                let mut cv = Vec::new();
                cv.push(Value::Word(1));
                push_synthetic_field(&mut rows[task.row_idx], "value", cv, true);
            }
            Ok(())
        }
        Wkt::Value => {
            if let JVal::Number(raw) = node {
                if json_number_overflows_double(raw) {
                    return Err(Error::Malformed);
                }
            }
            let arm = value_arm_name(node);
            let mut v = Vec::new();
            match node {
                JVal::Array(items) => {
                    v.push(Value::Message(rows.len()));
                    rows.push(container_row("values", !items.is_empty()));
                }
                JVal::Object(entries) => {
                    v.push(Value::Message(rows.len()));
                    rows.push(container_row("fields", !entries.is_empty()));
                }
                _ => v.push(Value::Word(1)),
            }
            push_synthetic_text_field(&mut rows[task.row_idx], arm, v, true);
            Ok(())
        }
        Wkt::ListValue => match node {
            JVal::Array(items) => {
                push_container_field(&mut rows[task.row_idx], "values", !items.is_empty());
                Ok(())
            }
            _ => Err(Error::Malformed),
        },
        Wkt::Struct => match node {
            JVal::Object(entries) => {
                push_container_field(&mut rows[task.row_idx], "fields", !entries.is_empty());
                Ok(())
            }
            _ => Err(Error::Malformed),
        },
        Wkt::Ordinary => {
            let JVal::Object(entries) = node else {
                return Err(Error::Malformed);
            };
            decode_object_fields(
                schema,
                method,
                doc,
                rows,
                work,
                task.message_idx,
                task.row_idx,
                entries,
            )
        }
    }
}

pub(super) fn decode(schema: &Schema, method: &Method, bytes: &[u8]) -> Result<Message, Error> {
    let doc = match json::parse(bytes, false) {
        Ok(d) => d,
        Err(e) => return Err(map_json_error(e)),
    };
    let root_msg = message_id(schema, &method.input)?;
    let mut rows = Vec::new();
    rows.push(Row {
        fields: Vec::new(),
        unknown: false,
    });
    let mut work = Vec::new();
    work.push(Task {
        message_idx: root_msg,
        row_idx: 0,
        node_idx: doc.root,
    });

    let mut idx = 0;
    while idx < work.len() {
        let task = Task {
            message_idx: work[idx].message_idx,
            row_idx: work[idx].row_idx,
            node_idx: work[idx].node_idx,
        };
        decode_task(schema, method, &doc, &mut rows, &mut work, task)?;
        idx += 1;
    }

    Ok(Message { rows })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::Catalog;

    fn decode_edition(input: &[u8]) -> Result<Message, Error> {
        let api = Catalog::interpret(
            include_bytes!("../../tests/fixtures/edition.pb"),
            "wire.v1.WidgetService",
        )
        .unwrap();
        let get = api.method("wire.v1.WidgetService/GetWidget").unwrap();
        decode(&api.schema, get, input)
    }

    #[test]
    fn protojson_decodes_scalars_oneofs_and_rejects_duplicates() {
        let m = decode_edition(
            br#"{"name":"companies/A/teams/B/widgets/w1","open":2,"words":["18446744073709551615","1e2","1.0"]}"#,
        )
        .unwrap();
        let row = &m.rows[0];
        assert_eq!(
            row.string(&"name".into()).unwrap().as_bytes(),
            b"companies/A/teams/B/widgets/w1"
        );
        let words = &row.field(b"words").unwrap().values;
        assert_eq!(words.len(), 3);
        assert!(matches!(words[0], Value::Word(u64::MAX)));
        assert!(matches!(words[1], Value::Word(100)));
        assert!(matches!(words[2], Value::Word(1)));

        // Duplicate raw spelling rejected
        assert_eq!(
            decode_edition(br#"{"name":"a","name":"b"}"#).err(),
            Some(Error::Malformed)
        );
        // Conflicting oneof arms rejected
        assert_eq!(
            decode_edition(br#"{"selection":1,"alternate":{"label":"x"}}"#).err(),
            Some(Error::Malformed)
        );
        // Null element inside repeated rejected
        assert_eq!(
            decode_edition(br#"{"words":[null]}"#).err(),
            Some(Error::Malformed)
        );
        // Null repeated field is unset
        let empty = decode_edition(br#"{"words":null}"#).unwrap();
        assert!(empty.rows[0].field(b"words").is_none());
        // Quoted integer rejected for enum
        assert_eq!(
            decode_edition(br#"{"open":"2"}"#).err(),
            Some(Error::Malformed)
        );
        // Out-of-range uint64 rejected
        assert_eq!(
            decode_edition(br#"{"words":["18446744073709551616"]}"#).err(),
            Some(Error::Malformed)
        );
        // Negative value on unsigned rejected
        assert_eq!(
            decode_edition(br#"{"words":["-1"]}"#).err(),
            Some(Error::Malformed)
        );
    }

    #[test]
    fn protojson_timestamp_and_field_mask_rules() {
        assert_eq!(
            parse_timestamp(b"2026-12-15T00:00:00Z").unwrap(),
            (1797292800, 0)
        );
        assert_eq!(
            parse_timestamp(b"2026-12-15t00:00:00Z").err(),
            Some(Error::Malformed)
        );
        assert_eq!(
            parse_timestamp(b"2026-12-15T00:00:00z").err(),
            Some(Error::Malformed)
        );
        assert_eq!(
            parse_timestamp(b"2026-02-29T00:00:00Z").err(),
            Some(Error::Malformed)
        );
        assert!(parse_timestamp(b"2024-02-29T00:00:00Z").is_ok());

        let paths = parse_field_mask(b"displayName,nested.ownerId").unwrap();
        assert_eq!(
            paths,
            vec![b"display_name".to_vec(), b"nested.owner_id".to_vec()]
        );
        assert_eq!(parse_field_mask(b"BadName").err(), Some(Error::InvalidMask));
        assert_eq!(parse_field_mask(b"a..b").err(), Some(Error::InvalidMask));
    }
    #[test]
    fn double_overflow_threshold_is_exact() {
        assert!(!json_number_overflows_double(b"1e308"));
        assert!(!json_number_overflows_double(b"1.7976931348623158e308"));
        assert!(!json_number_overflows_double(b"1.7976931348623158079e308"));
        assert!(json_number_overflows_double(b"1.7976931348623159e308"));
        assert!(json_number_overflows_double(
            b"1.7976931348623158079372897140531e308"
        ));
        assert!(json_number_overflows_double(
            b"179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792"
        ));
        assert!(!json_number_overflows_double(b"0e999999"));
        assert!(!json_number_overflows_double(b"-1.5e308"));
    }

    #[test]
    fn a_long_exponent_keeps_its_value() {
        let number = |zeros: usize, exponent: &[u8]| {
            let mut raw = b"0.".to_vec();
            raw.resize(2 + zeros, b'0');
            raw.extend_from_slice(b"1e");
            raw.extend_from_slice(exponent);
            raw
        };
        // Ten to the 11_111_111 is no 64-bit integer, and no double.
        assert_eq!(
            parse_integer(&number(1_234_566, b"12345678"), 64, false),
            Err(Error::Malformed)
        );
        assert!(json_number_overflows_double(&number(999_999, b"9999999")));
        assert!(json_number_overflows_double(&number(
            4_000_000,
            b"99999999999"
        )));
        // A fraction as long as its exponent is one.
        assert_eq!(
            parse_integer(&number(1_234_566, b"1234567"), 64, false),
            Ok(1)
        );
        let mut tiny = b"1".to_vec();
        tiny.resize(1_000_001, b'0');
        tiny.extend_from_slice(b"e-10000000");
        assert!(!json_number_overflows_double(&tiny));
    }

    #[test]
    fn negative_zero_is_populated_as_in_the_binary_encoding() {
        let number = |raw: &[u8]| validate_float(&JVal::Number(raw.to_vec()));
        assert_eq!(number(b"-0.0"), Ok(true));
        assert_eq!(number(b"-0"), Ok(true));
        assert_eq!(number(b"0.0e7"), Ok(false));
        assert_eq!(validate_float(&JVal::String("-0".into())), Ok(true));
        assert_eq!(validate_float(&JVal::String("0".into())), Ok(false));
    }
}
