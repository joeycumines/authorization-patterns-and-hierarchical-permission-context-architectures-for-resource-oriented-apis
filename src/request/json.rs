//! Schema-driven ProtoJSON decoder feeding `request::Message` (§§4.1, 4.4).
//! Uses an explicit work stack so neither parsing nor dropping needs recursion.

use super::{DecodeError as Error, Field, Message, Method, Row, Schema, Text, Value};
use crate::descriptor::schema::Column;
use crate::json::{self, Value as JVal};

fn map_json_error(err: json::Error) -> Error {
    match err {
        json::Error::TooLarge => Error::TooLarge,
        json::Error::TooManyItems => Error::TooManyItems,
        json::Error::InvalidUtf8 => Error::InvalidUtf8,
        _ => Error::Malformed,
    }
}

fn message_id(schema: &Schema, name: &Text) -> Result<usize, Error> {
    let mut i = 0;
    while i < schema.messages.len() {
        if schema.messages[i].name == *name {
            return Ok(i);
        }
        i += 1;
    }
    Err(Error::UnknownType)
}

fn parse_u64_digits(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut acc = 0_u64;
    for &b in bytes {
        if b < b'0' || b > b'9' {
            return None;
        }
        let d = (b - b'0') as u64;
        if acc > (u64::MAX - d) / 10 {
            return None;
        }
        acc = acc * 10 + d;
    }
    Some(acc)
}

fn collect_digits(raw: &[u8], mut at: usize, digits: &mut Vec<u8>) -> usize {
    while at < raw.len() && raw[at] >= b'0' && raw[at] <= b'9' {
        digits.push(raw[at]);
        at += 1;
    }
    at
}

/// An exponent this large outweighs every digit a 4 MiB document can hold, so
/// its exact value no longer matters.
fn max_exponent() -> i64 {
    10_000_000
}

fn scan_exponent(raw: &[u8], mut at: usize) -> i64 {
    let mut e_acc = 0_i64;
    while at < raw.len() && raw[at] >= b'0' && raw[at] <= b'9' {
        let d = (raw[at] - b'0') as i64;
        if e_acc < max_exponent() {
            e_acc = e_acc * 10 + d;
        }
        at += 1;
    }
    e_acc
}

fn trim_leading_zeros(digits: &[u8]) -> usize {
    let mut first = 0;
    while first < digits.len() && digits[first] == b'0' {
        first += 1;
    }
    first
}

fn trim_trailing_zeros(digits: &[u8], first: usize) -> usize {
    let mut last = digits.len();
    while last > first && digits[last - 1] == b'0' {
        last -= 1;
    }
    last
}

fn parse_magnitude(digits: &[u8], first: usize, last: usize) -> Result<u64, Error> {
    let mut mag = 0_u64;
    let mut i = first;
    while i < last {
        let d = (digits[i] - b'0') as u64;
        if mag > (u64::MAX - d) / 10 {
            return Err(Error::Malformed);
        }
        mag = mag * 10 + d;
        i += 1;
    }
    Ok(mag)
}

fn scale_magnitude(mut mag: u64, scale: usize) -> Result<u64, Error> {
    let mut s = 0;
    while s < scale {
        if mag > u64::MAX / 10 {
            return Err(Error::Malformed);
        }
        mag *= 10;
        s += 1;
    }
    Ok(mag)
}

/// Parse an exact JSON decimal (number token or quoted string) into a signed
/// or unsigned 32/64-bit integer stored in its two's-complement `u64` word.
pub(crate) fn parse_integer(raw: &[u8], width: u8, unsigned: bool) -> Result<u64, Error> {
    let Ok(end) = json::scan_number(raw, 0) else {
        return Err(Error::Malformed);
    };
    if end != raw.len() {
        return Err(Error::Malformed);
    }
    let mut at = 0;
    let negative = if raw[at] == b'-' {
        at += 1;
        true
    } else {
        false
    };
    let mut digits = Vec::new();
    at = collect_digits(raw, at, &mut digits);
    let mut frac_len = 0_i64;
    if at < raw.len() && raw[at] == b'.' {
        at += 1;
        let before = digits.len();
        at = collect_digits(raw, at, &mut digits);
        frac_len = (digits.len() - before) as i64;
    }
    let mut exp = 0_i64;
    if at < raw.len() && matches!(raw[at], b'e' | b'E') {
        at += 1;
        let exp_neg = if at < raw.len() && raw[at] == b'-' {
            at += 1;
            true
        } else {
            if at < raw.len() && raw[at] == b'+' {
                at += 1;
            }
            false
        };
        let e_acc = scan_exponent(raw, at);
        exp = if exp_neg { 0 - e_acc } else { e_acc };
    }
    let first = trim_leading_zeros(&digits);
    if first == digits.len() {
        return Ok(0);
    }
    let last = trim_trailing_zeros(&digits, first);
    let trailing_zeros = (digits.len() - last) as i64;
    let scale = exp - frac_len + trailing_zeros;
    let sig_len = (last - first) as i64;
    if scale < 0 || sig_len + scale > 20 {
        return Err(Error::Malformed);
    }
    let mag = parse_magnitude(&digits, first, last)?;
    let mag = scale_magnitude(mag, scale as usize)?;
    if unsigned {
        if negative {
            return Err(Error::Malformed);
        }
        if width == 32 && mag > u32::MAX as u64 {
            return Err(Error::Malformed);
        }
        Ok(mag)
    } else if width == 32 {
        if negative {
            if mag > 2_147_483_648 {
                return Err(Error::Malformed);
            }
            let signed = if mag == 0 {
                0
            } else {
                ((u64::MAX - mag) + 1) as u32 as u64
            };
            Ok(signed)
        } else {
            if mag > 2_147_483_647 {
                return Err(Error::Malformed);
            }
            Ok(mag)
        }
    } else if negative {
        if mag > 9_223_372_036_854_775_808 {
            return Err(Error::Malformed);
        }
        if mag == 0 {
            Ok(0)
        } else {
            Ok((u64::MAX - mag) + 1)
        }
    } else {
        if mag > 9_223_372_036_854_775_807 {
            return Err(Error::Malformed);
        }
        Ok(mag)
    }
}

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
            if s.is(b"NaN") || s.is(b"Infinity") || s.is(b"-Infinity") {
                return Ok(true);
            }
            let Ok(end) = json::scan_number(s.as_bytes(), 0) else {
                return Err(Error::Malformed);
            };
            if end != s.as_bytes().len() || json_number_overflows_double(s.as_bytes()) {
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

fn parse_digits_i64(bytes: &[u8]) -> Option<i64> {
    let Some(n) = parse_u64_digits(bytes) else {
        return None;
    };
    if n > 9_223_372_036_854_775_807 {
        return None;
    }
    Some(n as i64)
}

fn parse_nanos(bytes: &[u8]) -> Option<i64> {
    if bytes.is_empty() || bytes.len() > 9 {
        return None;
    }
    let Some(mut v) = parse_digits_i64(bytes) else {
        return None;
    };
    let mut k = bytes.len();
    while k < 9 {
        v *= 10;
        k += 1;
    }
    Some(v)
}

fn days_before_year(year: i64) -> i64 {
    let n = year - 1;
    n * 365 + n / 4 - n / 100 + n / 400
}

fn parse_slice_i64(raw: &[u8], start: usize, len: usize) -> Result<i64, Error> {
    let (_, tail) = raw.split_at(start);
    let (seg, _) = tail.split_at(len);
    match parse_digits_i64(seg) {
        Some(v) => Ok(v),
        None => Err(Error::Malformed),
    }
}

fn parse_fraction(raw: &[u8], start: usize) -> Result<(usize, i64), Error> {
    let mut pos = start;
    while pos < raw.len() && raw[pos] >= b'0' && raw[pos] <= b'9' {
        pos += 1;
    }
    let (p_pre, _) = raw.split_at(pos);
    let (_, frac) = p_pre.split_at(start);
    let Some(v) = parse_nanos(frac) else {
        return Err(Error::Malformed);
    };
    Ok((pos, v))
}

fn parse_zone(zone: &[u8]) -> Result<i64, Error> {
    if zone.len() == 1 && zone[0] == b'Z' {
        return Ok(0);
    }
    if zone.len() == 6 && matches!(zone[0], b'+' | b'-') && zone[3] == b':' {
        let oh = parse_slice_i64(zone, 1, 2)?;
        let om = parse_slice_i64(zone, 4, 2)?;
        if oh > 23 || om > 59 {
            return Err(Error::Malformed);
        }
        let total = oh * 3600 + om * 60;
        return Ok(if zone[0] == b'-' { 0 - total } else { total });
    }
    Err(Error::Malformed)
}

fn sum_month_days(month: i64, feb: i64) -> i64 {
    let mut month_days = 0_i64;
    let mut m: usize = 1;
    let limit = month as usize;
    while m < limit {
        month_days += match m {
            1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
            4 | 6 | 9 | 11 => 30,
            _ => feb,
        };
        m += 1;
    }
    month_days
}

/// Seconds since the epoch and nanoseconds of an RFC 3339 timestamp.
pub(crate) fn parse_timestamp(raw: &[u8]) -> Result<(i64, i64), Error> {
    if raw.len() < 20
        || raw[4] != b'-'
        || raw[7] != b'-'
        || raw[10] != b'T'
        || raw[13] != b':'
        || raw[16] != b':'
    {
        return Err(Error::Malformed);
    }
    let year = parse_slice_i64(raw, 0, 4)?;
    let month = parse_slice_i64(raw, 5, 2)?;
    let day = parse_slice_i64(raw, 8, 2)?;
    let hour = parse_slice_i64(raw, 11, 2)?;
    let minute = parse_slice_i64(raw, 14, 2)?;
    let second = parse_slice_i64(raw, 17, 2)?;
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let feb = if leap { 29 } else { 28 };
    let max_day = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => feb,
        _ => return Err(Error::Malformed),
    };
    if year == 0 || day < 1 || day > max_day || hour > 23 || minute > 59 || second > 59 {
        return Err(Error::Malformed);
    }
    let (pos, ns) = if raw[19] == b'.' {
        parse_fraction(raw, 20)?
    } else {
        (19, 0)
    };
    let (_, zone) = raw.split_at(pos);
    let offset = parse_zone(zone)?;
    let month_days = sum_month_days(month, feb);
    let days = days_before_year(year) - days_before_year(1970) + month_days + day - 1;
    let seconds = days * 86_400 + hour * 3600 + minute * 60 + second - offset;
    if seconds < -62_135_596_800 || seconds > 253_402_300_799 {
        return Err(Error::Malformed);
    }
    Ok((seconds, ns))
}

fn find_dot(bytes: &[u8]) -> usize {
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'.' {
            return i;
        }
        i += 1;
    }
    bytes.len()
}

fn parse_duration_frac(tail: &[u8]) -> Result<i64, Error> {
    if tail.is_empty() {
        return Ok(0);
    }
    let (_, frac) = tail.split_at(1);
    match parse_nanos(frac) {
        Some(n) => Ok(n),
        None => Err(Error::Malformed),
    }
}

fn parse_duration(raw: &[u8]) -> Result<(i64, i64), Error> {
    if raw.len() < 2 || raw[raw.len() - 1] != b's' {
        return Err(Error::Malformed);
    }
    let neg = raw[0] == b'-';
    let start = if neg { 1 } else { 0 };
    let (body, _) = raw.split_at(raw.len() - 1);
    let (_, rest) = body.split_at(start);
    let dot = find_dot(rest);
    let (sec_bytes, tail) = rest.split_at(dot);
    let ns = parse_duration_frac(tail)?;
    if sec_bytes.len() > 12 {
        return Err(Error::Malformed);
    }
    let Some(secs) = parse_digits_i64(sec_bytes) else {
        return Err(Error::Malformed);
    };
    if secs > 315_576_000_000 {
        return Err(Error::Malformed);
    }
    if neg {
        Ok((0 - secs, 0 - ns))
    } else {
        Ok((secs, ns))
    }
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

fn resolve_column(fields: &[Column], spelling: &Text) -> Result<usize, Error> {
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

fn contains_u32(list: &[u32], val: u32) -> bool {
    for &x in list {
        if x == val {
            return true;
        }
    }
    false
}

fn contains_text(list: &[Text], val: &Text) -> bool {
    for x in list {
        if *x == *val {
            return true;
        }
    }
    false
}

fn is_null_present(column: &Column) -> bool {
    if let Some(name) = &column.type_name {
        name.is(b"google.protobuf.NullValue") || name.is(b"google.protobuf.Value")
    } else {
        false
    }
}

fn is_wrapper(name: &Text) -> bool {
    name.is(b"google.protobuf.DoubleValue")
        || name.is(b"google.protobuf.FloatValue")
        || name.is(b"google.protobuf.Int64Value")
        || name.is(b"google.protobuf.UInt64Value")
        || name.is(b"google.protobuf.Int32Value")
        || name.is(b"google.protobuf.UInt32Value")
        || name.is(b"google.protobuf.BoolValue")
        || name.is(b"google.protobuf.StringValue")
        || name.is(b"google.protobuf.BytesValue")
}

fn enum_by_name(values: &[(Text, i32)], name: &Text) -> Option<i32> {
    for (entry_name, entry_val) in values.iter() {
        if *entry_name == *name {
            return Some(*entry_val);
        }
    }
    None
}

fn enum_has_value(values: &[(Text, i32)], n: i32) -> bool {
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
            if type_name.is(b"google.protobuf.NullValue") {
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
        name: Text::from(name),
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
    map_entries: &[(Text, usize)],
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
            8 => {
                if k_text.is(b"true") {
                    Value::Word(1)
                } else if k_text.is(b"false") {
                    Value::Word(0)
                } else {
                    return Err(Error::Malformed);
                }
            }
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

fn find_any_type(doc: &json::Document, entries: &[(Text, usize)]) -> Result<usize, Error> {
    let mut type_url: Option<usize> = None;
    let mut i = 0;
    while i < entries.len() {
        if entries[i].0.is(b"@type") {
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

fn decode_object_fields(
    schema: &Schema,
    method: &Method,
    doc: &json::Document,
    rows: &mut Vec<Row>,
    work: &mut Vec<Task>,
    message_idx: usize,
    row_idx: usize,
    entries: &[(Text, usize)],
) -> Result<(), Error> {
    let msg = &schema.messages[message_idx];
    let mut seen_fields: Vec<u32> = Vec::new();
    let mut seen_oneofs: Vec<Text> = Vec::new();
    for (spelling, val_idx) in entries.iter() {
        let col_idx = resolve_column(&msg.fields, spelling)?;
        let col = &msg.fields[col_idx];
        if contains_u32(&seen_fields, col.number) {
            return Err(Error::Malformed);
        }
        seen_fields.push(col.number);
        let val = &doc.nodes[*val_idx];
        if matches!(val, JVal::Null) && (col.repeated || !is_null_present(col)) {
            continue;
        }
        if let Some(oneof) = &col.real_oneof {
            if contains_text(&seen_oneofs, oneof) {
                return Err(Error::Malformed);
            }
            seen_oneofs.push(oneof.clone());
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

fn value_arm_name(node: &JVal) -> Text {
    match node {
        JVal::Null => Text::from("null_value"),
        JVal::Bool(_) => Text::from("bool_value"),
        JVal::Number(_) => Text::from("number_value"),
        JVal::String(_) => Text::from("string_value"),
        JVal::Array(_) => Text::from("list_value"),
        JVal::Object(_) => Text::from("struct_value"),
    }
}

fn push_synthetic_text_field(row: &mut Row, name: Text, values: Vec<Value>, populated: bool) {
    let count = values.len();
    row.fields.push(Field {
        name,
        values,
        populated,
        oneof: None,
        occurrences: count,
    });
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

fn classify_wkt(name: &Text) -> Wkt {
    if name.is(b"google.protobuf.Timestamp") {
        Wkt::Timestamp
    } else if name.is(b"google.protobuf.Duration") {
        Wkt::Duration
    } else if name.is(b"google.protobuf.FieldMask") {
        Wkt::FieldMask
    } else if is_wrapper(name) {
        Wkt::Wrapper
    } else if name.is(b"google.protobuf.Any") {
        Wkt::Any
    } else if name.is(b"google.protobuf.Value") {
        Wkt::Value
    } else if name.is(b"google.protobuf.ListValue") {
        Wkt::ListValue
    } else if name.is(b"google.protobuf.Struct") {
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
            let url_idx = find_any_type(doc, entries)?;
            let JVal::String(url) = &doc.nodes[url_idx] else {
                return Err(Error::Malformed);
            };
            let Some(slash_after) = rsplit_slash(url.as_bytes()) else {
                return Err(Error::Malformed);
            };
            let (_, type_suffix) = url.as_bytes().split_at(slash_after);
            let Ok(target_name) = Text::parse(type_suffix) else {
                return Err(Error::Malformed);
            };
            let _ = message_id(schema, &target_name)?;
            if target_name.is(b"google.protobuf.Empty") && entries.len() != 1 {
                return Err(Error::Malformed);
            }
            let mut tv = Vec::new();
            tv.push(Value::Bytes(url.as_bytes().to_vec()));
            push_synthetic_field(&mut rows[task.row_idx], "type_url", tv, true);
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
            v.push(Value::Word(1));
            push_synthetic_text_field(&mut rows[task.row_idx], arm, v, true);
            Ok(())
        }
        Wkt::ListValue => match node {
            JVal::Array(_) => Ok(()),
            _ => Err(Error::Malformed),
        },
        Wkt::Struct => match node {
            JVal::Object(_) => Ok(()),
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
