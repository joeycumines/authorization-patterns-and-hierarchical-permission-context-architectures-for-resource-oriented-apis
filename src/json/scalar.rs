//! Shared ProtoJSON integer and time grammar. No catalog or RPC dependencies.
use crate::json;
use crate::wire::DecodeError as Error;
use alloc::vec::Vec;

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
pub(crate) fn max_exponent() -> i64 {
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

pub(crate) fn parse_duration(raw: &[u8]) -> Result<(i64, i64), Error> {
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
