//! Raw JSON before interpretation under a protobuf schema (§4.4).
//! Preserve decimal spellings, member order and duplicate keys until
//! the field's type is known. Uses an explicit stack so neither parsing
//! nor dropping needs recursion.

pub(crate) mod scalar;

use alloc::string::String;
use alloc::vec::Vec;
/// Default ProtoJSON spelling of a field identifier. Only ASCII `_`
/// and the first lowercase letter after it participate in case mapping.
pub(crate) fn field_name(name: &str) -> String {
    let mut word = Vec::new();
    let mut upper = false;
    for &byte in name.as_bytes() {
        if byte == b'_' {
            upper = true;
        } else {
            if upper && matches!(byte, b'a'..=b'z') {
                word.push(byte - 32);
            } else {
                word.push(byte);
            }
            upper = false;
        }
    }
    match String::from_utf8(word) {
        Ok(word) => word,
        Err(_) => String::from(name),
    }
}

pub(crate) fn max_bytes() -> usize {
    4_194_304
}
pub(crate) fn max_depth() -> usize {
    64
}
pub(crate) fn max_members() -> usize {
    4096
}
pub(crate) fn max_array_items() -> usize {
    10_000
}

pub(crate) struct Document {
    pub nodes: Vec<Value>,
    pub root: usize,
}

pub(crate) enum Value {
    Null,
    Bool(bool),
    Number(Vec<u8>),
    String(String),
    Array(Vec<usize>),
    Object(Vec<(String, usize)>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Error {
    TooLarge,
    TooDeep,
    TooManyMembers,
    TooManyItems,
    InvalidUtf8,
    InvalidEscape,
    InvalidNumber,
    Syntax,
}

enum Container {
    Array(Vec<usize>),
    Object {
        members: Vec<(String, usize)>,
        key: Option<String>,
    },
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

fn skip_space(bytes: &[u8], mut at: usize) -> usize {
    while at < bytes.len() && is_space(bytes[at]) {
        at += 1;
    }
    at
}

fn hex_nibble(n: u8) -> u8 {
    if n < 10 { b'0' + n } else { b'a' + (n - 10) }
}

pub(crate) fn push_json_string(out: &mut Vec<u8>, text: &[u8]) {
    out.push(b'"');
    for &b in text {
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x0c => out.extend_from_slice(b"\\f"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\t' => out.extend_from_slice(b"\\t"),
            0..=31 => {
                out.extend_from_slice(b"\\u00");
                out.push(hex_nibble(b / 16));
                out.push(hex_nibble(b % 16));
            }
            _ => out.push(b),
        }
    }
    out.push(b'"');
}

fn hex_digit(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some((b - b'0') as u32),
        b'a'..=b'f' => Some((b - b'a' + 10) as u32),
        b'A'..=b'F' => Some((b - b'A' + 10) as u32),
        _ => None,
    }
}

fn hex4(bytes: &[u8], at: usize) -> Result<u32, Error> {
    if at + 4 > bytes.len() {
        return Err(Error::InvalidEscape);
    }
    let Some(a) = hex_digit(bytes[at]) else {
        return Err(Error::InvalidEscape);
    };
    let Some(b) = hex_digit(bytes[at + 1]) else {
        return Err(Error::InvalidEscape);
    };
    let Some(c) = hex_digit(bytes[at + 2]) else {
        return Err(Error::InvalidEscape);
    };
    let Some(d) = hex_digit(bytes[at + 3]) else {
        return Err(Error::InvalidEscape);
    };
    Ok(a * 4096 + b * 256 + c * 16 + d)
}

fn push_utf8(out: &mut Vec<u8>, code: u32) {
    if code < 0x80 {
        out.push(code as u8);
    } else if code < 0x800 {
        out.push((0xC0 + (code / 64)) as u8);
        out.push((0x80 + (code % 64)) as u8);
    } else if code < 0x1_0000 {
        out.push((0xE0 + (code / 4096)) as u8);
        out.push((0x80 + ((code / 64) % 64)) as u8);
        out.push((0x80 + (code % 64)) as u8);
    } else {
        out.push((0xF0 + (code / 262_144)) as u8);
        out.push((0x80 + ((code / 4096) % 64)) as u8);
        out.push((0x80 + ((code / 64) % 64)) as u8);
        out.push((0x80 + (code % 64)) as u8);
    }
}

fn parse_string(bytes: &[u8], start: usize) -> Result<(usize, String), Error> {
    if start >= bytes.len() || bytes[start] != b'"' {
        return Err(Error::Syntax);
    }
    let mut at = start + 1;
    let mut out = Vec::new();
    while at < bytes.len() {
        let b = bytes[at];
        if b == b'"' {
            let Ok(text) = String::from_utf8(out) else {
                return Err(Error::InvalidUtf8);
            };
            return Ok((at + 1, text));
        }
        if b < 0x20 {
            return Err(Error::Syntax);
        }
        if b != b'\\' {
            out.push(b);
            at += 1;
            continue;
        }
        at += 1;
        if at >= bytes.len() {
            return Err(Error::InvalidEscape);
        }
        let esc = bytes[at];
        at += 1;
        match esc {
            b'"' => out.push(b'"'),
            b'\\' => out.push(b'\\'),
            b'/' => out.push(b'/'),
            b'b' => out.push(0x08),
            b'f' => out.push(0x0C),
            b'n' => out.push(b'\n'),
            b'r' => out.push(b'\r'),
            b't' => out.push(b'\t'),
            b'u' => {
                let first = hex4(bytes, at)?;
                at += 4;
                if first >= 0xDC00 && first <= 0xDFFF {
                    return Err(Error::InvalidEscape);
                }
                if first >= 0xD800 && first <= 0xDBFF {
                    if at + 6 > bytes.len() || bytes[at] != b'\\' || bytes[at + 1] != b'u' {
                        return Err(Error::InvalidEscape);
                    }
                    let second = hex4(bytes, at + 2)?;
                    if second < 0xDC00 || second > 0xDFFF {
                        return Err(Error::InvalidEscape);
                    }
                    at += 6;
                    let code = 0x1_0000 + (first - 0xD800) * 1024 + (second - 0xDC00);
                    push_utf8(&mut out, code);
                } else {
                    push_utf8(&mut out, first);
                }
            }
            _ => return Err(Error::InvalidEscape),
        }
    }
    Err(Error::Syntax)
}

/// Scan a strict RFC 8259 JSON number starting at `start`.
pub(crate) fn scan_number(bytes: &[u8], start: usize) -> Result<usize, Error> {
    let mut at = start;
    if at < bytes.len() && bytes[at] == b'-' {
        at += 1;
    }
    if at >= bytes.len() {
        return Err(Error::InvalidNumber);
    }
    match bytes[at] {
        b'0' => {
            at += 1;
            if at < bytes.len() && bytes[at] >= b'0' && bytes[at] <= b'9' {
                return Err(Error::InvalidNumber);
            }
        }
        b'1'..=b'9' => {
            at += 1;
            while at < bytes.len() && bytes[at] >= b'0' && bytes[at] <= b'9' {
                at += 1;
            }
        }
        _ => return Err(Error::InvalidNumber),
    }
    if at < bytes.len() && bytes[at] == b'.' {
        at += 1;
        let frac_start = at;
        while at < bytes.len() && bytes[at] >= b'0' && bytes[at] <= b'9' {
            at += 1;
        }
        if at == frac_start {
            return Err(Error::InvalidNumber);
        }
    }
    if at < bytes.len() && matches!(bytes[at], b'e' | b'E') {
        at += 1;
        if at < bytes.len() && matches!(bytes[at], b'+' | b'-') {
            at += 1;
        }
        let exp_start = at;
        while at < bytes.len() && bytes[at] >= b'0' && bytes[at] <= b'9' {
            at += 1;
        }
        if at == exp_start {
            return Err(Error::InvalidNumber);
        }
    }
    Ok(at)
}

fn match_literal(bytes: &[u8], at: usize, lit: &[u8]) -> bool {
    if at + lit.len() > bytes.len() {
        return false;
    }
    let mut i = 0;
    while i < lit.len() {
        if bytes[at + i] != lit[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn attach(stack: &mut Vec<Container>, node: usize) -> Result<Option<usize>, Error> {
    let Some(parent) = stack.pop() else {
        return Ok(Some(node));
    };
    let updated = match parent {
        Container::Array(mut items) => {
            items.push(node);
            Container::Array(items)
        }
        Container::Object { mut members, key } => {
            let Some(name) = key else {
                return Err(Error::Syntax);
            };
            members.push((name, node));
            Container::Object { members, key: None }
        }
    };
    stack.push(updated);
    Ok(None)
}

/// Parse one UTF-8 JSON document with physical byte, depth, member and
/// array-item limits enforced before schema interpretation.
pub(crate) fn parse(bytes: &[u8], response: bool) -> Result<Document, Error> {
    if bytes.len() > max_bytes() {
        return Err(Error::TooLarge);
    }
    if let Err(_) = core::str::from_utf8(bytes) {
        return Err(Error::InvalidUtf8);
    }
    let array_limit = if response {
        max_bytes()
    } else {
        max_array_items()
    };
    let mut nodes: Vec<Value> = Vec::new();
    let mut stack: Vec<Container> = Vec::new();
    let mut at = skip_space(bytes, 0);
    let mut expect_value = true;
    let mut root: Option<usize> = None;

    while at <= bytes.len() {
        if expect_value {
            if at >= bytes.len() {
                return Err(Error::Syntax);
            }
            let b = bytes[at];
            if b == b'{' {
                if stack.len() >= max_depth() {
                    return Err(Error::TooDeep);
                }
                at = skip_space(bytes, at + 1);
                if at < bytes.len() && bytes[at] == b'}' {
                    at += 1;
                    let idx = nodes.len();
                    nodes.push(Value::Object(Vec::new()));
                    root = attach(&mut stack, idx)?;
                    expect_value = false;
                } else {
                    if at >= bytes.len() || bytes[at] != b'"' {
                        return Err(Error::Syntax);
                    }
                    let (next, key) = parse_string(bytes, at)?;
                    at = skip_space(bytes, next);
                    if at >= bytes.len() || bytes[at] != b':' {
                        return Err(Error::Syntax);
                    }
                    at = skip_space(bytes, at + 1);
                    stack.push(Container::Object {
                        members: Vec::new(),
                        key: Some(key),
                    });
                }
            } else if b == b'[' {
                if stack.len() >= max_depth() {
                    return Err(Error::TooDeep);
                }
                at = skip_space(bytes, at + 1);
                if at < bytes.len() && bytes[at] == b']' {
                    at += 1;
                    let idx = nodes.len();
                    nodes.push(Value::Array(Vec::new()));
                    root = attach(&mut stack, idx)?;
                    expect_value = false;
                } else {
                    if array_limit == 0 {
                        return Err(Error::TooManyItems);
                    }
                    stack.push(Container::Array(Vec::new()));
                }
            } else {
                let value = if b == b'"' {
                    let (next, text) = parse_string(bytes, at)?;
                    at = next;
                    Value::String(text)
                } else if match_literal(bytes, at, b"null") {
                    at += 4;
                    Value::Null
                } else if match_literal(bytes, at, b"true") {
                    at += 4;
                    Value::Bool(true)
                } else if match_literal(bytes, at, b"false") {
                    at += 5;
                    Value::Bool(false)
                } else {
                    let end = scan_number(bytes, at)?;
                    let (_, tail) = bytes.split_at(at);
                    let (raw, _) = tail.split_at(end - at);
                    at = end;
                    Value::Number(raw.to_vec())
                };
                let idx = nodes.len();
                nodes.push(value);
                root = attach(&mut stack, idx)?;
                expect_value = false;
            }
        } else {
            at = skip_space(bytes, at);
            let Some(top) = stack.pop() else {
                if at != bytes.len() {
                    return Err(Error::Syntax);
                }
                let Some(r) = root else {
                    return Err(Error::Syntax);
                };
                return Ok(Document { nodes, root: r });
            };
            if at >= bytes.len() {
                return Err(Error::Syntax);
            }
            let b = bytes[at];
            match top {
                Container::Array(items) => {
                    if b == b']' {
                        at += 1;
                        let idx = nodes.len();
                        nodes.push(Value::Array(items));
                        root = attach(&mut stack, idx)?;
                    } else if b == b',' {
                        if items.len() >= array_limit {
                            return Err(Error::TooManyItems);
                        }
                        at = skip_space(bytes, at + 1);
                        stack.push(Container::Array(items));
                        expect_value = true;
                    } else {
                        return Err(Error::Syntax);
                    }
                }
                Container::Object { members, key: _ } => {
                    if b == b'}' {
                        at += 1;
                        let idx = nodes.len();
                        nodes.push(Value::Object(members));
                        root = attach(&mut stack, idx)?;
                    } else if b == b',' {
                        if members.len() >= max_members() {
                            return Err(Error::TooManyMembers);
                        }
                        at = skip_space(bytes, at + 1);
                        if at >= bytes.len() || bytes[at] != b'"' {
                            return Err(Error::Syntax);
                        }
                        let (next, next_key) = parse_string(bytes, at)?;
                        at = skip_space(bytes, next);
                        if at >= bytes.len() || bytes[at] != b':' {
                            return Err(Error::Syntax);
                        }
                        at = skip_space(bytes, at + 1);
                        stack.push(Container::Object {
                            members,
                            key: Some(next_key),
                        });
                        expect_value = true;
                    } else {
                        return Err(Error::Syntax);
                    }
                }
            }
        }
    }
    Err(Error::Syntax)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_escapes_surrogates_and_numbers() {
        let doc = parse(
            br#"{"s":"a\n\t\"\\\/\u0041\uD83D\uDE00","n":-12.34e+5,"b":true,"z":null,"a":[1,2]}"#,
            false,
        )
        .unwrap();
        let Value::Object(members) = &doc.nodes[doc.root] else {
            panic!("expected root object");
        };
        assert_eq!(members.len(), 5);
        let Value::String(s) = &doc.nodes[members[0].1] else {
            panic!("expected string");
        };
        assert_eq!(s.as_bytes(), "a\n\t\"\\/A😀".as_bytes());
        let Value::Number(n) = &doc.nodes[members[1].1] else {
            panic!("expected number");
        };
        assert_eq!(n, b"-12.34e+5");
    }

    #[test]
    fn rejects_invalid_escapes_surrogates_and_numbers() {
        for bad in [
            &b"\"\\uD800\""[..],
            &b"\"\\uDC00\""[..],
            &b"\"\\uD800a\""[..],
            &b"\"\\uD800\\u0041\""[..],
            &b"\"\\x41\""[..],
            &b"\"\n\""[..],
            &b"01"[..],
            &b"1."[..],
            &b"1e"[..],
            &b"1e+"[..],
            &b".5"[..],
            &b"+1"[..],
            &b"{\"a\":1,}"[..],
            &b"[1,]"[..],
            &b"true false"[..],
        ] {
            assert!(parse(bad, false).is_err(), "expected error for {:?}", bad);
        }
        assert_eq!(
            parse(&[b'"', 0xff, b'"'], false).err(),
            Some(Error::InvalidUtf8)
        );
    }

    #[test]
    fn enforces_depth_member_and_byte_limits() {
        let ok_depth = format!("{}{}", "[".repeat(64), "]".repeat(64));
        assert!(parse(ok_depth.as_bytes(), false).is_ok());
        let bad_depth = format!("{}{}", "[".repeat(65), "]".repeat(65));
        assert_eq!(
            parse(bad_depth.as_bytes(), false).err(),
            Some(Error::TooDeep)
        );

        let mut ok_obj = String::from("{");
        for i in 0..4096 {
            if i > 0 {
                ok_obj.push(',');
            }
            ok_obj.push_str(&format!("\"k{}\":0", i));
        }
        ok_obj.push('}');
        assert!(parse(ok_obj.as_bytes(), false).is_ok());

        let mut bad_obj = String::from("{");
        for i in 0..4097 {
            if i > 0 {
                bad_obj.push(',');
            }
            bad_obj.push_str(&format!("\"k{}\":0", i));
        }
        bad_obj.push('}');
        assert_eq!(
            parse(bad_obj.as_bytes(), false).err(),
            Some(Error::TooManyMembers)
        );

        let big = vec![b' '; max_bytes() + 1];
        assert_eq!(parse(&big, false).err(), Some(Error::TooLarge));
    }
}
