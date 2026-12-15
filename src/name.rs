//! Service-relative names (§3.4). Never decode escapes or normalize Unicode here.

pub(crate) fn equal(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    for &byte in left {
        if byte != right[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// An exact UTF-8 spelling from a descriptor, message or policy.
#[derive(Clone)]
pub struct Text(Vec<u8>);

impl Text {
    pub fn parse(bytes: &[u8]) -> Result<Self, NameError> {
        if !valid_utf8(bytes) {
            return Err(NameError::InvalidUtf8);
        }
        Ok(Self(bytes.to_vec()))
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn is(&self, bytes: &[u8]) -> bool {
        equal(&self.0, bytes)
    }

    pub(crate) fn qualified(&self, member: &Text) -> Text {
        if self.is_empty() {
            return member.clone();
        }
        self.join(".", member)
    }

    pub(crate) fn join(&self, separator: &str, member: &Text) -> Text {
        let mut bytes = self.0.clone();
        bytes.extend_from_slice(separator.as_bytes());
        bytes.extend_from_slice(member.as_bytes());
        Text(bytes)
    }

    pub(crate) fn parts(&self) -> Vec<Text> {
        let mut parts = Vec::new();
        let mut part = Vec::new();
        for &byte in self.as_bytes() {
            if byte == b'/' {
                parts.push(Text(part));
                part = Vec::new();
            } else {
                part.push(byte);
            }
        }
        parts.push(Text(part));
        parts
    }

    pub(crate) fn title(&self) -> Text {
        let mut bytes = Vec::new();
        for &byte in self.as_bytes() {
            if bytes.is_empty() && byte >= b'a' && byte <= b'z' {
                bytes.push(byte - 32);
            } else {
                bytes.push(byte);
            }
        }
        Text(bytes)
    }

    // A denial can echo a malformed client spelling. Keep it on one line
    // and never truncate in the middle of a UTF-8 scalar.
    pub(crate) fn diagnostic(&self) -> Text {
        let mut out = Vec::new();
        for &b in self.as_bytes() {
            if out.len() >= 65_536 && (b < 128 || b >= 192) {
                break;
            }
            match b {
                b'\n' => out.extend_from_slice(b"\\n"),
                b'\r' => out.extend_from_slice(b"\\r"),
                b'\'' => out.extend_from_slice(b"\\'"),
                b'\\' => out.extend_from_slice(b"\\\\"),
                0..=31 | 127 => out.push(b'?'),
                _ => out.push(b),
            }
        }
        Text(out)
    }

    pub(crate) fn without_leading_dot(&self) -> Text {
        if !self.is_empty() && self.0[0] == b'.' {
            let (_, name) = self.as_bytes().split_at(1);
            Text(name.to_vec())
        } else {
            self.clone()
        }
    }

    /// Default ProtoJSON spelling of a descriptor field identifier.
    pub(crate) fn json_name(&self) -> Text {
        let mut word = Vec::new();
        let mut upper = false;
        for &byte in self.as_bytes() {
            if byte == b'_' {
                upper = true;
            } else {
                if upper && byte >= b'a' && byte <= b'z' {
                    word.push(byte - 32);
                } else {
                    word.push(byte);
                }
                upper = false;
            }
        }
        Text(word)
    }
}

impl From<&str> for Text {
    fn from(value: &str) -> Self {
        Self(value.as_bytes().to_vec())
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        equal(&self.0, &other.0)
    }
}

impl Eq for Text {}

/// A canonical path in a single service. Only `root` can construct the
/// synthetic root: the empty string is not a resource name.
#[derive(Clone)]
pub struct Name {
    segments: Vec<Text>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameError {
    TooLong,
    TooManySegments,
    InvalidUtf8,
    InvalidSegment,
}

pub(crate) fn valid_segment(segment: &[u8]) -> bool {
    match segment.len() {
        0 => return false,
        1 if matches!(segment[0], b'.' | b'-') => return false,
        2 if segment[0] == b'.' && segment[1] == b'.' => return false,
        _ => {}
    }
    for &byte in segment {
        if matches!(byte, b'%' | b'/' | b'\\') {
            return false;
        }
    }
    true
}

// UTF-8 lead bytes constrain the next byte, excluding overlong encodings,
// surrogates, and code points above U+10FFFF. Later continuations are 80..BF.
pub(crate) fn valid_utf8(bytes: &[u8]) -> bool {
    let mut remaining = 0u8;
    let mut low = 0x80;
    let mut high = 0xbf;
    for &byte in bytes {
        if remaining != 0 {
            if byte < low || byte > high {
                return false;
            }
            remaining -= 1;
            low = 0x80;
            high = 0xbf;
        } else {
            remaining = match byte {
                0..=0x7f => 0,
                0xc2..=0xdf => 1,
                0xe0..=0xef => {
                    if byte == 0xe0 {
                        low = 0xa0;
                    } else if byte == 0xed {
                        high = 0x9f;
                    }
                    2
                }
                0xf0..=0xf4 => {
                    if byte == 0xf0 {
                        low = 0x90;
                    } else if byte == 0xf4 {
                        high = 0x8f;
                    }
                    3
                }
                _ => return false,
            };
        }
    }
    remaining == 0
}

impl Name {
    pub fn root() -> Self {
        Self {
            segments: Vec::new(),
        }
    }

    pub fn parse(bytes: &[u8]) -> Result<Self, NameError> {
        if bytes.len() > 65_536 {
            return Err(NameError::TooLong);
        }
        if !valid_utf8(bytes) {
            return Err(NameError::InvalidUtf8);
        }
        let mut segments = Vec::new();
        let mut current = Vec::new();
        for &byte in bytes {
            if byte == b'/' {
                if !valid_segment(&current) {
                    return Err(NameError::InvalidSegment);
                }
                if segments.len() == 255 {
                    return Err(NameError::TooManySegments);
                }
                segments.push(Text(current));
                current = Vec::new();
            } else {
                current.push(byte);
            }
        }
        if !valid_segment(&current) {
            return Err(NameError::InvalidSegment);
        }
        segments.push(Text(current));
        Ok(Self { segments })
    }

    pub fn segments(&self) -> &[Text] {
        &self.segments
    }

    pub fn is_root(&self) -> bool {
        self.segments.is_empty()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for part in self.segments() {
            if !bytes.is_empty() {
                bytes.push(b'/');
            }
            bytes.extend_from_slice(part.as_bytes());
        }
        bytes
    }

    pub(crate) fn prefix(&self, len: usize) -> Name {
        let mut segments = Vec::new();
        for part in self.segments() {
            if segments.len() == len {
                break;
            }
            segments.push(part.clone());
        }
        Name { segments }
    }

    /// Called only for a name that matched a declared resource pattern.
    pub(crate) fn parent(&self) -> Name {
        let n = self.segments.len();
        if n == 0 {
            return Name::root();
        }
        let suffix = if n % 2 == 0 { 2 } else { 1 };
        self.prefix(n - suffix)
    }

    /// True for the same name or a descendant, never for a sibling ID prefix.
    pub fn covers(&self, target: &Name) -> bool {
        if self.segments.len() > target.segments.len() {
            return false;
        }
        let mut i = 0;
        for segment in self.segments() {
            if *segment != target.segments[i] {
                return false;
            }
            i += 1;
        }
        true
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.segments.len() == other.segments.len() && self.covers(other)
    }
}

impl Eq for Name {}
