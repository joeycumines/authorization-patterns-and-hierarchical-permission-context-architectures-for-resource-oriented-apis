//! Service-relative names (§3.4). Never decode escapes or normalize Unicode here.

use alloc::{string::String, vec::Vec};
use core::{fmt, str::FromStr};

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

/// A relative path in one logical API. No segment is empty or a wildcard.
///
/// Use [`Name::root`] for the tagged service root. Its display spelling is
/// empty, but an empty field on the wire never parses as the root.
///
/// ```
/// use authz::Name;
/// let team: Name = "companies/A/teams/B".parse()?;
/// assert!(team.covers(&Name::parse("companies/A/teams/B/widgets/w1")?));
/// assert!(!team.covers(&Name::parse("companies/A/teams/B2")?));
/// # Ok::<(), authz::NameError>(())
/// ```
#[derive(Clone)]
pub struct Name {
    // Keep both views: comparisons traverse segments, while serialization
    // and diagnostic disclosure need the original, unnormalized spelling.
    path: String,
    segments: Vec<String>,
}

/// Failure to read a service-relative path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum NameError {
    /// The spelling exceeds 65,536 bytes.
    TooLong,
    /// The path has more than 256 segments.
    TooManySegments,
    /// A byte input is not UTF-8.
    InvalidUtf8,
    /// An empty segment, `.`, `..`, `-`, percent sign or backslash.
    InvalidSegment,
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::TooLong => "name exceeds 65536 bytes",
            Self::TooManySegments => "name exceeds 256 segments",
            Self::InvalidUtf8 => "name is not UTF-8",
            Self::InvalidSegment => "name contains an empty or reserved segment",
        })
    }
}

impl core::error::Error for NameError {}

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

// Preserve empty segments, including a trailing one. The offsets on either
// side of an ASCII slash are always UTF-8 boundaries.
pub(crate) fn parts(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut at = 0;
    for &byte in s.as_bytes() {
        if byte == b'/' {
            let (_, suffix) = s.split_at(start);
            let (part, _) = suffix.split_at(at - start);
            out.push(String::from(part));
            start = at + 1;
        }
        at += 1;
    }
    let (_, last) = s.split_at(start);
    out.push(String::from(last));
    out
}

impl Name {
    /// The service root. It carries no implicit authority.
    #[must_use]
    pub fn root() -> Self {
        Self {
            path: String::new(),
            segments: Vec::new(),
        }
    }

    /// Parse raw resource-name bytes without lossy replacement.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, NameError> {
        if bytes.len() > 65_536 {
            return Err(NameError::TooLong);
        }
        match core::str::from_utf8(bytes) {
            Ok(path) => Self::parse(path),
            Err(_) => Err(NameError::InvalidUtf8),
        }
    }

    /// Parse a non-empty path. This checks the segment grammar, not whether
    /// a particular API declares or stores a resource at this path.
    pub fn parse(path: &str) -> Result<Self, NameError> {
        if path.len() > 65_536 {
            return Err(NameError::TooLong);
        }
        let segments = parts(path);
        let mut depth = 0usize;
        for segment in segments.iter() {
            // The 256th slash already proves excess depth, regardless of
            // the spelling of the following field.
            if depth == 256 {
                return Err(NameError::TooManySegments);
            }
            if !valid_segment(segment.as_bytes()) {
                return Err(NameError::InvalidSegment);
            }
            depth += 1;
        }
        Ok(Self {
            path: String::from(path),
            segments,
        })
    }

    /// The exact spelling, or `""` for the service root.
    pub fn as_str(&self) -> &str {
        &self.path
    }

    /// Take the spelling without copying.
    pub fn into_string(self) -> String {
        self.path
    }

    /// Path components in order, empty only at the root.
    pub fn segments(&self) -> &[String] {
        &self.segments
    }

    /// Whether this is the service root rather than a relative name.
    pub fn is_root(&self) -> bool {
        self.segments.is_empty()
    }

    pub(crate) fn prefix(&self, len: usize) -> Name {
        let mut name = Self::root();
        for part in self.segments() {
            if name.segments.len() == len {
                break;
            }
            if !name.is_root() {
                name.path.push_str("/");
            }
            name.path.push_str(part);
            name.segments.push(part.clone());
        }
        name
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
        self.path == other.path
    }
}

impl Eq for Name {}

impl FromStr for Name {
    type Err = NameError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.path)
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_root() {
            return f.write_str("Name::root()");
        }
        f.write_str(&diagnostic(&self.path))
    }
}

fn escape(byte: u8) -> Option<&'static str> {
    match byte {
        b'\n' => Some("\\n"),
        b'\r' => Some("\\r"),
        b'\'' => Some("\\'"),
        b'\\' => Some("\\\\"),
        0..=31 | 127 => Some("?"),
        _ => None,
    }
}

/// The most bytes of a supplied name that a diagnostic repeats. A status goes
/// into HTTP/2 trailers, which many proxies limit to 8 KiB in all.
const DIAGNOSTIC: usize = 1024;

fn width(byte: u8) -> usize {
    match escape(byte) {
        Some(escaped) => escaped.len(),
        None => 1,
    }
}

/// How many bytes from the front take at most `limit` bytes once escaped.
fn reach(bytes: &[u8], limit: usize) -> usize {
    let mut size = 0;
    let mut i = 0;
    while i < bytes.len() && size + width(bytes[i]) <= limit {
        size += width(bytes[i]);
        i += 1;
    }
    i
}

/// How much of a spelling fits, in whole UTF-8 scalars: all of it, or as much
/// as leaves room for an ellipsis.
fn fitting(value: &str) -> usize {
    let bytes = value.as_bytes();
    if reach(bytes, DIAGNOSTIC) == bytes.len() {
        return bytes.len();
    }
    let mut end = reach(bytes, DIAGNOSTIC - 3);
    while end > 0 && bytes[end] >= 128 && bytes[end] < 192 {
        end -= 1;
    }
    end
}

/// A denial may echo an invalid spelling. Keep it short and on one line, and
/// let no quote in it end the name (§4.3).
pub(crate) fn diagnostic(value: &str) -> String {
    let (kept, omitted) = value.split_at(fitting(value));
    let mut out = String::new();
    let mut start = 0;
    let mut end = 0;
    for &b in kept.as_bytes() {
        let Some(escaped) = escape(b) else {
            end += 1;
            continue;
        };
        let (_, tail) = kept.split_at(start);
        let (run, _) = tail.split_at(end - start);
        out.push_str(run);
        out.push_str(escaped);
        end += 1;
        start = end;
    }
    let (_, tail) = kept.split_at(start);
    out.push_str(tail);
    if !omitted.is_empty() {
        out.push_str("...");
    }
    out
}
