//! §3.8 revision fencing, freshness and wire time. Clients keep snapshot
//! tokens opaque; servers validate a caller floor before testing replica
//! availability. The reference token codec is `v1:authority:epoch:counter`.

use crate::Text;

#[derive(Clone, PartialEq, Eq)]
pub struct Revision {
    pub authority: Text,
    pub epoch: u64,
    pub counter: u64,
}

/// Facts supplied by the revision authority, not by the requesting client.
pub enum Source {
    Current {
        token: Text,
    },
    Replica {
        revision: Revision,
        current_epoch: u64,
        retired: bool,
        floor_placeable: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum FenceError {
    InvalidFloor,
    Unavailable,
    InvalidSource,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Timestamp {
    seconds: i64,
    nanos: u32,
}

impl Timestamp {
    /// The protobuf range is 0001-01-01 through 9999-12-31 in UTC.
    pub fn new(seconds: i64, nanos: u32) -> Option<Self> {
        if seconds < -62_135_596_800 || seconds > 253_402_300_799 || nanos >= 1_000_000_000 {
            return None;
        }
        Some(Self { seconds, nanos })
    }

    pub fn seconds(&self) -> i64 {
        self.seconds
    }

    pub fn nanos(&self) -> u32 {
        self.nanos
    }

    /// Seconds are signed and the fraction is always nonnegative.
    pub fn millis(&self) -> i64 {
        self.seconds * 1000 + (self.nanos / 1_000_000) as i64
    }

    /// The earlier of two instants (AIP-214 `expire_time`).
    pub fn earlier(self, other: Self) -> Self {
        if self.less_than(other) { self } else { other }
    }

    /// Equality with `now` means expired (AIP-214).
    pub fn is_expired_at(self, now: Self) -> bool {
        self.less_than(now) || self == now
    }

    fn less_than(self, other: Self) -> bool {
        if self.seconds != other.seconds {
            return self.seconds < other.seconds;
        }
        self.nanos < other.nanos
    }
}

fn is_ascii_digit(byte: u8) -> bool {
    byte >= b'0' && byte <= b'9'
}

fn max_safe() -> u64 {
    9_007_199_254_740_991
}

fn is_forbidden_authority_at(bytes: &[u8], i: usize) -> bool {
    let b = bytes[i];
    if b == b':' || b == 0x09 || b == 0x0a || b == 0x0b || b == 0x0c || b == 0x0d || b == 0x20 {
        return true;
    }
    if b == 0xc2 && i + 1 < bytes.len() && bytes[i + 1] == 0xa0 {
        return true;
    }
    if i + 2 >= bytes.len() {
        return false;
    }
    let b1 = bytes[i + 1];
    let b2 = bytes[i + 2];
    if b == 0xe1 && b1 == 0x9a && b2 == 0x80 {
        return true;
    }
    if b == 0xe2 {
        if b1 == 0x80 && b2 >= 0x80 && b2 <= 0x8a {
            return true;
        }
        if b1 == 0x80 && (b2 == 0xa8 || b2 == 0xa9 || b2 == 0xaf) {
            return true;
        }
        if b1 == 0x81 && b2 == 0x9f {
            return true;
        }
    }
    if b == 0xe3 && b1 == 0x80 && b2 == 0x80 {
        return true;
    }
    if b == 0xef && b1 == 0xbb && b2 == 0xbf {
        return true;
    }
    false
}

/// Authority is nonempty and excludes ASCII colons and ECMAScript whitespace.
fn authority_valid(bytes: &[u8]) -> bool {
    let mut i = 0;
    while i < bytes.len() {
        if is_forbidden_authority_at(bytes, i) {
            return false;
        }
        i += 1;
    }
    !bytes.is_empty()
}

/// A canonical unsigned decimal at most 2^53 - 1 with no leading zeroes.
fn decimal_component(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() || bytes.len() > 16 {
        return None;
    }
    if bytes.len() > 1 && bytes[0] == b'0' {
        return None;
    }
    let mut value = 0u64;
    let mut i = 0;
    while i < bytes.len() {
        if !is_ascii_digit(bytes[i]) {
            return None;
        }
        value = value * 10 + (bytes[i] - b'0') as u64;
        i += 1;
    }
    if value > max_safe() {
        return None;
    }
    Some(value)
}

fn decimal_bytes(mut value: u64) -> Vec<u8> {
    let mut digits = Vec::new();
    if value == 0 {
        digits.push(b'0');
        return digits;
    }
    let mut steps = 0usize;
    while value > 0 && steps < 24 {
        digits.push(b'0' + (value % 10) as u8);
        value /= 10;
        steps += 1;
    }
    let mut out = Vec::new();
    let mut i = digits.len();
    while i > 0 {
        i -= 1;
        out.push(digits[i]);
    }
    out
}

fn subslice(bytes: &[u8], start: usize, end: usize) -> &[u8] {
    let (_, tail) = bytes.split_at(start);
    let (part, _) = tail.split_at(end - start);
    part
}

fn is_v1_bytes(b: &[u8]) -> bool {
    if b.len() != 2 {
        return false;
    }
    b[0] == b'v' && b[1] == b'1'
}

fn parse_token_ranges(bytes: &[u8]) -> Vec<(usize, usize)> {
    let mut ranges = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b':' {
            ranges.push((start, i));
            start = i + 1;
        }
        i += 1;
    }
    ranges.push((start, bytes.len()));
    ranges
}

fn token_parts(token: &Text) -> Option<(Text, u64, u64)> {
    let bytes = token.as_bytes();
    let ranges = parse_token_ranges(bytes);
    if ranges.len() != 4 {
        return None;
    }
    let f0 = subslice(bytes, ranges[0].0, ranges[0].1);
    if !is_v1_bytes(f0) {
        return None;
    }
    let f1 = subslice(bytes, ranges[1].0, ranges[1].1);
    if !authority_valid(f1) {
        return None;
    }
    let f2 = subslice(bytes, ranges[2].0, ranges[2].1);
    let epoch = match decimal_component(f2) {
        Some(value) => value,
        None => return None,
    };
    if epoch == 0 {
        return None;
    }
    let f3 = subslice(bytes, ranges[3].0, ranges[3].1);
    let counter = match decimal_component(f3) {
        Some(value) => value,
        None => return None,
    };
    match Text::parse(f1) {
        Ok(authority) => Some((authority, epoch, counter)),
        Err(_) => None,
    }
}

impl Revision {
    pub fn valid(&self) -> bool {
        authority_valid(self.authority.as_bytes())
            && self.epoch > 0
            && self.epoch <= max_safe()
            && self.counter <= max_safe()
    }

    /// Encode the reference codec `v1:<authority>:<epoch>:<counter>`.
    pub fn token(&self) -> Option<Text> {
        if !self.valid() {
            return None;
        }
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"v1:");
        bytes.extend_from_slice(self.authority.as_bytes());
        bytes.push(b':');
        bytes.extend_from_slice(&decimal_bytes(self.epoch));
        bytes.push(b':');
        bytes.extend_from_slice(&decimal_bytes(self.counter));
        match Text::parse(&bytes) {
            Ok(text) => Some(text),
            Err(_) => None,
        }
    }

    /// Decode a reference-codec token; any malformed input yields None.
    pub fn parse_token(token: &Text) -> Option<Self> {
        match token_parts(token) {
            Some((authority, epoch, counter)) => Some(Self {
                authority,
                epoch,
                counter,
            }),
            None => None,
        }
    }
}

impl Source {
    /// Validate any supplied floor and return the opaque snapshot token the
    /// response must carry. A current source ignores the floor (§3.5, §3.8)
    /// but still ignores malformed floor strings because it computes every
    /// snapshot from one current source.
    pub fn fence(&self, floor: Option<&Text>) -> Result<Text, FenceError> {
        match self {
            Self::Current { token } => {
                if token.is_empty() {
                    return Err(FenceError::InvalidSource);
                }
                Ok(token.clone())
            }
            Self::Replica {
                revision,
                current_epoch,
                retired,
                floor_placeable,
            } => {
                if !revision.valid() {
                    return Err(FenceError::InvalidSource);
                }
                // Validate a supplied floor before testing availability
                // (§3.5, §3.8). An omitted floor is not a fault.
                let parsed = match floor {
                    None => None,
                    Some(text) if text.is_empty() => None,
                    Some(text) => match Revision::parse_token(text) {
                        Some(value) => Some(value),
                        None => return Err(FenceError::InvalidFloor),
                    },
                };
                if *retired || revision.epoch < *current_epoch {
                    return Err(FenceError::Unavailable);
                }
                if let Some(requested) = parsed {
                    if requested.authority == revision.authority {
                        if requested.epoch > revision.epoch {
                            return Err(FenceError::Unavailable);
                        }
                        if *floor_placeable
                            && requested.epoch == revision.epoch
                            && requested.counter > revision.counter
                        {
                            return Err(FenceError::Unavailable);
                        }
                    }
                    if !*floor_placeable && requested.authority == revision.authority {
                        return Err(FenceError::Unavailable);
                    }
                }
                match revision.token() {
                    Some(token) => Ok(token),
                    None => Err(FenceError::InvalidSource),
                }
            }
        }
    }
}

/// Session-independent server-side shared proof cache key (§3.8). Every
/// component must be present; `None` for any required component makes the
/// answer `None`, which callers treat as a cache bypass rather than a hit.
pub struct CacheKey {
    pub service: Option<Text>,
    pub descriptor_etag: Option<Text>,
    pub authority: Option<Text>,
    pub epoch: Option<u64>,
    pub dependency_revision: Option<u64>,
    pub principal: Option<Text>,
    pub claims_digest: Option<Text>,
    pub anchor: Option<crate::Name>,
    pub profile: Option<Text>,
}

fn append_text_part(out: &mut Vec<u8>, text: &Text, label: &[u8]) {
    out.push(b'|');
    out.extend_from_slice(label);
    out.push(b'=');
    out.extend_from_slice(&decimal_bytes(text.as_bytes().len() as u64));
    out.push(b':');
    out.extend_from_slice(text.as_bytes());
}

impl CacheKey {
    pub fn build(&self) -> Option<Text> {
        let Some(service) = &self.service else {
            return None;
        };
        let Some(etag) = &self.descriptor_etag else {
            return None;
        };
        let Some(authority) = &self.authority else {
            return None;
        };
        let Some(epoch) = self.epoch else {
            return None;
        };
        let Some(dep) = self.dependency_revision else {
            return None;
        };
        let Some(principal) = &self.principal else {
            return None;
        };
        let Some(digest) = &self.claims_digest else {
            return None;
        };
        let Some(anchor) = &self.anchor else {
            return None;
        };
        let Some(profile) = &self.profile else {
            return None;
        };
        let mut bytes = Vec::new();
        append_text_part(&mut bytes, service, b"service");
        append_text_part(&mut bytes, etag, b"etag");
        append_text_part(&mut bytes, authority, b"authority");
        append_number(&mut bytes, epoch);
        append_number(&mut bytes, dep);
        append_text_part(&mut bytes, principal, b"principal");
        append_text_part(&mut bytes, digest, b"digest");
        append_anchor(&mut bytes, anchor);
        bytes.push(b'|');
        bytes.extend_from_slice(profile.as_bytes());
        match Text::parse(&bytes) {
            Ok(text) => Some(text),
            Err(_) => None,
        }
    }
}

fn append_number(out: &mut Vec<u8>, value: u64) {
    out.push(b'|');
    out.extend_from_slice(b"n=");
    out.extend_from_slice(&decimal_bytes(value));
    out.push(b';');
}

fn append_anchor(out: &mut Vec<u8>, name: &crate::Name) {
    out.push(b'|');
    out.extend_from_slice(b"anchor=");
    out.extend_from_slice(&decimal_bytes(name.segments().len() as u64));
    out.push(b':');
    let mut i = 0;
    while i < name.segments().len() {
        let segment = &name.segments()[i];
        out.extend_from_slice(&decimal_bytes(segment.as_bytes().len() as u64));
        out.push(b':');
        out.extend_from_slice(segment.as_bytes());
        i += 1;
    }
}

/// A response is stamped with the caller's session facts on every reply,
/// including shared-cache hits. Shared entries never retain these fields.
pub struct SharedProof {
    pub snapshot_token: Option<Text>,
    pub descriptor_etag: Text,
    pub proof_expiry: Timestamp,
}

pub struct SessionStamp {
    pub subject_context: Option<Text>,
    pub snapshot_token: Option<Text>,
    pub descriptor_etag: Option<Text>,
    pub session_expiry: Timestamp,
}

fn choose_etag(session_etag: &Option<Text>, proof_etag: &Text) -> Text {
    match session_etag {
        Some(value) => {
            if !value.is_empty() {
                value.clone()
            } else {
                proof_etag.clone()
            }
        }
        None => proof_etag.clone(),
    }
}

fn is_empty_opt_text(value: &Option<Text>) -> bool {
    match value {
        Some(t) => t.is_empty(),
        None => false,
    }
}

pub fn restamp(
    proof: &SharedProof,
    session: &SessionStamp,
) -> Option<(Text, Text, Text, Timestamp)> {
    let subject = match &session.subject_context {
        Some(value) => value,
        None => return None,
    };
    let token = match &session.snapshot_token {
        Some(value) => value,
        None => return None,
    };
    if subject.is_empty() || token.is_empty() {
        return None;
    }
    let etag = choose_etag(&session.descriptor_etag, &proof.descriptor_etag);
    if etag.is_empty() || is_empty_opt_text(&proof.snapshot_token) {
        return None;
    }
    let expires = proof.proof_expiry.earlier(session.session_expiry);
    Some((subject.clone(), token.clone(), etag, expires))
}

/// A non-repeating token ID is required for Multi-Snapshot Clients unless the
/// server uses monotonic revision tokens. A constant or repeated token must
/// never be reused across revisions.
pub fn non_repeating(seen: &[Text], candidate: &Text) -> bool {
    if candidate.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < seen.len() {
        if seen[i] == *candidate {
            return false;
        }
        i += 1;
    }
    true
}

/// Validate a snapshot token in a response: non-empty and, when a floor is
/// present for a fenced replica, equal to what fencing answered.
pub fn accept_snapshot(floor: Option<&Text>, source: &Source, sent: &Text) -> bool {
    match source.fence(floor) {
        Ok(token) => *sent == token,
        Err(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(value: &str) -> Text {
        Text::from(value)
    }

    fn ts(s: i64, n: u32) -> Timestamp {
        Timestamp::new(s, n).unwrap()
    }

    fn is_err(r: Result<Text, FenceError>, wanted: FenceError) -> bool {
        match r {
            Ok(_) => false,
            Err(error) => error == wanted,
        }
    }

    #[test]
    fn time_bounds_and_expiry_are_exact() {
        assert!(Timestamp::new(-62_135_596_801, 0).is_none());
        assert!(Timestamp::new(253_402_300_800, 0).is_none());
        assert!(Timestamp::new(0, 1_000_000_000).is_none());
        let a = ts(-1, 999_999_999);
        let b = ts(0, 0);
        assert!(a.millis() == -1);
        assert!(a.earlier(b) == a);
        assert!(b.earlier(a) == a);
        assert!(a.is_expired_at(a));
        assert!(a.is_expired_at(b));
        assert!(!b.is_expired_at(a));
        assert!(ts(0, 1).is_expired_at(ts(0, 1)));
        assert!(!ts(0, 1).is_expired_at(ts(0, 0)));
        assert!(ts(-1, 0).earlier(ts(0, 0)) == ts(-1, 0));
    }

    #[test]
    fn reference_token_round_trips_and_rejects_malformed() {
        let rev = Revision {
            authority: t("authority-a"),
            epoch: 1,
            counter: 0,
        };
        let token = rev.token().unwrap();
        assert_eq!(token.as_bytes(), b"v1:authority-a:1:0");
        let parsed = Revision::parse_token(&token).unwrap();
        assert!(parsed.authority == rev.authority);
        assert_eq!(parsed.epoch, 1);
        assert_eq!(parsed.counter, 0);
        for bad in [
            "",
            "v1::1:0",
            "v1:a:0:0",
            "v1:a:01:0",
            "v1:a:1:00",
            "v1:a:1",
            "v1:a:1:0:0",
            "v2:a:1:0",
            "v1:a:b:0",
            "v1:a:1:b",
            "v1:a:9007199254740992:0",
            "v1:a b:1:0",
            "v1:a:1:0 ",
            "v1:a\u{00a0}b:1:0",
        ] {
            assert!(Revision::parse_token(&t(bad)).is_none(), "accepted {bad}");
        }
    }

    #[test]
    fn current_source_ignores_floor_but_requires_token() {
        let src = Source::Current {
            token: t("v1:any:1:2"),
        };
        assert_eq!(
            src.fence(Some(&t("garbage"))).unwrap().as_bytes(),
            b"v1:any:1:2"
        );
        assert!(is_err(
            Source::Current { token: t("") }.fence(None),
            FenceError::InvalidSource
        ));
    }

    #[test]
    fn replica_fencing_orders_floor_epoch_and_retirement() {
        let rev = Revision {
            authority: t("a"),
            epoch: 2,
            counter: 5,
        };
        let src = Source::Replica {
            revision: rev.clone(),
            current_epoch: 2,
            retired: false,
            floor_placeable: true,
        };
        assert_eq!(src.fence(None).unwrap().as_bytes(), b"v1:a:2:5");
        assert_eq!(
            src.fence(Some(&t("v1:a:2:5"))).unwrap().as_bytes(),
            b"v1:a:2:5"
        );
        assert_eq!(
            src.fence(Some(&t("v1:a:2:4"))).unwrap().as_bytes(),
            b"v1:a:2:5"
        );
        assert!(is_err(
            src.fence(Some(&t("v1:a:2:6"))),
            FenceError::Unavailable
        ));
        assert_eq!(
            src.fence(Some(&t("v1:a:1:1"))).unwrap().as_bytes(),
            b"v1:a:2:5"
        );
        assert!(is_err(
            src.fence(Some(&t("v1:a:3:0"))),
            FenceError::Unavailable
        ));
        assert_eq!(
            src.fence(Some(&t("v1:other:9:9"))).unwrap().as_bytes(),
            b"v1:a:2:5"
        );
        assert!(is_err(
            src.fence(Some(&t("v1:a:2:x"))),
            FenceError::InvalidFloor
        ));
        let unplaceable = Source::Replica {
            revision: rev.clone(),
            current_epoch: 2,
            retired: false,
            floor_placeable: false,
        };
        assert!(is_err(
            unplaceable.fence(Some(&t("v1:a:2:5"))),
            FenceError::Unavailable
        ));
        let retired = Source::Replica {
            revision: rev.clone(),
            current_epoch: 2,
            retired: true,
            floor_placeable: true,
        };
        assert!(is_err(retired.fence(None), FenceError::Unavailable));
        let superseded = Source::Replica {
            revision: rev,
            current_epoch: 3,
            retired: false,
            floor_placeable: true,
        };
        assert!(is_err(superseded.fence(None), FenceError::Unavailable));
        let empty = Source::Replica {
            revision: Revision {
                authority: t(""),
                epoch: 1,
                counter: 0,
            },
            current_epoch: 1,
            retired: false,
            floor_placeable: true,
        };
        assert!(is_err(empty.fence(None), FenceError::InvalidSource));
    }

    #[test]
    fn cache_key_requires_every_component_and_is_session_independent() {
        let service = t("widgets.example");
        let etag = t("e");
        let authority = t("a");
        let principal = t("alice");
        let digest = t("d");
        let anchor = crate::Name::parse(b"companies/A").unwrap();
        let key = CacheKey {
            service: Some(service.clone()),
            descriptor_etag: Some(etag.clone()),
            authority: Some(authority.clone()),
            epoch: Some(1),
            dependency_revision: Some(2),
            principal: Some(principal.clone()),
            claims_digest: Some(digest.clone()),
            anchor: Some(anchor.clone()),
            profile: Some(t("ScopedClaims")),
        };
        let first = key.build().unwrap();
        let second = key.build().unwrap();
        assert!(first == second);
        let missing = CacheKey {
            service: None,
            descriptor_etag: Some(etag),
            authority: Some(authority),
            epoch: Some(1),
            dependency_revision: Some(2),
            principal: Some(principal),
            claims_digest: Some(digest),
            anchor: Some(anchor),
            profile: Some(t("ScopedClaims")),
        };
        assert!(missing.build().is_none());
        let _ = missing;
    }

    #[test]
    fn shared_proofs_are_restamped_with_session_facts() {
        let proof = SharedProof {
            snapshot_token: Some(t("v1:a:1:1")),
            descriptor_etag: t("etag"),
            proof_expiry: ts(100, 0),
        };
        let subject = t("alice/session");
        let token = t("fresh-token");
        let session = SessionStamp {
            subject_context: Some(subject.clone()),
            snapshot_token: Some(token.clone()),
            descriptor_etag: Some(t("etag")),
            session_expiry: ts(50, 0),
        };
        let (subj, tok, etag, exp) = restamp(&proof, &session).unwrap();
        assert!(subj == subject);
        assert!(tok == token);
        assert_eq!(etag.as_bytes(), b"etag");
        assert!(exp == ts(50, 0));
    }

    #[test]
    fn duplicate_detection_and_acceptance() {
        let seen = [t("a"), t("b")];
        assert!(!non_repeating(&seen, &t("a")));
        assert!(non_repeating(&seen, &t("c")));
        assert!(!non_repeating(&seen, &t("")));
        let source = Source::Replica {
            revision: Revision {
                authority: t("a"),
                epoch: 1,
                counter: 2,
            },
            current_epoch: 1,
            retired: false,
            floor_placeable: true,
        };
        assert!(accept_snapshot(None, &source, &t("v1:a:1:2")));
        assert!(!accept_snapshot(None, &source, &t("v1:a:1:3")));
    }
}
