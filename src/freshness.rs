//! §3.8 revision fencing, freshness and wire time. Clients keep snapshot
//! tokens opaque; servers validate a caller floor before testing replica
//! availability. The reference token codec is `v1:authority:epoch:counter`.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

/// Opaque proof identity. Clients compare tokens for equality and echo
/// them as floors. Lexicographic ordering has no protocol meaning.
#[derive(Clone, PartialEq, Eq)]
pub struct SnapshotToken(String);

impl SnapshotToken {
    /// Accept a nonempty opaque token. Only the issuing authority can
    /// guarantee that it is coherent and non-repeating.
    pub fn new(token: &str) -> Result<Self, SourceError> {
        if token.is_empty() {
            return Err(SourceError::EmptyToken);
        }
        Ok(Self(String::from(token)))
    }

    /// The original wire spelling.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Check for reuse within a supplied history. A multi-snapshot
    /// deployment must also prevent reuse beyond any one client's history.
    pub fn is_new_to(&self, seen: &[Self]) -> bool {
        for prior in seen {
            if prior == self {
                return false;
            }
        }
        true
    }
}

impl fmt::Debug for SnapshotToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SnapshotToken(..)")
    }
}

/// Validated server revision in one authority's namespace.
#[derive(Clone, PartialEq, Eq)]
pub struct Revision {
    authority: String,
    epoch: u64,
    counter: u64,
}

/// State attested by the host for a replica.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplicaState {
    /// Same-epoch floors can be compared with the replica counter.
    Active,
    /// The replica cannot place a floor within its own epoch.
    FloorUnplaceable,
    /// No longer allowed to issue snapshots, even without a floor.
    Retired,
}

/// Trusted facts supplied by the revision authority. A client token alone
/// is never a freshness source.
pub struct Source {
    token: SnapshotToken,
    standing: Standing,
}

enum Standing {
    /// The only source. It is always current.
    Current(Option<Revision>),
    /// One of several, which can be behind what a caller has seen.
    Replica(Revision, ReplicaState),
}

/// A malformed host-supplied freshness source or reference-codec revision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SourceError {
    /// A snapshot must have an identity.
    EmptyToken,
    /// Bad authority, epoch, or counter in a reference revision.
    InvalidRevision,
    /// The current epoch cannot precede the replica's epoch.
    InvalidEpoch,
}

impl fmt::Display for SourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::EmptyToken => "empty snapshot token",
            Self::InvalidRevision => "invalid revision authority, epoch or counter",
            Self::InvalidEpoch => "invalid current epoch for this replica",
        })
    }
}

impl core::error::Error for SourceError {}

/// A replica cannot serve this request. A current source ignores floors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum FenceError {
    /// The request supplied a malformed reference token.
    InvalidFloor,
    /// A retired, superseded or lagging replica cannot honor the floor.
    Unavailable,
}

impl fmt::Display for FenceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidFloor => "invalid minimum snapshot token",
            Self::Unavailable => "replica cannot serve this snapshot",
        })
    }
}

impl core::error::Error for FenceError {}

/// A protobuf UTC timestamp. The fractional part is always nonnegative.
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

    /// Seconds since the Unix epoch, rounded down.
    pub fn seconds(self) -> i64 {
        self.seconds
    }

    /// Nanoseconds after the whole second.
    pub fn nanos(self) -> u32 {
        self.nanos
    }

    /// Seconds are signed and the fraction is always nonnegative.
    pub fn as_millis(self) -> i64 {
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
            if ranges.len() == 3 {
                return Vec::new();
            }
            ranges.push((start, i));
            start = i + 1;
        }
        i += 1;
    }
    ranges.push((start, bytes.len()));
    ranges
}

fn token_parts(token: &str) -> Option<Revision> {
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
    // The separators are ASCII and therefore both ends are boundaries.
    let (_, suffix) = token.split_at(ranges[1].0);
    let (authority, _) = suffix.split_at(f1.len());
    Some(Revision {
        authority: String::from(authority),
        epoch,
        counter,
    })
}

impl Revision {
    /// Both numbers must be exact protocol integers (at most 2⁵³ − 1).
    /// Epochs start at one. Authorities contain neither whitespace nor `:`.
    pub fn new(authority: &str, epoch: u64, counter: u64) -> Result<Self, SourceError> {
        if !authority_valid(authority.as_bytes())
            || epoch == 0
            || epoch > max_safe()
            || counter > max_safe()
        {
            return Err(SourceError::InvalidRevision);
        }
        Ok(Self {
            authority: String::from(authority),
            epoch,
            counter,
        })
    }

    /// Revision namespace. Different authorities are never ordered.
    pub fn authority(&self) -> &str {
        &self.authority
    }

    /// Monotonic failover epoch.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Monotonic counter within this epoch.
    pub fn counter(&self) -> u64 {
        self.counter
    }

    /// Encode the reference codec `v1:<authority>:<epoch>:<counter>`.
    pub fn to_token(&self) -> SnapshotToken {
        let mut token = String::from("v1:");
        token.push_str(&self.authority);
        token.push_str(":");
        push_number(&mut token, self.epoch);
        token.push_str(":");
        push_number(&mut token, self.counter);
        SnapshotToken(token)
    }
}

impl core::str::FromStr for Revision {
    type Err = SourceError;

    fn from_str(token: &str) -> Result<Self, SourceError> {
        match token_parts(token) {
            Some(revision) => Ok(revision),
            None => Err(SourceError::InvalidRevision),
        }
    }
}

pub(crate) fn push_number(out: &mut String, mut value: u64) {
    let mut digits = Vec::new();
    let mut width = 0usize;
    // A u64 has at most twenty decimal digits.
    while width < 20 {
        digits.push((value % 10) as usize);
        value /= 10;
        width += 1;
        if value == 0 {
            break;
        }
    }
    let mut i = digits.len();
    while i > 0 {
        i -= 1;
        let (_, rest) = "0123456789".split_at(digits[i]);
        let (digit, _) = rest.split_at(1);
        out.push_str(digit);
    }
}

impl Source {
    /// One current source: the host pins grants and descriptors together and
    /// assigns the same token only to identical snapshots for this subject.
    /// No proof is shared from it (§3.8), see [`Self::current_at`].
    pub fn current(token: &str) -> Result<Self, SourceError> {
        Ok(Self {
            token: SnapshotToken::new(token)?,
            standing: Standing::Current(None),
        })
    }

    /// One current source, which also names the revision of all policy data it
    /// reads. Name another revision whenever any of that data changes.
    pub fn current_at(token: &str, revision: Revision) -> Result<Self, SourceError> {
        Ok(Self {
            token: SnapshotToken::new(token)?,
            standing: Standing::Current(Some(revision)),
        })
    }

    /// Pin one replica. An older epoch is a valid but superseded source.
    pub fn replica(
        revision: Revision,
        current_epoch: u64,
        state: ReplicaState,
    ) -> Result<Self, SourceError> {
        if current_epoch < revision.epoch || current_epoch > max_safe() {
            return Err(SourceError::InvalidEpoch);
        }
        let state = if revision.epoch < current_epoch {
            ReplicaState::Retired
        } else {
            state
        };
        Ok(Self {
            token: revision.to_token(),
            standing: Standing::Replica(revision, state),
        })
    }

    /// The revision of the policy data behind this source, if the host named it.
    pub fn revision(&self) -> Option<&Revision> {
        match &self.standing {
            Standing::Current(revision) => revision.as_ref(),
            Standing::Replica(revision, _) => Some(revision),
        }
    }

    /// Check an untrusted `min_snapshot_token` and return the reply token.
    /// A current source ignores the floor. A replica checks its syntax before
    /// reporting availability, and compares counters only within an epoch.
    pub fn fence(&self, floor: Option<&str>) -> Result<&SnapshotToken, FenceError> {
        let Standing::Replica(revision, state) = &self.standing else {
            return Ok(&self.token);
        };
        if let Some(token) = floor
            && !token.is_empty()
        {
            let Some(requested) = token_parts(token) else {
                return Err(FenceError::InvalidFloor);
            };
            if requested.authority == revision.authority
                && (requested.epoch > revision.epoch
                    || requested.epoch == revision.epoch
                        && (*state == ReplicaState::FloorUnplaceable
                            || requested.counter > revision.counter))
            {
                return Err(FenceError::Unavailable);
            }
        }
        if *state == ReplicaState::Retired {
            return Err(FenceError::Unavailable);
        }
        Ok(&self.token)
    }

    /// Check a proposed reply against both the pinned source and the request floor.
    pub fn accepts(&self, floor: Option<&str>, sent: &str) -> bool {
        match self.fence(floor) {
            Ok(token) => token.as_str() == sent,
            Err(_) => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(s: i64, n: u32) -> Timestamp {
        Timestamp::new(s, n).unwrap()
    }

    #[test]
    fn time_bounds_and_expiry_are_exact() {
        assert!(Timestamp::new(-62_135_596_801, 0).is_none());
        assert!(Timestamp::new(253_402_300_800, 0).is_none());
        assert!(Timestamp::new(0, 1_000_000_000).is_none());
        let a = ts(-1, 999_999_999);
        let b = ts(0, 0);
        assert!(a.as_millis() == -1);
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
        let rev = Revision::new("authority-a", 1, 0).unwrap();
        let token = rev.to_token();
        assert_eq!(token.as_str(), "v1:authority-a:1:0");
        let parsed = token.as_str().parse::<Revision>().unwrap();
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
            assert!(bad.parse::<Revision>().is_err(), "accepted {bad}");
        }
    }

    #[test]
    fn current_source_ignores_floor_but_requires_token() {
        let src = Source::current("v1:any:1:2").unwrap();
        assert_eq!(src.fence(Some("garbage")).unwrap().as_str(), "v1:any:1:2");
        assert_eq!(Source::current("").err(), Some(SourceError::EmptyToken));
    }

    #[test]
    fn replica_fencing_orders_floor_epoch_and_retirement() {
        use ReplicaState::{Active, FloorUnplaceable, Retired};
        let revision = Revision::new("a", 2, 5).unwrap();
        let source = |epoch, state| Source::replica(revision.clone(), epoch, state).unwrap();
        let active = source(2, Active);
        for floor in [
            None,
            Some(""),
            Some("v1:a:2:5"),
            Some("v1:a:2:4"),
            Some("v1:a:1:1"),
            Some("v1:other:9:9"),
        ] {
            assert_eq!(active.fence(floor).unwrap().as_str(), "v1:a:2:5");
        }
        for floor in ["v1:a:2:6", "v1:a:3:0"] {
            assert_eq!(active.fence(Some(floor)), Err(FenceError::Unavailable));
        }
        assert_eq!(
            source(2, FloorUnplaceable).fence(Some("v1:a:2:5")),
            Err(FenceError::Unavailable)
        );
        for replica in [source(2, Retired), source(3, Active)] {
            assert_eq!(replica.fence(None), Err(FenceError::Unavailable));
            assert_eq!(
                replica.fence(Some("v1:a:2:x")),
                Err(FenceError::InvalidFloor)
            );
        }
        assert!(Revision::new("", 1, 0).is_err());
    }

    #[test]
    fn revision_constructors_check_both_protocol_integer_bounds() {
        for epoch in [0, 1 << 53, u64::MAX] {
            assert!(Revision::new("auth", epoch, 0).is_err());
        }
        for counter in [1 << 53, u64::MAX] {
            assert!(Revision::new("auth", 1, counter).is_err());
        }
        let max = (1 << 53) - 1;
        let token = Revision::new("auth", max, max).unwrap().to_token();
        assert_eq!(token.as_str(), "v1:auth:9007199254740991:9007199254740991");
    }
}
