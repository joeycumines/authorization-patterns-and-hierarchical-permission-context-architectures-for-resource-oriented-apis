//! Server revision fencing and wire time (§3.8). Clients keep tokens opaque.

use crate::Text;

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
}
