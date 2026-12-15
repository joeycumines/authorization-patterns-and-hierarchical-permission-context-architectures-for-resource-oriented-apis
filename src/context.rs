//! Permission contexts (§§3.5–3.8, 4.1). Policy projection and receipt share
//! the region geometry. Grouping is a wire concern, not a policy decision.

use crate::freshness::{Source, Timestamp};
use crate::{Name, Region, Text};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    GrantShaped,
    ScopedClaims,
}

impl Profile {
    pub fn negotiate(self, maximum: Profile) -> Profile {
        match (self, maximum) {
            (Self::ScopedClaims, Self::ScopedClaims) => Self::ScopedClaims,
            _ => Self::GrantShaped,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Allow,
    Deny,
    Conditional,
}

/// Direct projection is complete and cannot take a withholding budget.
pub enum Projection {
    Direct,
    Indexed {
        maximum: Profile,
        descendant_budget: Option<usize>,
    },
}

pub struct Query {
    pub service: Text,
    pub anchors: Vec<Name>,
    pub maximum: Profile,
    pub floor: Option<Text>,
}

pub struct Snapshot {
    pub source: Source,
    pub proof_expiry: Timestamp,
    pub session_expiry: Timestamp,
}

pub struct Stamp {
    pub service: Text,
    pub descriptor_etag: Text,
    pub subject: Text,
    pub token: Text,
    pub expires: Timestamp,
}

pub struct KeySet {
    pub id: i32,
    pub keys: Vec<Text>,
}

pub enum Scope {
    Root,
    Resource(Name),
    Collection(Name),
}

pub struct Group {
    pub scope: Scope,
    pub key_set: i32,
    pub kind: Kind,
    pub holes: Vec<Scope>,
}

pub struct Context {
    pub anchor: Name,
    pub requested_anchors: Vec<Name>,
    pub claims: Vec<Group>,
    pub descendants_omitted: bool,
}

/// The response on the wire. A client must check the envelope, the key
/// table and each context before any of these claims become evidence.
pub struct Response {
    pub stamp: Stamp,
    pub profile: Profile,
    pub key_sets: Vec<KeySet>,
    pub contexts: Vec<Context>,
}

pub(crate) struct Claim {
    pub key: Text,
    pub kind: Kind,
    pub region: Region,
}

pub(crate) struct Projected {
    pub anchor: Name,
    pub requested: Vec<Name>,
    pub claims: Vec<Claim>,
    pub omitted: bool,
}

/// `sent` counts all contexts, even if some failed validation. A single
/// root reply cannot be made complete by dropping malformed siblings.
pub(crate) struct Frame {
    pub stamp: Stamp,
    pub profile: Profile,
    pub contexts: Vec<Projected>,
    pub sent: usize,
}
