//! What became of a case.

use std::collections::BTreeMap;

/// The messages that show something.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Boundary {
    /// The messages alone, whoever wrote them and whatever the policy is. They
    /// do not show that an answer is right, or in which order a server read
    /// what it says.
    Wire,
    /// The answers of a server, next to its policy and its contents.
    Producer,
    /// What a client concludes and offers, next to the replies that it got.
    Consumer,
    /// The answers of a server, next to what its client has offered.
    Composition,
}

/// What a peer did that the specification does not permit.
#[derive(Clone, Debug)]
pub struct Difference {
    pub boundary: Boundary,
    /// The first step is 1. The steps after the last look at the contents.
    pub step: usize,
    /// The method, or what else was asked.
    pub kind: String,
    pub about: String,
    pub wanted: String,
    pub got: String,
}

impl Difference {
    pub fn new(boundary: Boundary, about: &str, wanted: impl ToString, got: impl ToString) -> Self {
        let kind = about
            .split(['{', '"'])
            .next()
            .unwrap_or_default()
            .trim()
            .into();
        let (wanted, got) = (wanted.to_string(), got.to_string());
        Self {
            boundary,
            step: 0,
            kind,
            about: about.into(),
            wanted,
            got,
        }
    }
}

#[derive(Clone, Debug)]
pub enum Outcome {
    /// Every answer is permitted.
    Passed,
    Differs(Difference),
    /// An answer shows neither that the peer is right nor that it is wrong.
    InsufficientEvidence(Difference),
}

impl Outcome {
    pub fn found(&self) -> Option<&Difference> {
        match self {
            Self::Passed => None,
            Self::Differs(found) | Self::InsufficientEvidence(found) => Some(found),
        }
    }
}

/// How many answers there were of each kind, to see that they were not all
/// alike.
pub type Tally = BTreeMap<String, usize>;
