//! Which denial explains a refusal (§4.3). A hidden row, a missing one and
//! several matches must give one answer, so no lookup picks its own. Each
//! adds what it learned here, and the earliest cause speaks for them all.

use super::Status;

/// A requirement on the addressed field that keeps an absence undisclosed.
pub(super) const UNDISCLOSED: u8 = 0;
/// A requirement on another field of the request.
pub(super) const INDEPENDENT: u8 = 1;
/// A requirement on the addressed field that the one matched row fails. For
/// several rows, the method's primary permission comes first here.
pub(super) const MATCHED: u8 = 2;
/// A row that only has to be there. Its absence never explains a refusal.
pub(super) const UNEXPLAINED: u8 = 3;

/// One denial, in its group. The order within a group is declaration order.
struct Cause {
    group: u8,
    order: usize,
    denial: Status,
}

/// The decision on one request, or on one item of a batch. A cause can be
/// known before anything is refused. It then waits for a refusal to explain.
pub(super) struct Verdict {
    /// The request may delete a row that is absent already.
    spares: bool,
    refused: bool,
    /// A row that the request names is absent.
    absent: bool,
    /// A name led to something that the caller may not see, and the request
    /// would be refused if it led nowhere.
    concealed: bool,
    first: Option<Cause>,
}

impl Verdict {
    pub(super) fn open(spares: bool) -> Self {
        Self {
            spares,
            refused: false,
            absent: false,
            concealed: false,
            first: None,
        }
    }

    pub(super) fn spares(&self) -> bool {
        self.spares
    }

    pub(super) fn is_refused(&self) -> bool {
        self.refused
    }

    pub(super) fn is_absent(&self) -> bool {
        self.absent
    }

    pub(super) fn is_concealed(&self) -> bool {
        self.concealed
    }

    /// Whether a denial at this position would be the one to report.
    pub(super) fn yields_to(&self, group: u8, order: usize) -> bool {
        match &self.first {
            None => true,
            Some(cause) => group < cause.group || (group == cause.group && order < cause.order),
        }
    }

    /// Whether the caller may not learn that the addressed row is absent.
    pub(super) fn is_undisclosed(&self) -> bool {
        match &self.first {
            None => false,
            Some(cause) => cause.group == UNDISCLOSED,
        }
    }

    pub(super) fn add(&mut self, group: u8, order: usize, denial: &Status) {
        if self.yields_to(group, order) {
            self.first = Some(Cause {
                group,
                order,
                denial: denial.clone(),
            });
        }
    }

    pub(super) fn refuse(&mut self) {
        self.refused = true;
    }

    /// To report the absence would show that a concealed name led somewhere,
    /// so the two together refuse, whichever is found first.
    pub(super) fn mark_absent(&mut self) {
        self.absent = true;
        self.refused = self.refused || self.concealed;
    }

    /// See [`Self::mark_absent`].
    pub(super) fn conceal(&mut self) {
        self.concealed = true;
        self.refused = self.refused || self.absent;
    }

    /// The cause that would explain a refusal now.
    pub(super) fn cause(&self) -> Option<&Status> {
        match &self.first {
            Some(cause) => Some(&cause.denial),
            None => None,
        }
    }

    pub(super) fn refusal(&self) -> Option<&Status> {
        if self.refused { self.cause() } else { None }
    }
}
