use crate::{Cause, Identity};
use authz::policy::Facts;
use authz::server::Effect;
use authz::{Name, Pattern};

/// What a call may do with the contents of the service.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    Read,
    Write,
}

/// Where a service keeps its resources. A call is decided and done in one
/// transaction, so that what was true when it was decided is true when it takes
/// effect. These functions are about that transaction. They decide nothing.
///
/// They may wait. Each call has a thread of its own for it.
pub trait Application: Send + Sync + Sized + 'static {
    /// Is rolled back when it is dropped.
    type Transaction;

    /// The conditions of grants that the rows answer, such as `book_owner`. A
    /// policy with another one cannot be deployed.
    const PREDICATES: &'static [&'static str] = &[];

    /// Begins a transaction. One that writes has to be the only one that does, or
    /// has to fail at the end if another has changed what it has read.
    fn begin(&self, access: Access) -> Result<Self::Transaction, Cause>;

    fn commit(&self, transaction: Self::Transaction) -> Result<(), Cause>;

    /// Returns those of the resources that exist, with what the predicates say of
    /// each. A predicate without an answer fails the call.
    fn find(
        &self,
        transaction: &mut Self::Transaction,
        caller: &Identity,
        names: &[Name],
        predicates: &[String],
    ) -> Result<Vec<Row>, Cause>;

    /// Returns every resource whose name has the pattern, in the same way.
    fn matching(
        &self,
        transaction: &mut Self::Transaction,
        caller: &Identity,
        pattern: &Pattern,
        predicates: &[String],
    ) -> Result<Vec<Row>, Cause>;

    /// Keeps a record of a call that writes, before it has its effect. If that
    /// fails, the call ends here, and if the call fails, the record goes with it.
    fn record(
        &self,
        transaction: &mut Self::Transaction,
        caller: &Identity,
        rpc: &str,
        effects: &[Effect],
    ) -> Result<(), Cause> {
        let _ = (transaction, caller, rpc, effects);
        Ok(())
    }
}

/// A resource that exists.
pub struct Row {
    pub(crate) name: Name,
    pub(crate) facts: Facts,
}

impl Row {
    pub fn new(name: Name) -> Self {
        Self {
            name,
            facts: Facts::unknown(),
        }
    }

    /// Says whether a predicate holds for it and for this caller.
    #[must_use]
    pub fn with(mut self, predicate: &str, holds: bool) -> Self {
        self.facts.predicate_result(predicate, holds);
        self
    }
}
