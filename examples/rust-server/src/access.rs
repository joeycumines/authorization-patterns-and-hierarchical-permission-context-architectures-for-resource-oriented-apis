//! Says what callers of the library may do. Authentication has found out who
//! they are and stops there. What that comes to is decided in one place,
//! [`Bindings::caller`]: a function of the facts about a caller and of what the
//! library has stored, which looks up nothing.
//!
//! Three parties have a say. The identity provider knows who belongs to which
//! branch, in which role, and what the branch has paid for. This release has the
//! tables that turn those words into roles of the authorization policy. The
//! library itself binds teams to roles, in a document that can change while the
//! server runs.

mod bindings;
mod facts;
mod mapping;
mod tables;

pub use bindings::{Bindings, TeamBinding};
pub use facts::{Delegated, Facts, Former, Local, Machine, Membership, Person, Signed};
pub use tables::{check, policy};
