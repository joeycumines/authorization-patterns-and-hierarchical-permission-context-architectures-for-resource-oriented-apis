#![forbid(unsafe_code)]
// Aeneas `-lean-bounded` extraction requires explicit indexed loops, first-order
// control flow without closures or unmodeled nightly std helpers, and flat value
// layouts without `Box` indirection. Allow only the clippy style lints that
// conflict with those extraction invariants. `new_instead_of_clear` is one:
// the pinned translator has no model of `Vec::clear`.
#![allow(
    clippy::collapsible_if,
    clippy::explicit_counter_loop,
    clippy::implicit_saturating_sub,
    clippy::large_enum_variant,
    clippy::manual_find,
    clippy::manual_is_ascii_check,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::manual_ok_err,
    clippy::manual_range_contains,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::match_like_matches_macro,
    clippy::needless_lifetimes,
    clippy::new_instead_of_clear,
    clippy::ptr_arg,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::result_large_err,
    clippy::too_many_arguments,
    clippy::vec_init_then_push
)]

//! Descriptor-based authorization for resource-oriented APIs.
//!
//! - [`descriptor`] interprets the service's `FileDescriptorSet` once. The
//!   resulting catalog owns the request schema and every permission binding.
//! - [`policy`] expands grants against that catalog. [`store`] applies the
//!   same validation to a prospective policy before making it visible.
//! - [`request`] binds a message once for both enforcement and advice.
//!   [`server`] checks current authority and returns outstanding obligations.
//!   Only the handler can supply row facts and a transaction result.
//! - [`context`] projects from policy, never application rows. [`client`]
//!   accepts those snapshots for advice, never for server authorization.
//!
//! Names and identifiers enter as UTF-8 bytes. No normalization, implicit
//! service selection or caller-assigned symbol numbers are involved.

mod alias;
pub mod client;
pub mod context;
pub mod descriptor;
mod domain;
pub mod freshness;
mod guards;
mod json;
mod name;
pub mod policy;
pub mod request;
pub mod server;
pub mod store;
mod wire;

pub use domain::{Atom, Pattern, Region};
pub use name::{Name, NameError, Text};
