#![no_std]
#![forbid(unsafe_code)]
// Aeneas `-lean-bounded` extraction requires explicit indexed loops, first-order
// control flow without closures or unmodeled nightly std helpers, and flat value
// layouts without `Box` indirection. In particular, string literals use the
// verified UTF-8 byte append rather than a separate char encoder.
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
    clippy::ptr_arg,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::result_large_err,
    clippy::single_char_add_str,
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
//! # The simplest deployment
//!
//! One current policy, additive grants, and a service whose RPCs carry their
//! own declarations. `ListWidgets` needs nothing here beyond its annotation.
//!
//! ```
//! use authz::descriptor::{AccessClass, Catalog};
//! use authz::policy::{Grant, Policy, Selection, Selector};
//! use authz::request::Call;
//! use authz::server::{Caller, CallerIdentity, Code, Server};
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! # let descriptors: &[u8] =
//! #     include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/widgets.pb"));
//! // At startup: Alice can read widgets in company A.
//! let catalog = Catalog::interpret(descriptors, "widgets.v1.WidgetService")?;
//! let mut policy = Policy::new();
//! policy.assign_subject("alice", Grant::permit(
//!     "companies/A".parse()?,
//!     Selection::Selectors(vec![Selector::class("widgets.example/Widget", AccessClass::Read)]),
//! ));
//! let server = Server::new(catalog, policy)?;
//!
//! // On each request: identity comes from authentication, bytes from the RPC.
//! let caller = Caller::new(CallerIdentity {
//!     subject: "alice",
//!     subject_context_id: "alice/session-1",
//! })?;
//! let rpc = "widgets.v1.WidgetService/ListWidgets";
//! let call = Call::protobuf(rpc, b"\x0a\x13companies/A/teams/B");
//! let ready = server.authorize(&caller, call)?.require_ready()?;
//! assert_eq!(ready.list_parent().unwrap().as_str(), "companies/A/teams/B");
//!
//! let outside = Call::protobuf(rpc, b"\x0a\x13companies/Z/teams/B");
//! let denied = server.authorize(&caller, outside);
//! assert_eq!(denied.err().unwrap().code(), Code::PermissionDenied);
//! # Ok(())
//! # }
//! ```
//!
//! For storage-backed RPCs, use [`server::Server::pin`] with a transaction
//! revision. Match [`server::Step::Pending`], perform the requested work,
//! and feed the observation to [`server::Pending::resume`]. Only
//! [`server::Ready`] grants effects. Forward alerts to the operator, not
//! the client, on both branches of the result.
//!
//! [`descriptor::Catalog::capability_diff`] shows which roles gained the new
//! method, and [`descriptor::Catalog::diagnose`] where refused descriptors are
//! at fault. For advice, [`client::Client::dispatch_root`] fetches one complete
//! Grant-Shaped snapshot. `tests/adopter` follows §4.6 through an update,
//! revocation and refresh.
//!
//! Names and identifiers enter as UTF-8 bytes. No normalization, implicit
//! service selection or caller-assigned symbol numbers are involved.
//!
//! # What is verified
//!
//! Lean proofs cover a mechanical translation of this crate for all inputs,
//! from descriptor and request bytes to decisions, contexts and advice. They
//! trust the pinned compiler and translators, the models of `core` and
//! `alloc`, and enough memory. The host answers for authentication, correct
//! descriptors, rows and alias lookups at one revision, clocks, and running
//! each write in the transaction that was authorized.

extern crate alloc;
#[cfg(test)]
#[macro_use]
extern crate std;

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

pub use domain::{Atom, Pattern, PatternError, Region, RegionError};
pub use name::{Name, NameError};
