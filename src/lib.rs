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
//! # The simplest deployment
//!
//! One current policy, additive grants, and a service whose RPCs carry their
//! own declarations. `ListWidgets` needs nothing here beyond its annotation.
//!
//! ```
//! use authz::descriptor::{AccessClass, Catalog};
//! use authz::policy::{Grant, Selection, Selector};
//! use authz::request::Call;
//! use authz::server::{Caller, Code, Effect, Server, Step};
//! use authz::store::{Policy, Role};
//! use authz::{Name, Text};
//!
//! # let descriptors: &[u8] =
//! #     include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/widgets.pb"));
//! // `descriptors` is the service's FileDescriptorSet, with its imports.
//! let catalog = Catalog::interpret(descriptors, "widgets.v1.WidgetService").unwrap();
//!
//! // Alice views everything in company A.
//! let read_widgets = Selector::class("widgets.example/Widget", AccessClass::Read);
//! let mut policy = Policy::empty();
//! policy.roles.push(Role::new("viewer", vec![read_widgets]));
//! policy.assign(
//!     "alice",
//!     Grant::permit(
//!         Name::parse(b"companies/A").unwrap(),
//!         Selection::Roles(vec![Text::from("viewer")]),
//!     ),
//! );
//! let server = Server::new(catalog, policy).unwrap();
//! let alice = Caller::new("alice", "alice/session-1");
//!
//! // The protobuf body of ListWidgetsRequest { parent }.
//! let list = |parent: &str| {
//!     let mut body = vec![0x0a, parent.len() as u8];
//!     body.extend_from_slice(parent.as_bytes());
//!     Call::protobuf("widgets.v1.WidgetService/ListWidgets", body)
//! };
//!
//! let allowed = server.authorize(&alice, &list("companies/A/teams/B"), "revision-7");
//! let Step::Complete(outcome) = allowed.unwrap().begin() else {
//!     panic!("a List is decided without reading a row");
//! };
//! assert!(matches!(outcome.effects(), [Effect::List(_)]));
//!
//! let denied = server.authorize(&alice, &list("companies/Z/teams/B"), "revision-7");
//! assert_eq!(denied.err().unwrap().code, Code::PermissionDenied);
//! ```
//!
//! A `Get` or a write returns [`server::Step::Read`] instead. The handler
//! reads the named row at the same revision and passes what it saw to
//! [`server::Read::finish`], which gives the final status.
//! `tests/adopter` carries the §4.6 walkthrough through an update, a
//! revocation and the client's refresh.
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
