#![forbid(unsafe_code)]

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
