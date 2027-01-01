//! The example library as a server: gRPC on one port, JSON over HTTP on the
//! other, and SQLite behind them. [`authz_tonic`] decides every call and has the
//! ports. What is here is what every service has to bring itself:
//!
//! - [`credentials`] finds out who calls. It ends in facts.
//! - [`access`] says what the facts come to, and has the policy.
//! - [`library`], [`lending`] and [`named`] are the handlers, over [`store`].
//! - [`app`] puts them together.

pub mod access;
pub mod api;
pub mod app;
pub mod credentials;
pub mod lending;
pub mod library;
pub mod named;
pub mod store;
