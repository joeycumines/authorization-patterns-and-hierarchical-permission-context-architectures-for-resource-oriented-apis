//! Checks other implementations of the specification by what they do.
//!
//! A peer gets the raw inputs of a deployment: descriptors, a policy, and the
//! rows that it asks for. It gives its own answer to each call and query,
//! without being told what is expected. The crate gets the same inputs, and an
//! answer passes if the crate or the specification permits it.

pub mod advice;
pub mod campaign;
pub mod case;
pub mod claims;
pub mod composition;
pub mod decode;
pub mod exam;
pub mod http;
pub mod library;
pub mod message;
pub mod outcome;
pub mod peer;
pub mod policy;
pub mod query;
pub mod random;
pub mod reference;
pub mod schema;
pub mod session;
pub mod shrink;
pub mod worlds;
