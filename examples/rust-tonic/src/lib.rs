//! Serves an API whose methods are declared with `authz.v1` options, by gRPC and
//! as JSON over HTTP, with the [`authz`] crate in front of every handler.
//!
//! A service brings five things:
//!
//! - **Facts.** One type for what is known once a caller is authenticated, and an
//!   [`Authenticator`] for each kind of credentials. There is nothing about
//!   permissions in them.
//! - **A mapping.** One function from facts to a [`Caller`], with its grants and
//!   its limits. It is a part of each [`Deployment`], so a call and a query for
//!   permission contexts use the same one.
//! - **A policy** with what each role selects ([`authz::policy`], or JSON with
//!   [`document`]).
//! - **Its resources**, as an [`Application`]. The transaction that answers
//!   whether a row exists is the one that the handler gets.
//! - **Handlers**, one [`Route`] for each method. They take decoded requests and
//!   decide nothing.
//!
//! [`Service`] has all of these, and [`Server`] the ports. A request is decided
//! before anybody decodes it into a generated message, so a caller who may not
//! call at all learns nothing about what was wrong with it.

pub mod document;

mod api;
mod application;
mod authn;
mod engine;
mod failure;
mod grpc;
mod http;
mod route;
mod server;
mod service;
mod work;

pub use api::{Api, CONTEXTS, from_json, to_json};
pub use application::{Access, Application, Row};
pub use authn::{Authenticator, Caller, Chain, Credentials, Identity, digest};
pub use engine::Reach;
pub use failure::{Cause, Failure, status};
pub use grpc::MOST_BYTES;
pub use http::{DESCRIPTORS_PATH, MANIFEST_PATH, SESSION_COOKIE};
pub use route::{NamedPolicy, New, Roster, Route};
pub use server::Server;
pub use service::{Deployment, Service};
pub use work::{Work, decided};

use service::blocking;
use std::sync::Arc;
use std::time::SystemTime;

/// What time it is. A test can have its own.
pub type Clock = Arc<dyn Fn() -> SystemTime + Send + Sync>;
