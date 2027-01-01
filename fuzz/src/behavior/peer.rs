//! A peer is one implementation of the example library's server or client. It
//! gets one JSON request at a time and answers with one JSON object. Another
//! program does so on the lines of its input and output:
//!
//! * `{"hello": {}}`: who it is, its version of this exchange, the profile that
//!   it implements and what it covers.
//! * `{"deploy": {"policy": …, "revision": …, "shelves": […], "books": […]}}`:
//!   replaces the policy and, if they are given, the contents. The revision is
//!   that of the policy in the store. A policy that it refuses is an `error`
//!   and leaves the policy before in force.
//! * `{"call": {"caller": …, "rpc": …, "message": …}}`: the bytes of a message
//!   for its gRPC port. It answers with the `message` or the `status`.
//! * `{"call": {"caller": …, "verb": …, "path": …, "body": …}}`: the same for
//!   its HTTP port. It answers with the `code` and the `body`.
//!
//! A caller has a `subject` and a `lifetime` in seconds, and maybe a `ceiling`
//! and `scopedCeilings`. Its `grants`, if there are any, are all that it has,
//! or come on top of those in the policy if `supplement` is true. All of them
//! are in the form of [`super::policy`]. A service gets them from its own
//! mapping of the credentials, and the peer's credentials say them as they are.
//!
//! The requests of a client are in [`super::advice`].
//!
//! A peer is never told what is expected of it. To any request it may answer
//! with `outOfScope` and a reason, and then the limits here decide whether the
//! request was.

use crate::process::Process;
use serde_json::{Value, json};
use std::io;

/// The version of the exchange above.
pub const VERSION: u64 = 2;

/// What every peer of a kind has to cover, whatever it says of itself.
pub struct Profile {
    pub name: &'static str,
    capabilities: &'static [&'static str],
}

pub const SERVER: Profile = Profile {
    name: "server",
    capabilities: &[
        "enforcement",
        "own-grants",
        "projection",
        "scoped-claims",
        "revisions",
        "field-guards",
        "grpc",
        "http",
    ],
};

pub const CLIENT: Profile = Profile {
    name: "client",
    capabilities: &[
        "single",
        "multi",
        "stateless",
        "field-guards",
        "descriptors",
        "manifest",
    ],
};

/// The largest message that every peer has to take. It is what gRPC allows
/// unless a server is told otherwise.
pub const MESSAGE_BYTES: usize = 4 << 20;

pub trait Peer {
    fn ask(&mut self, request: &Value) -> io::Result<Value>;
}

/// Checks that this is a peer of that kind, and returns its name.
pub fn meet(peer: &mut dyn Peer, profile: &Profile) -> io::Result<String> {
    let answer = peer.ask(&json!({ "hello": {} }))?;
    let hello = &answer["hello"];
    let name = hello["name"].as_str().unwrap_or("the peer");
    if hello["version"] != VERSION || hello["profile"] != profile.name {
        let text = format!(
            "{name} is no {} of version {VERSION}: {hello}",
            profile.name
        );
        return Err(io::Error::other(text));
    }
    let covered: Vec<_> = hello["capabilities"]
        .as_array()
        .into_iter()
        .flatten()
        .collect();
    for capability in profile.capabilities {
        if !covered.iter().any(|one| *one == capability) {
            return Err(io::Error::other(format!(
                "{name} does not cover {capability}"
            )));
        }
    }
    Ok(name.into())
}

/// How a peer of this kind introduces itself.
pub fn hello(name: &str, profile: &Profile) -> Value {
    json!({ "hello": {
        "name": name, "version": VERSION, "profile": profile.name, "capabilities": profile.capabilities,
    } })
}

/// A peer in a process of its own.
impl Peer for Process {
    fn ask(&mut self, request: &Value) -> io::Result<Value> {
        self.send(request.to_string());
        let line = self.answer().map_err(io::Error::other)?;
        serde_json::from_str(&line).map_err(io::Error::other)
    }
}
