//! The ways in which callers of the library prove who they are. Each ends in
//! facts, and none says what anybody may do.

use crate::access::{Delegated, Facts, Local, Machine, Membership, Person};
use authz_tonic::{Authenticator, Cause, Clock, Credentials, Failure, digest, document};
use jsonwebtoken::{Algorithm, DecodingKey, Validation};
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::sync::{Arc, PoisonError, RwLock};
use std::time::{Duration, UNIX_EPOCH};

/// How long an answer may be kept that was given to a caller whose credentials
/// have no end of their own.
const LIFETIME: Duration = Duration::from_secs(3600);

/// Begins every key of a machine.
pub const MACHINE_PREFIX: &str = "machine-";

/// Knows what its tokens stand for. A service asks its identity provider here,
/// for example by token introspection (RFC 7662).
pub trait Issuer: Send + Sync {
    /// Returns `None` for a token that the issuer does not know, or has ended. It
    /// is given the digest, so that it need not keep any token.
    fn look_up(&self, digest: &str) -> Result<Option<Facts>, Cause>;
}

/// Accepts tokens that say nothing by themselves. It asks the issuer at every
/// call, so that a sign-out or a lost membership counts at once.
pub struct Opaque {
    pub issuer: Arc<dyn Issuer>,
    /// Begins every token of this issuer, so that no other is asked.
    pub prefix: &'static str,
    /// Whether browsers have such a token in their cookie.
    pub cookie: bool,
}

impl Authenticator<Facts> for Opaque {
    fn authenticate(&self, credentials: &Credentials) -> Result<Option<Facts>, Failure> {
        let token = match credentials {
            Credentials::Bearer(token) => token,
            Credentials::Cookie(token) if self.cookie => token,
            _ => return Ok(None),
        };
        if !token.starts_with(self.prefix) {
            return Ok(None);
        }
        let facts = self
            .issuer
            .look_up(&digest(token))
            .map_err(Failure::Fault)?;
        let facts = facts.ok_or_else(|| Failure::unauthenticated("the issuer does not know it"))?;
        Ok(Some(facts))
    }
}

/// Stands in for an identity provider in a demonstration and in tests. What it
/// says can change at any time.
#[derive(Default)]
pub struct Directory(RwLock<BTreeMap<String, Facts>>);

impl Directory {
    /// Has a token stand for these facts from now on.
    pub fn sign_in(&self, token: &str, facts: Facts) {
        let mut known = self.0.write().unwrap_or_else(PoisonError::into_inner);
        known.insert(digest(token), facts);
    }

    /// Ends what a token stands for.
    pub fn sign_out(&self, token: &str) {
        let mut known = self.0.write().unwrap_or_else(PoisonError::into_inner);
        known.remove(&digest(token));
    }
}

impl Issuer for Directory {
    fn look_up(&self, digest: &str) -> Result<Option<Facts>, Cause> {
        let known = self.0.read().unwrap_or_else(PoisonError::into_inner);
        Ok(known.get(digest).cloned())
    }
}

/// Accepts tokens that let an agent act for a person. The identity provider
/// signs them, so nobody is asked. Each has the facts of the sign-in at which the
/// person agreed, and is short-lived for that reason.
pub struct Agents {
    pub issuer: String,
    pub audience: String,
    /// The public Ed25519 key of the issuer.
    pub key: [u8; 32],
}

/// The claims of a token exchange (RFC 8693), and the two that the provider adds
/// for the library.
#[derive(Deserialize)]
struct Claims {
    exp: u64,
    jti: String,
    sub: String,
    #[serde(deserialize_with = "document::fields")]
    act: Actor,
    /// What the person has agreed to, with spaces between. Without it, a token
    /// would be for all that the person can do.
    scope: String,
    #[serde(default)]
    amr: Vec<String>,
    #[serde(default, deserialize_with = "document::objects")]
    memberships: Vec<Membership>,
    #[serde(default)]
    teams: Vec<String>,
    /// These limit who may use a token (RFC 7800) and what for (RFC 9396). The
    /// provider sends neither, and nothing here could enforce them.
    cnf: Option<Value>,
    authorization_details: Option<Value>,
}

#[derive(Deserialize)]
struct Actor {
    sub: String,
}

impl Authenticator<Facts> for Agents {
    fn authenticate(&self, credentials: &Credentials) -> Result<Option<Facts>, Failure> {
        // The provider's signed tokens are the only ones with dots.
        let token = match credentials {
            Credentials::Bearer(token) if token.matches('.').count() == 2 => token,
            _ => return Ok(None),
        };
        let refused =
            |error: jsonwebtoken::errors::Error| Failure::unauthenticated(&error.to_string());
        let mut validation = Validation::new(Algorithm::EdDSA);
        validation.set_issuer(&[&self.issuer]);
        validation.set_audience(&[&self.audience]);
        validation.set_required_spec_claims(&["iss", "aud", "sub", "exp"]);
        validation.leeway = 0;
        validation.validate_nbf = true;
        let key = DecodingKey::from_ed_der(&self.key);
        let token = jsonwebtoken::decode::<Claims>(token, &key, &validation).map_err(refused)?;
        let (header, claims) = (token.header, token.claims);
        if header.crit.is_some() || claims.cnf.is_some() || claims.authorization_details.is_some() {
            return Err(Failure::unauthenticated(
                "the token has a limit that the library cannot keep",
            ));
        }
        if [&claims.sub, &claims.jti, &claims.act.sub]
            .iter()
            .any(|text| text.is_empty())
        {
            return Err(Failure::unauthenticated(
                "a delegated token names a person, an agent and itself",
            ));
        }
        let expiry = UNIX_EPOCH.checked_add(Duration::from_secs(claims.exp));
        let expiry = expiry.ok_or_else(|| Failure::unauthenticated("no clock has that end"))?;
        Ok(Some(Facts::Delegated(Delegated {
            expiry,
            agent: claims.act.sub,
            consent: claims.jti,
            scopes: claims.scope.split_whitespace().map(String::from).collect(),
            person: Person {
                subject: claims.sub,
                memberships: claims.memberships,
                teams: claims.teams,
                second_factor: claims.amr.iter().any(|method| method == "mfa"),
            },
        })))
    }
}

/// Accepts the keys of the devices in the branches. Only the port that they use
/// has it in its chain.
pub struct Machines {
    branches: RwLock<BTreeMap<String, String>>,
    clock: Clock,
}

impl Machines {
    /// Knows nobody at first.
    pub fn new(clock: Clock) -> Self {
        Self {
            branches: RwLock::default(),
            clock,
        }
    }

    /// Replaces all that is known. It has the branch of each device by the digest of
    /// its key. A key that is not there any more is refused from then on.
    pub fn set(&self, branches: BTreeMap<String, String>) {
        *self
            .branches
            .write()
            .unwrap_or_else(PoisonError::into_inner) = branches;
    }
}

impl Authenticator<Facts> for Machines {
    fn authenticate(&self, credentials: &Credentials) -> Result<Option<Facts>, Failure> {
        let key = match credentials {
            Credentials::Bearer(token) if token.starts_with(MACHINE_PREFIX) => digest(token),
            _ => return Ok(None),
        };
        let branches = self.branches.read().unwrap_or_else(PoisonError::into_inner);
        let branch = branches.get(&key).cloned();
        let branch = branch.ok_or_else(|| Failure::unauthenticated("no such machine"))?;
        let expiry = (self.clock)() + LIFETIME;
        Ok(Some(Facts::Machine(Machine {
            expiry,
            branch,
            key,
        })))
    }
}

/// Accepts whoever brings no credentials. It belongs into the chain of a server
/// that nobody but its own computer can reach.
pub struct Operator(pub Clock);

impl Authenticator<Facts> for Operator {
    fn authenticate(&self, credentials: &Credentials) -> Result<Option<Facts>, Failure> {
        let expiry = (self.0)() + LIFETIME;
        Ok((*credentials == Credentials::None).then_some(Facts::Local(Local { expiry })))
    }
}
