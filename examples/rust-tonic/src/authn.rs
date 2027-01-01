use crate::{Cause, Clock, Failure, blocking};
use authz::freshness::Timestamp;
use authz::policy::{Ceiling, PolicyError, ScopedCeiling};
use authz::server::{CallerIdentity, ResolvedGrants};
use http::{HeaderMap, header};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fmt::Write;
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

/// What a caller sent to prove who it is.
#[derive(Clone, PartialEq, Eq)]
pub enum Credentials {
    /// The token of an `Authorization` header.
    Bearer(String),
    /// The session of a browser, in a cookie.
    Cookie(String),
    None,
}

/// Recognizes one kind of credentials, and returns what it has verified: who
/// calls, and nothing about permissions. The service has its own type `F` for
/// that.
///
/// It may wait, for example for an identity provider. It is asked at each call,
/// and again and again during a stream.
pub trait Authenticator<F>: Send + Sync {
    /// Returns `None` for credentials of another kind. An error for its own kind
    /// ends the search, so that no other authenticator accepts what this one has
    /// refused. Use [`Failure::unauthenticated`] for credentials that are not
    /// valid. Any other failure is a fault of the service.
    fn authenticate(&self, credentials: &Credentials) -> Result<Option<F>, Failure>;
}

/// The ways to authenticate on a port, in their order.
pub type Chain<F> = Vec<Arc<dyn Authenticator<F>>>;

/// A caller as the service's mapping makes it from verified facts.
///
/// A new one holds nothing. Everything that it is to hold is in `grants`, which
/// can also add to the assignments of the policy. See [`ResolvedGrants`].
pub struct Caller {
    pub subject: String,
    /// The agent that acts for the subject.
    pub agent: Option<String>,
    /// The end of the credentials.
    pub expiry: SystemTime,
    pub grants: ResolvedGrants,
    /// What these credentials can do at most.
    pub ceiling: Ceiling,
    /// What they can do at most at and below certain resources.
    pub scoped_ceilings: Vec<ScopedCeiling>,
}

impl Caller {
    pub fn new(subject: &str, expiry: SystemTime) -> Self {
        Self {
            subject: subject.to_owned(),
            agent: None,
            expiry,
            grants: ResolvedGrants::Replace(Vec::new()),
            ceiling: Ceiling::Unrestricted,
            scoped_ceilings: Vec::new(),
        }
    }

    /// Returns the caller for handlers, and for the crate.
    pub(crate) fn split(
        self,
        context: &str,
    ) -> Result<(Identity, authz::server::Caller), PolicyError> {
        let authority = authz::server::Caller::new(CallerIdentity {
            subject: &self.subject,
            subject_context_id: context,
        })?
        .with_grants(self.grants)
        .with_ceiling(self.ceiling)
        .with_scoped_ceilings(self.scoped_ceilings);
        let identity = Identity {
            subject: self.subject,
            agent: self.agent,
            expiry: self.expiry,
        };
        Ok((identity, authority))
    }
}

/// Who makes a call, for the handlers. What it may do is not for them to judge.
pub struct Identity {
    pub subject: String,
    /// The agent that acts for the subject.
    pub agent: Option<String>,
    pub expiry: SystemTime,
}

/// Somebody on the way through a call. The credentials stay, so that they can be
/// verified once more when the call takes long.
pub(crate) struct Visitor<F> {
    chain: Arc<Chain<F>>,
    credentials: Credentials,
    pub facts: F,
    /// Identifies the facts (§3.5).
    pub context: String,
    pub since: SystemTime,
}

impl<F: Serialize + Send + Sync + 'static> Visitor<F> {
    /// Looks the credentials up without holding up the port.
    pub async fn new(
        chain: Arc<Chain<F>>,
        credentials: Result<Credentials, Failure>,
        clock: &Clock,
    ) -> Result<Arc<Self>, Failure> {
        let (credentials, now) = (credentials?, clock());
        let verified = blocking(move || Self::verify(chain, credentials, now)).await;
        verified.map_err(unclear)
    }

    fn verify(
        chain: Arc<Chain<F>>,
        credentials: Credentials,
        now: SystemTime,
    ) -> Result<Arc<Self>, Failure> {
        for authenticator in chain.iter() {
            let known = authenticator.authenticate(&credentials)?;
            if let Some(facts) = known {
                let context = context_of(&facts).map_err(Failure::Unclear)?;
                return Ok(Arc::new(Self {
                    chain,
                    credentials,
                    facts,
                    context,
                    since: now,
                }));
            }
        }
        Err(Failure::unauthenticated(
            "no credentials that are known here",
        ))
    }

    /// Verifies the credentials once more. It waits.
    pub fn again(&self, now: SystemTime) -> Result<Arc<Self>, Failure> {
        let verified = Self::verify(Arc::clone(&self.chain), self.credentials.clone(), now);
        verified.map_err(unclear)
    }
}

/// Whatever goes wrong with credentials leaves open who calls.
fn unclear(failure: Failure) -> Failure {
    match failure {
        Failure::Fault(cause) => Failure::Unclear(cause),
        failure => failure,
    }
}

/// Identifies the facts about a caller. A client keeps what it was told for as
/// long as this is the same, so it is a digest of their JSON form, and all that
/// the mapping goes by has to be in that. Leave out the expiry with
/// `#[serde(skip)]`, or a session that is prolonged at each call would have a
/// client forget everything at each call.
pub(crate) fn context_of(facts: &impl Serialize) -> Result<String, Cause> {
    Ok(digest(&serde_json::to_string(facts)?)[..32].to_owned())
}

/// The SHA-256 of a text in hexadecimal. A secret is stored and looked up by it.
/// Secrets are random and long, so they need no slow hash.
pub fn digest(text: &str) -> String {
    let digest = Sha256::digest(text);
    digest.iter().fold(String::new(), |mut text, byte| {
        let _ = write!(text, "{byte:02x}");
        text
    })
}

/// Reads an `Authorization` header. There can be none. Two are refused, because
/// two readers could then see two callers, and so is any other scheme.
pub(crate) fn bearer(headers: &HeaderMap) -> Result<Option<String>, Failure> {
    let mut values = headers.get_all(header::AUTHORIZATION).iter();
    let (value, more) = (values.next(), values.next());
    let Some(value) = value else {
        return Ok(None);
    };
    let token = value.to_str().ok().and_then(|value| {
        let (scheme, token) = value.split_once(' ')?;
        (scheme.eq_ignore_ascii_case("Bearer") && !token.is_empty()).then(|| token.to_owned())
    });
    match (token, more) {
        (Some(token), None) => Ok(Some(token)),
        _ => Err(Failure::unauthenticated(
            "a header that has more than one reading",
        )),
    }
}

/// A time as the crate has it. What is out of its range has long expired.
pub(crate) fn timestamp(time: SystemTime) -> Timestamp {
    let since = time.duration_since(UNIX_EPOCH).unwrap_or_default();
    let seconds = i64::try_from(since.as_secs()).unwrap_or_default();
    Timestamp::new(seconds, since.subsec_nanos())
        .or_else(|| Timestamp::new(0, 0))
        .expect("the epoch is a time")
}
