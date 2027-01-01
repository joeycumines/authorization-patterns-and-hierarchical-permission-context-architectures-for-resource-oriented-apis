//! Puts the library server together: who its callers can be, what they come to,
//! and the handlers.

use crate::access::{self, Bindings, Facts};
use crate::api::API;
use crate::credentials::{Agents, Issuer, Machines, Opaque, Operator};
use crate::library::{Library, roster};
use crate::store::Store;
use authz_tonic::{Cause, Chain, Clock, Deployment, Server, Service};
use sha2::{Digest, Sha256};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

/// What a server cannot find out by itself. Every way to authenticate that is
/// missing here is one that the server does not accept.
pub struct Config {
    pub store: Arc<Store>,
    pub clock: Clock,
    /// Knows the sessions of people.
    pub provider: Option<Arc<dyn Issuer>>,
    /// Knows those of the catalogue that the library has had before.
    pub former: Option<Arc<dyn Issuer>>,
    /// Accepts agents that act for somebody.
    pub agents: Option<Arc<Agents>>,
    /// Knows the devices of the branches. They can use the gRPC port only.
    pub machines: Option<Arc<Machines>>,
    /// Makes whoever brings no credentials the operator, and has the server take
    /// calls from its own computer only.
    pub is_local: bool,
}

/// The library server.
pub struct App {
    pub service: Arc<Service<Library, Facts>>,
    config: Config,
    release: String,
    publishing: Mutex<()>,
}

impl App {
    /// Prepares a server. It refuses every call until [`App::publish`] has given it
    /// the first bindings.
    pub fn new(config: Config) -> Result<Self, Cause> {
        let library = Library(Arc::clone(&config.store));
        let service = Service::new(library, &API, roster(), Arc::clone(&config.clock))?;
        // The tables of the release are wrong for everybody or for nobody, so it is
        // better not to start.
        access::check(|grants| service.check(access::policy(), grants))?;
        Ok(Self {
            service: Arc::new(service),
            config,
            release: program()?,
            publishing: Mutex::default(),
        })
    }

    /// The ways to authenticate on a port, in their order. An agent's token says
    /// who it is for, so it comes before a session. No credentials at all come last.
    fn chain(&self, is_native: bool) -> Chain<Facts> {
        let config = &self.config;
        let mut chain: Chain<Facts> = Vec::new();
        if let Some(agents) = &config.agents {
            chain.push(Arc::<Agents>::clone(agents));
        }
        if let Some(provider) = &config.provider {
            chain.push(Arc::new(Opaque {
                issuer: Arc::clone(provider),
                prefix: "session-",
                cookie: true,
            }));
        }
        if let Some(former) = &config.former {
            chain.push(Arc::new(Opaque {
                issuer: Arc::clone(former),
                prefix: "former-",
                cookie: false,
            }));
        }
        if let (true, Some(machines)) = (is_native, &config.machines) {
            chain.push(Arc::<Machines>::clone(machines));
        }
        if config.is_local {
            chain.push(Arc::new(Operator(Arc::clone(&config.clock))));
        }
        chain
    }

    /// The ports of this server.
    pub fn server(&self, grace: Duration) -> Server<Library, Facts> {
        Server {
            service: Arc::clone(&self.service),
            native: self.chain(true),
            web: self.chain(false),
            grace,
            is_local: self.config.is_local,
        }
    }

    /// Stores bindings and puts them into force, for all calls that begin after it
    /// and for every open stream. If anything is wrong with them, those before stay.
    pub fn publish(&self, document: &str) -> Result<(), Cause> {
        // The bindings with the higher revision have to be those that stay.
        let _publishing = self
            .publishing
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let bindings = Bindings::read(document)?;
        bindings.check(|grants| self.service.check(access::policy(), grants))?;
        let revision = self.config.store.publish(&self.release, document)?;
        self.service.deploy(Deployment {
            policy: access::policy(),
            caller: Box::new(move |facts| {
                let (caller, ignored) = bindings.caller(facts)?;
                if !ignored.is_empty() {
                    let subject = &caller.subject;
                    tracing::warn!(subject, ?ignored, "facts about a caller have no effect");
                }
                Ok(caller)
            }),
            revision,
        })
    }
}

/// The digest of this executable. What callers come to depends on its tables and
/// on its code, so another one starts with a revision of its own.
fn program() -> Result<String, Cause> {
    let mut digest = Sha256::new();
    std::io::copy(
        &mut std::fs::File::open(std::env::current_exe()?)?,
        &mut digest,
    )?;
    let digest = digest.finalize();
    Ok(digest.iter().map(|byte| format!("{byte:02x}")).collect())
}
