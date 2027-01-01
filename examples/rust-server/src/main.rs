//! Serves the example library by gRPC and by HTTP.
//!
//! ```text
//! library-server --demo ../../tests/fixtures/library.mapping.json
//! ```
//!
//! With `--demo` the library has a few books, and the people in the file are
//! signed in with the tokens that it names, as in "Authorization: Bearer
//! session-ada". What they can do follows from what the file says about them and
//! from its bindings.
//!
//! Otherwise the bindings come from a file of their own, and callers bring tokens
//! of an issuer or the keys of machines. With `--local` whoever can reach the
//! server is its operator. SIGHUP has the files of bindings and machines read
//! again.

use authz_tonic::{Cause, Clock, document};
use base64::prelude::{BASE64_STANDARD, Engine};
use library_server::access::Facts;
use library_server::app::{App, Config};
use library_server::credentials::{Agents, Directory, Issuer, Machines};
use library_server::store::{Store, demo};
use serde::Deserialize;
use serde_json::value::RawValue;
use std::collections::BTreeMap;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::{Duration, SystemTime};
use tokio::net::TcpListener;
use tokio::signal::unix::{SignalKind, signal};

const USAGE: &str = "\
library-server [--grpc ADDRESS] [--http ADDRESS] [--database FILE]
               (--demo FILE | --bindings FILE) [--machines FILE]
               [--issuer NAME --issuer-key KEY [--audience NAME]] [--local]

  --grpc        address of the gRPC port, 127.0.0.1:8081 if not given
  --http        address of the HTTP port, 127.0.0.1:8080 if not given; it has to be
                behind TLS unless it is local
  --database    file of the database, library.db if not given
  --bindings    JSON file with the roles of teams, as in
                {\"teams\": [{\"team\": \"inspectors\", \"role\": \"reader\", \"scope\": \"\"}]}
  --demo        JSON file with people to sign in and with bindings; it also replaces
                the contents by a few books
  --machines    JSON file with the branch of each machine by the SHA-256 of its key,
                as in {\"…\": \"north\"}
  --issuer      issuer of delegated tokens; none are accepted without one
  --issuer-key  Ed25519 public key of the issuer, in base64
  --audience    audience that a delegated token has to name,
                https://library.example if not given
  --local       take whoever brings no credentials for the operator, and calls from
                this computer only";

#[derive(Default)]
struct Settings {
    values: BTreeMap<String, String>,
    is_local: bool,
}

impl Settings {
    fn read(mut arguments: impl Iterator<Item = String>) -> Result<Self, Cause> {
        const WITH_VALUES: [&str; 9] = [
            "--grpc",
            "--http",
            "--database",
            "--bindings",
            "--demo",
            "--machines",
            "--issuer",
            "--issuer-key",
            "--audience",
        ];
        let mut settings = Self::default();
        while let Some(argument) = arguments.next() {
            if argument == "--local" {
                settings.is_local = true;
            } else if WITH_VALUES.contains(&argument.as_str()) {
                let value = arguments.next();
                let value = value.ok_or_else(|| format!("{argument} needs a value"))?;
                settings.values.insert(argument, value);
            } else {
                return Err(format!("{argument} is not known\n\n{USAGE}").into());
            }
        }
        if settings.value("--demo").is_some() == settings.value("--bindings").is_some() {
            return Err(format!("either --demo or --bindings has to be given\n\n{USAGE}").into());
        }
        Ok(settings)
    }

    fn value(&self, name: &str) -> Option<&str> {
        self.values.get(name).map(String::as_str)
    }

    fn agents(&self) -> Result<Option<Arc<Agents>>, Cause> {
        let key = self.value("--issuer-key").unwrap_or_default();
        let Some(issuer) = self.value("--issuer") else {
            return Ok(None);
        };
        let key = BASE64_STANDARD.decode(key).ok();
        let key = key.and_then(|key| key.try_into().ok());
        let key = key.ok_or("--issuer-key is not an Ed25519 public key in base64")?;
        let audience = self.value("--audience");
        Ok(Some(Arc::new(Agents {
            issuer: issuer.to_owned(),
            audience: audience.unwrap_or("https://library.example").to_owned(),
            key,
        })))
    }
}

/// What the server reads when it starts and again at each SIGHUP.
struct Files {
    app: App,
    /// Has the bindings, or a demonstration with bindings in it.
    bindings: String,
    is_demo: bool,
    machines: Option<(String, Arc<Machines>)>,
}

impl Files {
    /// A file that is not valid leaves in force what was there before, and does not
    /// keep the other from being read.
    fn load(&self) -> Result<(), Cause> {
        let machines = match &self.machines {
            Some((path, machines)) => {
                let keys = read(path, |text| Ok(serde_json::from_str::<Keys>(text)?));
                keys.map(|Keys(keys)| machines.set(keys.into_iter().collect()))
            }
            None => Ok(()),
        };
        match (self.publish(), machines) {
            (Err(one), Err(other)) => Err(format!("{one}; {other}").into()),
            (bindings, machines) => bindings.and(machines),
        }
    }

    fn publish(&self) -> Result<(), Cause> {
        read(&self.bindings, |text| {
            if self.is_demo {
                let demo: Demo = document::object(text)?;
                return self.app.publish(demo.bindings.get());
            }
            self.app.publish(text)
        })
    }
}

/// The branch of each machine by the digest of its key.
#[derive(Deserialize)]
struct Keys(#[serde(deserialize_with = "document::entries")] Vec<(String, String)>);

/// What a demonstration needs. Its file says more than this, for the tests.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Demo {
    bindings: Box<RawValue>,
    #[serde(deserialize_with = "document::entries")]
    sign_ins: Vec<(String, Box<RawValue>)>,
}

fn read<T>(path: &str, parse: impl FnOnce(&str) -> Result<T, Cause>) -> Result<T, Cause> {
    let read = || parse(&std::fs::read_to_string(path)?);
    read().map_err(|error| format!("{path}: {error}").into())
}

/// Fills the library and signs in the people of a file for a day. A directory in
/// memory stands in for their identity provider.
fn demonstrate(path: &str, store: &Arc<Store>) -> Result<Arc<dyn Issuer>, Cause> {
    store.fill(&demo())?;
    let directory = Directory::default();
    let demo: Demo = read(path, document::object)?;
    let expiry = SystemTime::now() + Duration::from_secs(24 * 3600);
    for (token, facts) in demo.sign_ins {
        let facts = Facts::read(facts.get(), expiry);
        let facts = facts.map_err(|error| format!("{path}: {token}: {error}"))?;
        directory.sign_in(&token, facts);
    }
    Ok(Arc::new(directory))
}

fn main() -> ExitCode {
    tracing_subscriber::fmt()
        .with_writer(std::io::stderr)
        .init();
    let run = || {
        let settings = Settings::read(std::env::args().skip(1))?;
        let runtime = tokio::runtime::Runtime::new()?;
        let served = runtime.block_on(serve(settings));
        // A call that was cut off can still wait for something, such as an identity
        // provider. It has no effect any more.
        runtime.shutdown_background();
        served
    };
    if let Err(error) = run() {
        eprintln!("library-server: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

async fn serve(settings: Settings) -> Result<(), Cause> {
    let clock: Clock = Arc::new(SystemTime::now);
    let store = Store::open(settings.value("--database").unwrap_or("library.db"))?;
    let demo = settings.value("--demo");
    let provider = demo.map(|path| demonstrate(path, &store)).transpose()?;
    let machines = settings.value("--machines");
    let machines = machines.map(|path| {
        let known = Arc::new(Machines::new(Arc::clone(&clock)));
        (path.to_owned(), known)
    });
    let app = App::new(Config {
        store,
        clock,
        former: provider.clone(),
        provider,
        agents: settings.agents()?,
        machines: machines.as_ref().map(|(_, known)| Arc::clone(known)),
        is_local: settings.is_local,
    })?;
    let server = app.server(Duration::from_secs(10));
    let files = Files {
        app,
        bindings: demo
            .or(settings.value("--bindings"))
            .unwrap_or_default()
            .to_owned(),
        is_demo: demo.is_some(),
        machines,
    };
    files.load()?;
    let native = TcpListener::bind(settings.value("--grpc").unwrap_or("127.0.0.1:8081")).await?;
    let web = TcpListener::bind(settings.value("--http").unwrap_or("127.0.0.1:8080")).await?;
    tracing::info!(grpc = %native.local_addr()?, http = %web.local_addr()?, "serving");
    let reload = tokio::spawn(reload(Arc::new(files), signal(SignalKind::hangup())?));
    let mut terminated = signal(SignalKind::terminate())?;
    let mut interrupted = signal(SignalKind::interrupt())?;
    let stop = async move {
        tokio::select! { _ = terminated.recv() => {}, _ = interrupted.recv() => {} }
    };
    let served = server.serve(native, web, stop).await;
    reload.abort();
    served
}

/// Reads the files again at each SIGHUP.
async fn reload(files: Arc<Files>, mut hangups: tokio::signal::unix::Signal) {
    while hangups.recv().await.is_some() {
        let files = Arc::clone(&files);
        let loaded = tokio::task::spawn_blocking(move || files.load()).await;
        match loaded.unwrap_or_else(|panicked| Err(panicked.into())) {
            Ok(()) => tracing::info!("the files are in force as they are now"),
            Err(error) => tracing::error!(%error, "not all files could be read again"),
        }
    }
}
