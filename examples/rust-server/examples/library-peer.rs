//! Runs the library's handlers on the same crate and ports as the library server,
//! for a program that checks them from the outside. It reads one JSON request on
//! each line and answers with one line.
//!
//! What differs is who says what a caller may do. Here the program that checks
//! does, with each call, so that it can try whatever a mapping could come to. The
//! mapping of the library server has tests of its own.
//!
//! A deployment has a policy and what the library holds. A call has the caller,
//! the method and the bytes of the message, or the HTTP request. The answer is
//! what the client of that port gets. The peer is not told what is expected, and
//! it states nothing but what the server did.

#[path = "../tests/server/client.rs"]
#[allow(dead_code)] // The tests of the server need more of it.
mod client;

use authz::freshness::Revision;
use authz::server::ResolvedGrants;
use authz_tonic::{
    Authenticator, Cause, Clock, Credentials, Deployment, Failure, MOST_BYTES, Server, Service,
    document, from_json,
};
use base64::prelude::{BASE64_STANDARD as BASE64, Engine};
use client::Client;
use http_body_util::BodyExt;
use library_server::api::{API, proto::google::rpc};
use library_server::library::{Library, roster};
use library_server::store::{Contents, Store};
use prost::Message;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::io::{BufRead, Write};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, SystemTime};
use tokio::net::TcpListener;
use tonic::Status;

/// That of the exchange described here.
const VERSION: u32 = 2;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
enum Request {
    Hello {},
    Deploy(Deploy),
    Call(Call),
}

/// Replaces the policy and, if there are shelves, all that the library holds.
#[derive(Deserialize)]
struct Deploy {
    /// The number of the policy in the store.
    #[serde(default)]
    revision: u64,
    #[serde(default)]
    policy: Value,
    shelves: Option<Vec<String>>,
    #[serde(default)]
    books: Vec<Value>,
}

/// Who calls. Its grants are those of the policy, or its own instead of them, or
/// both if it has a supplement.
#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
struct Caller {
    subject: String,
    /// How many seconds the credentials hold from now on. It says nothing about the
    /// caller's rights.
    #[serde(skip_serializing)]
    lifetime: u64,
    ceiling: Option<Value>,
    scoped_ceilings: Option<Value>,
    grants: Option<Value>,
    #[serde(default)]
    supplement: bool,
    #[serde(skip, default = "SystemTime::now")]
    since: SystemTime,
}

/// Has a message for the gRPC port, or a path for the HTTP port.
#[derive(Deserialize)]
struct Call {
    #[serde(default)]
    rpc: String,
    #[serde(default)]
    verb: String,
    #[serde(default)]
    path: String,
    #[serde(default)]
    body: String,
    caller: Caller,
    #[serde(default)]
    message: String,
}

/// Knows the last token that the peer has made.
#[derive(Default)]
struct Callers(Mutex<(String, Option<Caller>)>);

impl Authenticator<Caller> for Callers {
    fn authenticate(&self, credentials: &Credentials) -> Result<Option<Caller>, Failure> {
        let known = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let is_known = matches!(credentials, Credentials::Bearer(token) if *token == known.0);
        Ok(known.1.clone().filter(|_| is_known))
    }
}

/// Believes its caller. No service can have that mapping.
fn take(facts: &Caller) -> Result<authz_tonic::Caller, Cause> {
    let expiry = facts.since + Duration::from_secs(facts.lifetime);
    let mut caller = authz_tonic::Caller::new(&facts.subject, expiry);
    let own = facts.grants.as_ref();
    let own = own.map(|grants| document::grants(&grants.to_string()));
    let own = own.transpose()?;
    caller.grants = match own {
        Some(grants) if !facts.supplement => ResolvedGrants::Replace(grants),
        grants => ResolvedGrants::Supplement(grants.unwrap_or_default()),
    };
    if let Some(ceiling) = &facts.ceiling {
        caller.ceiling = document::ceiling(&ceiling.to_string())?;
    }
    if let Some(ceilings) = &facts.scoped_ceilings {
        caller.scoped_ceilings = document::scoped_ceilings(&ceilings.to_string())?;
    }
    Ok(caller)
}

/// One server and its clients.
struct Peer {
    store: Arc<Store>,
    service: Arc<Service<Library, Caller>>,
    callers: Arc<Callers>,
    client: Client,
    calls: u64,
}

#[tokio::main]
async fn main() -> Result<(), Cause> {
    let level = tracing::Level::ERROR;
    let log = tracing_subscriber::fmt().with_max_level(level);
    log.with_writer(std::io::stderr).init();
    let mut random = [0; 8];
    getrandom::fill(&mut random).map_err(|error| error.to_string())?;
    let name = format!("library-peer-{:016x}", u64::from_ne_bytes(random));
    let directory = std::env::temp_dir().join(name);
    std::fs::create_dir(&directory)?;
    let served = serve(Store::open(directory.join("library.db"))?).await;
    std::fs::remove_dir_all(&directory)?;
    served
}

async fn serve(store: Arc<Store>) -> Result<(), Cause> {
    let clock: Clock = Arc::new(SystemTime::now);
    let service = Service::new(Library(Arc::clone(&store)), &API, roster(), clock)?;
    let (service, callers) = (Arc::new(service), Arc::new(Callers::default()));
    let (native, web) = (
        TcpListener::bind("127.0.0.1:0").await?,
        TcpListener::bind("127.0.0.1:0").await?,
    );
    let grpc = format!("http://{}", native.local_addr()?);
    let mut peer = Peer {
        store,
        service: Arc::clone(&service),
        callers: Arc::clone(&callers),
        client: Client::new(&grpc, format!("http://{}", web.local_addr()?)),
        calls: 0,
    };
    let server = Server {
        service,
        native: vec![Arc::<Callers>::clone(&callers)],
        web: vec![callers],
        grace: Duration::ZERO,
        is_local: false,
    };
    let served = tokio::spawn(server.serve(native, web, std::future::pending()));
    let (stdin, mut stdout) = (std::io::stdin(), std::io::stdout());
    for line in stdin.lock().lines() {
        let answer = peer.answer(serde_json::from_str(&line?)?).await?;
        writeln!(stdout, "{answer}")?;
    }
    served.abort();
    Ok(())
}

impl Peer {
    async fn answer(&mut self, request: Request) -> Result<Value, Cause> {
        Ok(match request {
            Request::Hello {} => json!({ "hello": {
                "name": "rust-server", "profile": "server", "version": VERSION,
                "capabilities": [
                    "enforcement", "projection", "scoped-claims", "revisions", "field-guards",
                    "own-grants", "grpc", "http",
                ],
            } }),
            Request::Deploy(deploy) => self.deploy(deploy)?,
            Request::Call(call) => {
                let token = self.token(call.caller.clone());
                if call.path.is_empty() {
                    self.native(&token, &call).await?
                } else {
                    self.web(&token, &call).await?
                }
            }
        })
    }

    fn deploy(&self, deploy: Deploy) -> Result<Value, Cause> {
        if let Some(shelves) = deploy.shelves {
            let book = API
                .method("library.v1.LibraryService/GetBook")
                .ok_or("no books")?;
            let read = |json: &Value| from_json(book.output(), json.to_string().as_bytes());
            self.store.fill(&Contents {
                shelves,
                books: deploy.books.iter().map(read).collect::<Result<_, _>>()?,
                authors: Vec::new(),
            })?;
        }
        let revision = Revision::new("library", 1, deploy.revision)?;
        let put = || {
            self.service.deploy(Deployment {
                policy: document::policy(&deploy.policy.to_string())?,
                caller: Box::new(take),
                revision,
            })
        };
        Ok(match put() {
            Ok(()) => json!({}),
            Err(error) => json!({ "error": error.to_string() }),
        })
    }

    /// Returns credentials that the server knows this caller by.
    fn token(&mut self, caller: Caller) -> String {
        self.calls += 1;
        let token = self.calls.to_string();
        let mut known = self
            .callers
            .0
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *known = (token.clone(), Some(caller));
        token
    }

    async fn native(&self, token: &str, call: &Call) -> Result<Value, Cause> {
        let message = BASE64.decode(&call.message)?;
        if message.len() > MOST_BYTES {
            return Ok(json!({ "outOfScope": "gRPC takes no message of this size" }));
        }
        let answer = if call.rpc.ends_with("/WatchBook") {
            // The first message of the stream, or why there is none.
            match self.client.stream(token, &call.rpc, message).await {
                Ok(mut stream) => stream.message().await.map(Option::unwrap_or_default),
                Err(status) => Err(status),
            }
        } else {
            self.client.raw(token, &call.rpc, message).await
        };
        Ok(match answer {
            Ok(response) => json!({ "message": BASE64.encode(response) }),
            Err(status) => json!({ "status": BASE64.encode(encoded(&status)) }),
        })
    }

    async fn web(&self, token: &str, call: &Call) -> Result<Value, Cause> {
        let bearer = format!("Bearer {token}");
        let headers = [("authorization", bearer.as_str())];
        let response = self
            .client
            .send(&call.verb, &call.path, &headers, &call.body)
            .await;
        let code = response.status().as_u16();
        let (mut body, mut received) = (response.into_body(), Vec::new());
        let streams = code == 200 && call.path.ends_with(":watch");
        while let Some(frame) = body.frame().await {
            received.extend(frame?.into_data().unwrap_or_default());
            if streams && received.ends_with(b"\n") {
                break;
            }
        }
        Ok(json!({ "code": code, "body": String::from_utf8(received)? }))
    }
}

/// The `google.rpc.Status` of a failure.
fn encoded(status: &Status) -> Vec<u8> {
    if !status.details().is_empty() {
        return status.details().to_vec();
    }
    let status = rpc::Status {
        code: status.code().into(),
        message: status.message().to_owned(),
        details: Vec::new(),
    };
    status.encode_to_vec()
}
