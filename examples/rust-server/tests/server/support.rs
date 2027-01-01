//! A server on real ports, with the demo library.

use crate::client::{Client, connect};
pub use crate::client::{Raw, authorized};
use authz::server::ResolvedGrants;
use authz_tonic::{Cause, Clock, Deployment, digest, document};
use jsonwebtoken::{Algorithm, Header};
use library_server::access::{Bindings, Facts};
use library_server::api::proto::library::v1::{Book, GetBookRequest};
use library_server::app::{App, Config};
use library_server::credentials::{Agents, Directory, Machines};
use library_server::store::{Store, demo};
use prost::Message;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::ops::Deref;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use tokio::net::TcpListener;
use tokio::sync::oneshot;
use tokio::task::JoinHandle;
use tonic::{Code, Status};
use tonic_types::StatusExt;

pub const LIBRARY: &str = "library.v1.LibraryService";
pub const POLICY: &str = include_str!("../../../../tests/fixtures/library.policy.json");
const MAPPING: &str = include_str!("../../../../tests/fixtures/library.mapping.json");
pub const FICTION: &str = "branches/north/shelves/fiction";
pub const RARE: &str = "branches/north/shelves/rare";
pub const SOUTH: &str = "branches/south/shelves/fiction";
pub const HOUR: Duration = Duration::from_secs(3600);

const ISSUER: &str = "https://issuer.example";
const AUDIENCE: &str = "https://library.example";
/// The first key pair of the test vectors of RFC 8032.
pub const SECRET: &str = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
const PUBLIC: &str = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a";

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

pub fn public_key() -> Vec<u8> {
    unhex(PUBLIC)
}

/// What every server of the library is tested with: who can sign in, what the
/// library gives to teams, and what callers come to.
pub fn mapping() -> Value {
    serde_json::from_str(MAPPING).unwrap()
}

/// The bindings that the library begins with.
pub fn bindings() -> String {
    mapping()["bindings"].to_string()
}

pub struct Running {
    pub app: App,
    pub store: Arc<Store>,
    /// Where callers sign in, and where their facts change.
    pub provider: Arc<Directory>,
    pub machines: Arc<Machines>,
    /// How many seconds the clock of the server is ahead.
    pub ahead: Arc<AtomicU64>,
    client: Client,
    grpc: String,
    directory: PathBuf,
    stop: Option<oneshot::Sender<()>>,
    done: Option<JoinHandle<()>>,
}

impl Deref for Running {
    type Target = Client;

    fn deref(&self) -> &Client {
        &self.client
    }
}

impl Running {
    /// The demo library, with everybody signed in and the bindings in force.
    pub async fn start() -> Self {
        let running = Self::prepare(|_| {}).await;
        running.app.publish(&bindings()).unwrap();
        running
    }

    /// The same without bindings, so that nothing is allowed yet.
    pub async fn prepare(change: impl FnOnce(&mut Config)) -> Self {
        let mut random = [0; 8];
        getrandom::fill(&mut random).unwrap();
        let name = format!("library-{:016x}", u64::from_ne_bytes(random));
        let directory = std::env::temp_dir().join(name);
        std::fs::create_dir(&directory).unwrap();
        let running = Self::on(directory, change).await;
        running.store.fill(&demo()).unwrap();
        running
    }

    /// Another server on the same database.
    pub async fn beside(&self) -> Self {
        Self::on(self.directory.clone(), |_| {}).await
    }

    async fn on(directory: PathBuf, change: impl FnOnce(&mut Config)) -> Self {
        let store = Store::open(directory.join("library.db")).unwrap();
        let ahead = Arc::new(AtomicU64::new(0));
        let clock: Clock = {
            let ahead = Arc::clone(&ahead);
            Arc::new(move || SystemTime::now() + Duration::from_secs(ahead.load(Ordering::Relaxed)))
        };
        let machines = Arc::new(Machines::new(Arc::clone(&clock)));
        machines.set(BTreeMap::from([(
            digest("machine-north"),
            "north".to_owned(),
        )]));
        let provider = Arc::new(Directory::default());
        for (token, facts) in mapping()["signIns"].as_object().unwrap() {
            provider.sign_in(
                token,
                Facts::read(&facts.to_string(), SystemTime::now() + HOUR).unwrap(),
            );
        }
        let mut config = Config {
            store: Arc::clone(&store),
            clock,
            provider: Some(Arc::<Directory>::clone(&provider)),
            former: Some(Arc::<Directory>::clone(&provider)),
            agents: Some(Arc::new(Agents {
                issuer: ISSUER.into(),
                audience: AUDIENCE.into(),
                key: public_key().try_into().unwrap(),
            })),
            machines: Some(Arc::clone(&machines)),
            is_local: false,
        };
        change(&mut config);
        let app = App::new(config).unwrap();
        let server = app.server(Duration::from_secs(5));
        let native = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let web = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let grpc = format!("http://{}", native.local_addr().unwrap());
        let url = format!("http://{}", web.local_addr().unwrap());
        let (stop, stopped) = oneshot::channel();
        let done = tokio::spawn(async move {
            let stop = async { drop(stopped.await) };
            server.serve(native, web, stop).await.unwrap();
        });
        Self {
            app,
            store,
            provider,
            machines,
            ahead,
            client: Client::new(&grpc, url),
            grpc,
            directory,
            stop: Some(stop),
            done: Some(done),
        }
    }

    /// Has a token stand for other facts from now on.
    pub fn sign_in(&self, token: &str, facts: &Value, lifetime: Duration) {
        let facts = Facts::read(&facts.to_string(), SystemTime::now() + lifetime).unwrap();
        self.provider.sign_in(token, facts);
    }

    /// Has a policy say what every subject holds, instead of the library's own
    /// mapping. With that, a test can try what no mapping here comes to.
    pub fn rule(&self, policy: &str) -> Result<(), Cause> {
        let revision = self.store.publish("a test", policy)?;
        self.app.service.deploy(Deployment {
            policy: document::policy(policy)?,
            caller: Box::new(|facts| {
                let (mut caller, _) = Bindings::default().caller(facts)?;
                caller.grants = ResolvedGrants::Supplement(Vec::new());
                caller.scoped_ceilings.clear();
                Ok(caller)
            }),
            revision,
        })
    }

    /// Changes the database behind the back of the server.
    pub fn meddle(&self, sql: &str) {
        let database = self.directory.join("library.db");
        let connection = rusqlite::Connection::open(database).unwrap();
        connection.execute_batch(sql).unwrap();
    }

    /// Makes the calls that follow as another client, with its own connection.
    pub fn reconnect(&mut self) {
        self.client.channel = connect(&self.grpc);
    }

    /// Stops the server and waits until every call has ended.
    pub async fn stop(&mut self) {
        drop(self.stop.take());
        if let Some(done) = self.done.take() {
            done.await.unwrap();
        }
    }

    pub async fn call<R: Message + Default>(
        &self,
        token: &str,
        method: &str,
        request: &impl Message,
    ) -> Result<R, Status> {
        let response = self
            .raw(
                token,
                &format!("{LIBRARY}/{method}"),
                request.encode_to_vec(),
            )
            .await?;
        Ok(R::decode(&*response).unwrap())
    }

    /// The title of a book, seen by somebody who sees them all.
    pub async fn title(&self, name: &str) -> Option<String> {
        match self
            .call::<Book>(
                "session-ben",
                "GetBook",
                &GetBookRequest { name: name.into() },
            )
            .await
        {
            Ok(book) => Some(book.title),
            Err(status) if status.code() == Code::NotFound => None,
            Err(status) => panic!("{status}"),
        }
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        // The server ends with the runtime of its test.
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

/// A token for an agent of ada, who manages a branch and has agreed to reading,
/// with other claims than usual.
pub fn delegated(change: &Value) -> String {
    let mut claims = ada_agrees();
    for (claim, value) in change.as_object().into_iter().flatten() {
        if value.is_null() {
            claims.as_object_mut().unwrap().remove(claim);
        } else {
            claims[claim] = value.clone();
        }
    }
    sign(&claims, SECRET)
}

pub fn ada_agrees() -> Value {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    json!({
        "iss": ISSUER, "aud": AUDIENCE, "exp": now.as_secs() + 600, "jti": "1", "sub": "ada",
        "act": { "sub": "helper" }, "scope": "books.read", "amr": ["pwd", "mfa"],
        "memberships": [{ "branch": "north", "role": "manager", "plan": "full" }],
    })
}

pub fn sign(claims: &Value, secret: &str) -> String {
    sign_as(&Header::new(Algorithm::EdDSA), claims, secret)
}

pub fn sign_as(header: &Header, claims: &Value, secret: &str) -> String {
    let mut key = unhex("302e020100300506032b657004220420");
    key.extend(unhex(secret));
    let key = jsonwebtoken::EncodingKey::from_ed_der(&key);
    jsonwebtoken::encode(header, claims, &key).unwrap()
}

/// What a client can depend on in an error.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Refusal {
    pub code: Code,
    pub message: String,
    pub reason: String,
    pub permission: String,
    pub resource: String,
}

impl Refusal {
    fn new(code: Code, message: &str, reason: &str) -> Self {
        Self {
            code,
            message: message.into(),
            reason: reason.into(),
            permission: String::new(),
            resource: String::new(),
        }
    }
}

pub fn denied(permission: &str, resource: &str) -> Refusal {
    let what = if permission.is_empty() {
        "Permission".into()
    } else {
        format!("Permission '{permission}'")
    };
    let message = if resource.is_empty() {
        format!("{what} denied (or the resource might not exist).")
    } else {
        format!("{what} denied on resource '{resource}' (or it might not exist).")
    };
    Refusal {
        permission: permission.into(),
        resource: resource.into(),
        ..Refusal::new(Code::PermissionDenied, &message, "PERMISSION_DENIED")
    }
}

/// The only error of this code that does not say more.
pub fn refused(code: Code) -> Refusal {
    let (message, reason) = match code {
        Code::InvalidArgument => ("Invalid argument.", "INVALID_ARGUMENT"),
        Code::NotFound => ("Resource not found.", "NOT_FOUND"),
        Code::AlreadyExists => ("Resource already exists.", "ALREADY_EXISTS"),
        Code::FailedPrecondition => ("Failed precondition.", "FAILED_PRECONDITION"),
        Code::Unimplemented => ("Method not implemented.", "UNIMPLEMENTED"),
        Code::ResourceExhausted => ("Too much was sent.", "RESOURCE_EXHAUSTED"),
        Code::Unauthenticated => ("Not authenticated.", "UNAUTHENTICATED"),
        Code::Unavailable => ("Service unavailable.", "UNAVAILABLE"),
        Code::Internal => ("Authorization unavailable.", "AUTHORIZATION_ERROR"),
        _ => panic!("{code:?} says more, or is not used"),
    };
    Refusal::new(code, message, reason)
}

pub fn refusal(status: &Status) -> Refusal {
    let info = status
        .get_details_error_info()
        .expect("every error has one");
    assert_eq!(info.domain, "library.example");
    let field = |name: &str| info.metadata.get(name).cloned().unwrap_or_default();
    Refusal {
        code: status.code(),
        message: status.message().into(),
        reason: info.reason.clone(),
        permission: field("permission"),
        resource: field("resource"),
    }
}

/// Reads an error in the form of AIP-193.
pub fn refusal_of(status: u16, body: &Value) -> Refusal {
    let error = &body["error"];
    assert_eq!(error["code"], status, "{body}");
    let [info] = &error["details"].as_array().expect("details")[..] else {
        panic!("{body}")
    };
    assert_eq!(info["@type"], "type.googleapis.com/google.rpc.ErrorInfo");
    assert_eq!(info["domain"], "library.example");
    let text = |value: &Value| value.as_str().unwrap_or_default().to_owned();
    Refusal {
        code: code_of(&text(&error["status"])),
        message: text(&error["message"]),
        reason: text(&info["reason"]),
        permission: text(&info["metadata"]["permission"]),
        resource: text(&info["metadata"]["resource"]),
    }
}

/// The code of this name in `google.rpc.Code`.
pub fn code_of(name: &str) -> Code {
    (1..=16)
        .map(Code::from_i32)
        .find(|code| format!("{code:?}").eq_ignore_ascii_case(&name.replace('_', "")))
        .expect("a code")
}

/// The shared policy with other grants.
pub fn policy_with(change: impl FnOnce(&mut Vec<Value>)) -> String {
    let mut policy: Value = serde_json::from_str(POLICY).unwrap();
    change(policy["grants"].as_array_mut().unwrap());
    policy.to_string()
}
