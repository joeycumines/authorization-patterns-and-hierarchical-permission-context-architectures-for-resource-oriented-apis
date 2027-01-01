//! An application for the tests, with every method of the library, every book that
//! somebody asks for, and twelve of them on each shelf.

use authz::server::{Effect, PolicyOutcome, Ready};
use authz::{Name, Pattern};
use authz_tonic::{
    Access, Api, Application, Authenticator, Cause, Identity, NamedPolicy, Roster, Route, Row,
    Server, Service, Work, decided,
};
use prost::Message;
use prost_reflect::{DynamicMessage, ReflectMessage, Value};
use prost_types::FileDescriptorSet;
use std::net::SocketAddr;
use std::ops::ControlFlow;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, LazyLock};
use std::time::{Duration, SystemTime};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

/// How many books are on each shelf.
pub const BOOKS: usize = 12;

/// The API that all programs under `examples/` share, with all that it imports.
const DESCRIPTORS: &[u8] = include_bytes!("../../../rust-server/api.pb");

static API: LazyLock<Api> = LazyLock::new(|| api(DESCRIPTORS));

/// The same, but that a search sends its results on a stream.
static STREAMED: LazyLock<Api> = LazyLock::new(|| {
    let set = FileDescriptorSet::default().descriptor();
    let mut set = DynamicMessage::decode(set, DESCRIPTORS).unwrap();
    for file in parts(&mut set, "file") {
        for service in parts(file, "service") {
            for method in parts(service, "method") {
                if method.get_field_by_name("name").unwrap().as_str() == Some("SearchBooks") {
                    method.set_field_by_name("server_streaming", Value::Bool(true));
                }
            }
        }
    }
    api(&set.encode_to_vec())
});

fn api(descriptors: &[u8]) -> Api {
    Api::new(descriptors, LIBRARY, "library.options.v1").unwrap()
}

fn parts<'a>(
    of: &'a mut DynamicMessage,
    field: &str,
) -> impl Iterator<Item = &'a mut DynamicMessage> {
    let parts = of.get_field_by_name_mut(field).unwrap();
    let parts = parts.as_list_mut().unwrap().iter_mut();
    parts.map(|part| part.as_message_mut().unwrap())
}

pub const LIBRARY: &str = "library.v1.LibraryService";

/// Does nothing.
#[derive(Default)]
pub struct Stub {
    /// Whether the callers own none of the books any more.
    pub is_sold: AtomicBool,
}

impl Stub {
    fn row(&self, name: Name) -> Row {
        Row::new(name).with("book_owner", !self.is_sold.load(Ordering::SeqCst))
    }
}

impl Application for Stub {
    type Transaction = ();
    const PREDICATES: &'static [&'static str] = &["book_owner"];

    fn begin(&self, _: Access) -> Result<(), Cause> {
        Ok(())
    }

    fn commit(&self, (): ()) -> Result<(), Cause> {
        Ok(())
    }

    fn find(
        &self,
        (): &mut (),
        _: &Identity,
        names: &[Name],
        _: &[String],
    ) -> Result<Vec<Row>, Cause> {
        Ok(names.iter().cloned().map(|name| self.row(name)).collect())
    }

    fn matching(
        &self,
        (): &mut (),
        _: &Identity,
        pattern: &Pattern,
        _: &[String],
    ) -> Result<Vec<Row>, Cause> {
        let book = |i| format!("branches/north/shelves/fiction/books/{i}").parse();
        let books = (0..BOOKS).map(book).collect::<Result<Vec<Name>, _>>()?;
        let found = books.into_iter().filter(|book| pattern.matches(book));
        Ok(found.map(|name| self.row(name)).collect())
    }

    fn record(&self, (): &mut (), _: &Identity, _: &str, _: &[Effect]) -> Result<(), Cause> {
        Ok(())
    }
}

type Call<'a, 'b> = &'a mut Work<'b, Stub>;
type Answer<T> = Result<T, authz_tonic::Failure>;

pub fn stub(rpc: &'static str) -> Route<Stub> {
    Route::read(rpc, |_: Call, (), _: &Ready| Ok(()))
}

pub fn named(name: &str) -> &'static str {
    Box::leak(format!("{LIBRARY}/{name}").into_boxed_str())
}

pub fn follow(rpc: &'static str) -> Route<Stub> {
    follow_with(rpc, || ControlFlow::Continue(Vec::new()))
}

type Messages = Vec<Vec<u8>>;

/// Each of the messages has a text in its field with the number 1.
pub fn follow_with(
    rpc: &'static str,
    turn: fn() -> ControlFlow<Messages, Messages>,
) -> Route<Stub> {
    let handler = move |_: Call, (), _: &Ready, (): &mut ()| -> Answer<_> { Ok(turn()) };
    Route::follow(rpc, |(): &()| None, handler)
}

/// A search that sends each book in a message of its own.
pub fn search(rpc: &'static str, book: fn(&Name) -> Vec<u8>) -> Route<Stub> {
    let handler = move |_: Call, (), ready: &Ready, (): &mut ()| -> Answer<_> {
        let books = ready.selected().iter().map(book);
        Ok(ControlFlow::Break(books.collect::<Messages>()))
    };
    Route::follow(rpc, |(): &()| None, handler).filtered()
}

/// Serves one method in another way.
pub fn replace(roster: &mut Roster<Stub>, route: Route<Stub>) {
    roster.routes.retain(|other| other.rpc() != route.rpc());
    roster.routes.push(route);
}

pub fn collect(rpc: &'static str) -> Route<Stub> {
    Route::collect(rpc, |_: Call, _: Vec<()>| Ok(()))
}

pub fn refuse(_: &mut Work<'_, Stub>, _: authz::request::Call<'_>) -> Answer<PolicyOutcome> {
    Ok(decided(false, None))
}

/// Every method of the API with a handler that does nothing.
fn roster() -> Roster<Stub> {
    let unary = [
        "GetBook",
        "ListBooks",
        "CreateBook",
        "UpdateBook",
        "DeleteBook",
        "BatchGetBooks",
    ];
    let more = ["BatchUpdateBooks", "MoveBook", "GetAuthor"];
    let mut routes: Vec<_> = unary
        .into_iter()
        .chain(more)
        .map(|name| stub(named(name)))
        .collect();
    routes.push(stub(named("SearchBooks")).filtered());
    routes.push(stub(named("LendBooks")).failing(|_: Call, (), _| Ok(Vec::new())));
    routes.push(follow(named("WatchBook")));
    routes.push(collect(named("ImportBooks")));
    routes.push(stub("library.v1.StockService/ReportStock"));
    routes.push(stub("google.longrunning.Operations/GetOperation"));
    routes.push(stub("google.longrunning.Operations/CancelOperation"));
    let names = [
        "author_or_editor",
        "book_importer",
        "branch_controller",
        "operation_creator",
    ];
    let policies = names.map(|name| (name, refuse as NamedPolicy<Stub>));
    Roster {
        routes,
        policies: policies.into(),
    }
}

pub fn service<F>(change: impl FnOnce(&mut Roster<Stub>)) -> Result<Service<Stub, F>, Cause>
where
    F: serde::Serialize + Clone + Send + Sync + 'static,
{
    serving(&API, change)
}

/// The service if a search sends its results on a stream.
pub fn streamed<F>(change: impl FnOnce(&mut Roster<Stub>)) -> Result<Service<Stub, F>, Cause>
where
    F: serde::Serialize + Clone + Send + Sync + 'static,
{
    serving(&STREAMED, change)
}

fn serving<F>(
    api: &'static Api,
    change: impl FnOnce(&mut Roster<Stub>),
) -> Result<Service<Stub, F>, Cause>
where
    F: serde::Serialize + Clone + Send + Sync + 'static,
{
    let mut roster = roster();
    change(&mut roster);
    Service::new(Stub::default(), api, roster, Arc::new(SystemTime::now))
}

/// Serves it by HTTP to whoever the authenticator knows.
pub async fn serve<F>(service: Arc<Service<Stub, F>>, web: Arc<dyn Authenticator<F>>) -> SocketAddr
where
    F: serde::Serialize + Clone + Send + Sync + 'static,
{
    let listen = || TcpListener::bind("127.0.0.1:0");
    let (native, port) = (listen().await.unwrap(), listen().await.unwrap());
    let address = port.local_addr().unwrap();
    let server = Server {
        service,
        native: Vec::new(),
        web: vec![web],
        grace: Duration::ZERO,
        is_local: false,
    };
    tokio::spawn(server.serve(native, port, std::future::pending()));
    address
}

/// Sends a request that is the last one of its connection.
pub async fn send(address: SocketAddr, line: &str, headers: &str, body: &str) -> TcpStream {
    let mut connection = TcpStream::connect(address).await.unwrap();
    let request = format!(
        "{line} HTTP/1.1\r\nHost: {address}\r\nConnection: close\r\n{headers}\
         Content-Length: {}\r\n\r\n{body}",
        body.len()
    );
    connection.write_all(request.as_bytes()).await.unwrap();
    connection
}

pub async fn read(mut connection: TcpStream) -> String {
    let mut response = String::new();
    connection.read_to_string(&mut response).await.unwrap();
    response
}
