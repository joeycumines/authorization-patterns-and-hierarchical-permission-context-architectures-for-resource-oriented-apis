//! A client that reads slowly can take long over what one turn of a stream has
//! for it, and is told nothing that it may not know any more by then.

use crate::library::{BOOKS, Stub, follow_with, named, read, replace, search};
use crate::library::{send, serve, service, streamed};
use authz::freshness::Revision;
use authz::policy::{Grant, Policy, Selection, Selector};
use authz::server::ResolvedGrants;
use authz::{Name, descriptor::AccessClass};
use authz_tonic::{Authenticator, Caller, Credentials, Deployment, Failure, Service};
use prost::Message;
use std::ops::ControlFlow;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::time::{Duration, SystemTime};

/// Knows everybody, until the end of the session.
struct Anybody(SystemTime);

impl Authenticator<SystemTime> for Anybody {
    fn authenticate(&self, _: &Credentials) -> Result<Option<SystemTime>, Failure> {
        Ok(Some(self.0))
    }
}

/// More than what fits into the buffers of a connection, if there are a few.
const LONG: usize = 2 << 20;
const SHELF: &str = "branches/north/shelves/fiction";

type Library = Service<Stub, SystemTime>;

/// The right to read what is their own, which all books are at first.
fn reads(scope: Name) -> Grant {
    let read = Selector::class("library.example/Book", AccessClass::Read);
    let grant = Grant::permit(scope, Selection::Selectors(vec![read]));
    grant.when("book_owner").unwrap()
}

/// Has everybody hold these grants from now on.
fn deploy(service: &Library, grants: &[Grant]) {
    let grants = grants.to_vec();
    let deployment = Deployment {
        policy: Policy::new(),
        caller: Box::new(move |expiry: &SystemTime| {
            let mut caller = Caller::new("ada", *expiry);
            caller.grants = ResolvedGrants::Replace(grants.clone());
            Ok(caller)
        }),
        revision: Revision::new("test", 1, 1).unwrap(),
    };
    service.deploy(deployment).unwrap();
}

/// How many messages of a stream arrive, and how it ends, if the client reads
/// nothing of them before something has happened.
async fn read_late(
    service: Library,
    lifetime: Duration,
    path: &str,
    happens: impl AsyncFnOnce(&Library),
) -> (usize, i32) {
    let service = Arc::new(service);
    deploy(&service, &[reads(Name::root())]);
    let anybody = Anybody(SystemTime::now() + lifetime);
    let address = serve(Arc::clone(&service), Arc::new(anybody)).await;
    let connection = send(address, &format!("GET /v1/{SHELF}/{path}"), "", "").await;
    tokio::time::sleep(Duration::from_millis(500)).await;
    happens(&service).await;
    let response = read(connection).await;
    let sent = response.matches(r#"{"result":"#).count();
    let code = response
        .split(r#"{"error":{"code":"#)
        .nth(1)
        .and_then(|rest| rest.split(',').next());
    (sent, code.map_or(0, |code| code.parse().unwrap()))
}

/// The last state of a book, in many messages.
async fn watch(lifetime: Duration, happens: impl AsyncFnOnce(&Library)) -> (usize, i32) {
    let watch = follow_with(named("WatchBook"), || {
        ControlFlow::Break(vec![vec![b'a'; LONG]; BOOKS])
    });
    let service = service(|roster| replace(roster, watch)).unwrap();
    read_late(service, lifetime, "books/emma:watch", happens).await
}

/// Every book on the shelf, each in a message of its own.
async fn search_all(happens: impl AsyncFnOnce(&Library)) -> (usize, i32) {
    let all = search(named("SearchBooks"), |book| {
        // Its name is its field with the number 1.
        format!("{}{}", book.as_str(), "a".repeat(LONG)).encode_to_vec()
    });
    let service = streamed(|roster| replace(roster, all)).unwrap();
    read_late(service, LIFETIME, "books:search", happens).await
}

const LIFETIME: Duration = Duration::from_secs(600);

fn was_cut((sent, end): (usize, i32), code: tonic::Code) {
    assert!((1..BOOKS).contains(&sent), "{sent}");
    assert_eq!(end, code as i32);
}

#[tokio::test]
async fn slow_readers() {
    assert_eq!(watch(LIFETIME, async |_| {}).await, (BOOKS, 0));
    // The same rights again, in another deployment.
    let again = async |library: &Library| deploy(library, &[reads(Name::root())]);
    assert_eq!(watch(LIFETIME, again).await, (BOOKS, 0));
    let nothing = async |library: &Library| deploy(library, &[]);
    was_cut(
        watch(LIFETIME, nothing).await,
        tonic::Code::PermissionDenied,
    );
    let short = Duration::from_secs(1);
    let end = async |_: &Library| tokio::time::sleep(short).await;
    was_cut(watch(short, end).await, tonic::Code::Unauthenticated);
}

/// What the stream is about can change in the meantime, and not only the rights.
#[tokio::test]
async fn a_book_that_is_sold() {
    let sold = |changed: &'static str| {
        async move |library: &Library| {
            library.app().is_sold.store(true, Ordering::SeqCst);
            library.announce(Some(changed.parse().unwrap()));
        }
    };
    let emma = "branches/north/shelves/fiction/books/emma";
    was_cut(
        watch(LIFETIME, sold(emma)).await,
        tonic::Code::PermissionDenied,
    );
}

/// The caller may still search the shelf, and no longer see every book there.
#[tokio::test]
async fn results_that_are_hidden_by_now() {
    let books = |ids: std::ops::Range<usize>| {
        let book = move |i| reads(format!("{SHELF}/books/{i}").parse().unwrap());
        let search = Selector::operation("library.example/Book", "search");
        let search = Selection::Selectors(vec![search]);
        let search = Grant::permit(SHELF.parse().unwrap(), search);
        let grants: Vec<_> = ids.map(book).chain([search]).collect();
        async move |library: &Library| deploy(library, &grants)
    };
    assert_eq!(search_all(books(0..BOOKS)).await, (BOOKS, 0));
    was_cut(
        search_all(books(0..BOOKS - 1)).await,
        tonic::Code::Unavailable,
    );
}
