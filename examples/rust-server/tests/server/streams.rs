//! Streams, which outlive the decision that began them.

use crate::client::Client;
use crate::support::{
    FICTION, HOUR, LIBRARY, RARE, Refusal, Running, authorized, bindings, denied, mapping, refusal,
    refusal_of, refused,
};
use authz_tonic::Cause;
use bytes::Bytes;
use http_body_util::BodyExt;
use hyper::body::Incoming;
use library_server::access::Facts;
use library_server::api::proto::library::v1::{
    Book, DeleteBookRequest, ImportBooksRequest, ImportBooksResponse, UpdateBookRequest,
    WatchBookRequest,
};
use library_server::credentials::Issuer;
use prost::Message;
use serde_json::Value;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use tokio::net::TcpListener;
use tonic::Code;

/// Reads what a stream sends, from one port or the other.
enum Watcher {
    Grpc(tonic::Streaming<Vec<u8>>),
    Http(Incoming, Vec<u8>),
}

impl Watcher {
    /// The title of the next state, or why there is none.
    async fn next(&mut self) -> Result<String, Refusal> {
        match self {
            Self::Grpc(stream) => match stream.message().await {
                Ok(message) => Ok(Book::decode(&*message.expect("no end without a reason"))
                    .unwrap()
                    .title),
                Err(status) => Err(refusal(&status)),
            },
            Self::Http(body, line) => {
                while !line.ends_with(b"\n") {
                    let frame: Result<hyper::body::Frame<Bytes>, _> =
                        body.frame().await.expect("no end without a reason");
                    line.extend(frame.unwrap().into_data().unwrap());
                }
                let chunk: Value = serde_json::from_slice(&std::mem::take(line)).unwrap();
                match chunk.get("error") {
                    None => Ok(chunk["result"]["title"].as_str().unwrap().to_owned()),
                    Some(status) => Err(Refusal {
                        code: Code::from_i32(
                            i32::try_from(status["code"].as_i64().unwrap()).unwrap(),
                        ),
                        message: status["message"].as_str().unwrap().into(),
                        reason: status["details"][0]["reason"].as_str().unwrap().into(),
                        permission: status["details"][0]["metadata"]["permission"]
                            .as_str()
                            .unwrap_or_default()
                            .into(),
                        resource: status["details"][0]["metadata"]["resource"]
                            .as_str()
                            .unwrap_or_default()
                            .into(),
                    }),
                }
            }
        }
    }
}

fn emma() -> String {
    format!("{FICTION}/books/emma")
}

/// Watches the same book on both ports.
async fn watch(server: &Running, token: &str) -> [Watcher; 2] {
    let request = WatchBookRequest { name: emma() }.encode_to_vec();
    let grpc = server
        .stream(token, &format!("{LIBRARY}/WatchBook"), request)
        .await
        .unwrap();
    let bearer = format!("Bearer {token}");
    let response = server
        .send(
            "GET",
            &format!("/v1/{}:watch", emma()),
            &[("authorization", &bearer)],
            "",
        )
        .await;
    assert_eq!(response.status(), 200);
    [
        Watcher::Grpc(grpc),
        Watcher::Http(response.into_body(), Vec::new()),
    ]
}

async fn rename(server: &Running, title: &str) {
    let book = Some(Book {
        name: emma(),
        title: title.into(),
        ..Book::default()
    });
    let request = UpdateBookRequest {
        book,
        ..UpdateBookRequest::default()
    };
    server
        .call::<Book>("session-ada", "UpdateBook", &request)
        .await
        .unwrap();
}

#[tokio::test]
async fn a_revocation_ends_a_stream() {
    let server = Running::start().await;
    let mut watchers = watch(&server, "session-ben").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma"));
    }
    rename(&server, "Emma, corrected").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma, corrected"));
    }
    // Nothing is sent for a policy that changes nothing here. The next message is
    // the refusal.
    server.app.publish(&bindings()).unwrap();
    let other = r#"{"teams":[{"team":"inspectors","role":"reader","scope":"branches/south"}]}"#;
    server.app.publish(other).unwrap();
    let began = Instant::now();
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await, Err(denied("books.get", &emma())));
    }
    // It does not take until the caller is looked at again anyway.
    assert!(began.elapsed() < Duration::from_secs(10));
}

#[tokio::test]
async fn a_deletion_ends_a_stream() {
    let server = Running::start().await;
    let mut watchers = watch(&server, "session-ben").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma"));
    }
    server
        .call::<()>(
            "session-ada",
            "DeleteBook",
            &DeleteBookRequest {
                name: emma(),
                ..DeleteBookRequest::default()
            },
        )
        .await
        .unwrap();
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await, Err(refused(Code::NotFound)));
    }
}

/// The credential that opened a stream does not outlive its session.
#[tokio::test]
async fn a_session_ends_its_streams() {
    let server = Running::start().await;
    let (began, lifetime) = (Instant::now(), Duration::from_secs(2));
    let token = "session-ben";
    server.sign_in(token, &ben(), lifetime);
    let mut watchers = watch(&server, token).await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma"));
    }
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await, Err(refused(Code::Unauthenticated)));
    }
    let took = began.elapsed();
    assert!(
        took >= lifetime && took < Duration::from_secs(10),
        "it ended after {took:?}"
    );
}

fn ben() -> Value {
    mapping()["signIns"]["session-ben"].clone()
}

/// A session that the provider prolongs in the meantime goes on with its stream.
#[tokio::test]
async fn a_prolonged_session_goes_on() {
    let server = Running::start().await;
    server.sign_in("session-ben", &ben(), Duration::from_secs(1));
    let mut watchers = watch(&server, "session-ben").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma"));
    }
    server.sign_in("session-ben", &ben(), HOUR);
    tokio::time::sleep(Duration::from_millis(1500)).await;
    rename(&server, "Emma, again").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma, again"));
    }
}

/// What the provider knows is asked for before anything more is sent.
#[tokio::test]
async fn a_sign_out_ends_a_stream() {
    let server = Running::start().await;
    let mut watchers = watch(&server, "session-ben").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma"));
    }
    server.provider.sign_out("session-ben");
    rename(&server, "Emma, later").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await, Err(refused(Code::Unauthenticated)));
    }
}

/// A refusal comes instead of the headers, so even they tell nothing (§4.3).
#[tokio::test]
async fn a_refused_stream_never_begins() {
    let server = Running::start().await;
    let request = WatchBookRequest { name: emma() }.encode_to_vec();
    let status = server
        .stream("session-dan", &format!("{LIBRARY}/WatchBook"), request)
        .await
        .unwrap_err();
    assert_eq!(refusal(&status), denied("books.get", &emma()));
    let (status, body) = server
        .http("session-dan", "GET", &format!("/v1/{}:watch", emma()), "")
        .await;
    assert_eq!(refusal_of(status, &body), denied("books.get", &emma()));
}

/// A server that has to stop does not wait for the streams.
#[tokio::test]
async fn a_server_ends_its_streams() {
    let mut server = Running::start().await;
    let mut watchers = watch(&server, "session-ben").await;
    for watcher in &mut watchers {
        assert_eq!(watcher.next().await.as_deref(), Ok("Emma"));
    }
    let began = Instant::now();
    let (got, ()) = tokio::join!(
        async {
            let mut got = Vec::new();
            for watcher in &mut watchers {
                got.push(watcher.next().await);
            }
            drop(watchers);
            got
        },
        server.stop()
    );
    assert_eq!(
        got,
        [
            Err(refused(Code::Unavailable)),
            Err(refused(Code::Unavailable))
        ]
    );
    assert!(
        began.elapsed() < Duration::from_secs(3),
        "it took {:?}",
        began.elapsed()
    );
}

/// A client that does not read holds up its own stream and nobody else's.
#[tokio::test]
async fn slow_watchers() {
    let mut server = Running::start().await;
    let mut idle = Vec::new();
    for _ in 0..8 {
        idle.push(watch(&server, "session-ben").await);
    }
    // All streams of one connection share what it may send at once.
    server.reconnect();
    let [mut watcher, _other] = watch(&server, "session-ben").await;
    for i in 0..50 {
        let title = format!("{i}{}", "a".repeat(40_000));
        rename(&server, &title).await;
        // It can have missed some, but never the last.
        while watcher.next().await.unwrap() != title {}
    }
}

/// Messages are compressed for a client that asks for it, in both directions.
#[tokio::test]
async fn compressed_messages() {
    use tonic::codec::CompressionEncoding::Gzip;
    let server = Running::start().await;
    let title = "a".repeat(100_000);
    rename(&server, &title).await;
    let mut grpc = tonic::client::Grpc::new(server.channel.clone())
        .accept_compressed(Gzip)
        .send_compressed(Gzip);
    grpc.ready().await.unwrap();
    let request = authorized(
        "session-ben",
        WatchBookRequest { name: emma() }.encode_to_vec(),
    );
    let path = format!("/{LIBRARY}/WatchBook").parse().unwrap();
    let response = grpc
        .server_streaming(request, path, crate::support::Raw)
        .await
        .unwrap();
    assert_eq!(response.metadata().get("grpc-encoding").unwrap(), "gzip");
    let message = response.into_inner().message().await.unwrap().unwrap();
    assert_eq!(Book::decode(&*message).unwrap().title, title);
}

async fn import(
    server: &Running,
    token: &str,
    books: Vec<ImportBooksRequest>,
) -> Result<i32, Refusal> {
    let mut grpc = tonic::client::Grpc::new(server.channel.clone());
    grpc.ready().await.unwrap();
    let messages: Vec<_> = books.iter().map(Message::encode_to_vec).collect();
    let path = format!("/{LIBRARY}/ImportBooks").parse().unwrap();
    let response = grpc
        .client_streaming(
            authorized(token, tokio_stream::iter(messages)),
            path,
            crate::support::Raw,
        )
        .await;
    let response = response.map_err(|status| refusal(&status))?;
    Ok(ImportBooksResponse::decode(&*response.into_inner())
        .unwrap()
        .imported_count)
}

#[tokio::test]
async fn imports() {
    let server = Running::start().await;
    let book = |shelf: &str, id: &str| ImportBooksRequest {
        parent: shelf.into(),
        book_id: id.into(),
        book: Some(Book {
            title: id.into(),
            ..Book::default()
        }),
    };
    assert_eq!(
        import(
            &server,
            "session-cleo",
            vec![book(FICTION, "one"), book(FICTION, "two")]
        )
        .await,
        Ok(2)
    );
    assert_eq!(
        server
            .title(&format!("{FICTION}/books/two"))
            .await
            .as_deref(),
        Some("two")
    );
    // Each book is decided as if its caller had created it, and all go in or none.
    let got = import(
        &server,
        "session-cleo",
        vec![book(FICTION, "three"), book(RARE, "four")],
    )
    .await;
    assert_eq!(got, Err(denied("books.create", RARE)));
    assert_eq!(server.title(&format!("{FICTION}/books/three")).await, None);
    assert_eq!(import(&server, "session-cleo", vec![]).await, Ok(0));
    assert_eq!(
        import(&server, "session-cleo", vec![book(FICTION, "")]).await,
        Err(refused(Code::InvalidArgument))
    );
    let mut owned = book(FICTION, "five");
    owned.book.as_mut().unwrap().owner = Some(String::new());
    assert_eq!(
        import(&server, "session-cleo", vec![owned]).await,
        Err(denied("books.setOwner", FICTION))
    );
    assert_eq!(
        import(&server, "session-ben", vec![book(FICTION, "six")]).await,
        Err(denied("", ""))
    );
}

/// The policy of a stream decides before the client has sent any of it.
#[tokio::test]
async fn an_import_is_refused_at_once() {
    let server = Running::start().await;
    let mut grpc = tonic::client::Grpc::new(server.channel.clone());
    grpc.ready().await.unwrap();
    let path = format!("/{LIBRARY}/ImportBooks").parse().unwrap();
    let silent = tokio_stream::pending::<Vec<u8>>();
    let status = grpc
        .client_streaming(authorized("session-ben", silent), path, crate::support::Raw)
        .await
        .unwrap_err();
    assert_eq!(refusal(&status), denied("", ""));
}

/// Opens a call and sends nothing but its headers. The request follows once
/// `meanwhile` is done.
async fn late(
    server: &Running,
    token: &str,
    method: &str,
    request: &impl Message,
    meanwhile: impl FnOnce(&Running),
) -> Result<Option<Vec<u8>>, Refusal> {
    let (send, receive) = tokio::sync::mpsc::channel(1);
    let messages = tokio_stream::wrappers::ReceiverStream::new(receive);
    let path = format!("/{LIBRARY}/{method}").parse().unwrap();
    let mut grpc = tonic::client::Grpc::new(server.channel.clone());
    grpc.ready().await.unwrap();
    // On the wire, a stream that has one message is the same as a request.
    let call = grpc.streaming(authorized(token, messages), path, crate::support::Raw);
    let request = async {
        // The server has looked at the headers by then.
        tokio::time::sleep(Duration::from_millis(300)).await;
        meanwhile(server);
        send.send(request.encode_to_vec()).await.unwrap();
        drop(send);
    };
    let (answer, ()) = tokio::join!(call, request);
    let mut answer = answer.map_err(|status| refusal(&status))?.into_inner();
    answer.message().await.map_err(|status| refusal(&status))
}

/// Who calls and what it may do are found out when the request is there, however
/// long that takes.
#[tokio::test]
async fn late_requests() {
    let (ben, request) = ("session-ben", WatchBookRequest { name: emma() });
    for method in ["GetBook", "WatchBook"] {
        let server = Running::start().await;
        let on_time = late(&server, ben, method, &request, |_| {}).await;
        assert!(on_time.unwrap().is_some());
        let unbound = late(&server, ben, method, &request, |server| {
            server.app.publish("{}").unwrap();
        });
        let denied = Err(denied("books.get", &emma()));
        assert_eq!(unbound.await, denied, "{method}");
        server.app.publish(&bindings()).unwrap();
        let signed_out = late(&server, ben, method, &request, |server| {
            server.provider.sign_out(ben);
            server.ahead.store(2, std::sync::atomic::Ordering::Relaxed);
        });
        let nobody = Err(refused(Code::Unauthenticated));
        assert_eq!(signed_out.await, nobody, "{method}");
    }
}

/// What a client sends on a stream has its effect at the end, and counts for
/// whoever the caller is by then.
#[tokio::test]
async fn late_imports() {
    let server = Running::start().await;
    let cleo = "session-cleo";
    let import = |id: &str| ImportBooksRequest {
        parent: FICTION.into(),
        book_id: id.into(),
        book: Some(Book::default()),
    };
    let on_time = late(&server, cleo, "ImportBooks", &import("one"), |_| {}).await;
    assert!(on_time.unwrap().is_some());
    let two = import("two");
    let signed_out = late(&server, cleo, "ImportBooks", &two, |server| {
        server.provider.sign_out(cleo);
    });
    assert_eq!(signed_out.await, Err(refused(Code::Unauthenticated)));
    assert_eq!(server.title(&format!("{FICTION}/books/two")).await, None);
}

/// A client can keep neither the memory of a server nor its end.
#[tokio::test]
async fn endless_imports() {
    let mut server = Running::start().await;
    let book = |bytes| ImportBooksRequest {
        parent: FICTION.into(),
        book_id: "one".into(),
        book: Some(Book {
            title: "a".repeat(bytes),
            ..Book::default()
        }),
    };
    let much = import(&server, "session-cleo", vec![book(3 << 20); 6]).await;
    assert_eq!(much, Err(refused(Code::ResourceExhausted)));

    let mut grpc = tonic::client::Grpc::new(server.channel.clone());
    grpc.ready().await.unwrap();
    let path = format!("/{LIBRARY}/ImportBooks").parse().unwrap();
    let silent = tokio_stream::pending::<Vec<u8>>();
    let call = grpc.client_streaming(
        authorized("session-cleo", silent),
        path,
        crate::support::Raw,
    );
    let stop = async {
        tokio::time::sleep(Duration::from_millis(300)).await;
        server.stop().await;
    };
    let began = Instant::now();
    let (got, ()) = tokio::join!(call, stop);
    assert_eq!(refusal(&got.unwrap_err()), refused(Code::Unavailable));
    assert!(began.elapsed() < Duration::from_secs(5));
}

/// Anybody can have the health checks tell them each change, and nobody can hold up
/// the end of the server with that.
#[tokio::test]
async fn health_checks_that_go_on() {
    let mut server = Running::start().await;
    let watch = "grpc.health.v1.Health/Watch";
    let mut changes = server.stream("", watch, Vec::new()).await.unwrap();
    assert!(changes.message().await.unwrap().is_some());
    let began = Instant::now();
    server.stop().await;
    assert!(began.elapsed() < Duration::from_secs(3));
    let end = changes.message().await.unwrap_err();
    assert_eq!(end.code(), Code::Unavailable);
}

/// Finds nobody until the test lets it.
struct Held(Arc<dyn Issuer>, Mutex<std::sync::mpsc::Receiver<()>>);

impl Issuer for Held {
    fn look_up(&self, digest: &str) -> Result<Option<Facts>, Cause> {
        let _ = self.1.lock().unwrap().recv();
        self.0.look_up(digest)
    }
}

/// What a server no longer waits for has no effect afterwards.
#[tokio::test]
async fn calls_that_are_cut_off() {
    let (release, held) = std::sync::mpsc::channel();
    let running = Running::prepare(|config| {
        let issuer = config.provider.take().unwrap();
        config.provider = Some(Arc::new(Held(issuer, Mutex::new(held))));
    })
    .await;
    running.app.publish(&bindings()).unwrap();
    let listen = || TcpListener::bind("127.0.0.1:0");
    let (native, web) = (listen().await.unwrap(), listen().await.unwrap());
    let address = native.local_addr().unwrap();
    let client = Client::new(&format!("http://{address}"), String::new());
    let call = tokio::spawn(async move {
        let request = DeleteBookRequest {
            name: format!("{FICTION}/books/emma"),
            ..DeleteBookRequest::default()
        };
        let request = authorized("session-ada", request.encode_to_vec());
        client
            .send_raw(request, &format!("{LIBRARY}/DeleteBook"))
            .await
    });
    let server = running.app.server(Duration::from_millis(100));
    let stop = tokio::time::sleep(Duration::from_millis(500));
    server.serve(native, web, stop).await.unwrap();
    drop(release);
    let end = call.await.unwrap().unwrap_err();
    assert_eq!(refusal(&end), refused(Code::Unavailable));
    let other = running.beside().await;
    other.app.publish(&bindings()).unwrap();
    let title = other.title(&format!("{FICTION}/books/emma")).await;
    assert_eq!(title.as_deref(), Some("Emma"));
}
