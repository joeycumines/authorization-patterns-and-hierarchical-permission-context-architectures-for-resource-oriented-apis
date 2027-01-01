//! Who a caller is, and what that limits.

use crate::support::{
    FICTION, LIBRARY, Refusal, Running, SECRET, SOUTH, ada_agrees, authorized, bindings, delegated,
    denied, public_key, refusal, refusal_of, refused, sign, sign_as,
};
use authz_tonic::{Cause, digest};
use jsonwebtoken::{Algorithm, Header};
use library_server::access::Facts;
use library_server::api::proto::library::v1::{
    Book, DeleteBookRequest, GetBookRequest, ReportStockRequest, UpdateBookRequest,
};
use library_server::credentials::Issuer;
use prost::Message;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};
use tonic::{Code, Request};

fn get(name: &str) -> GetBookRequest {
    GetBookRequest { name: name.into() }
}

async fn read(server: &Running, token: &str, name: &str) -> Option<Refusal> {
    let got = server.call::<Book>(token, "GetBook", &get(name)).await;
    got.err().map(|status| refusal(&status))
}

async fn update(server: &Running, token: &str, name: &str) -> Option<Refusal> {
    let request = UpdateBookRequest {
        book: Some(Book {
            name: name.into(),
            title: "Emma".into(),
            ..Book::default()
        }),
        ..UpdateBookRequest::default()
    };
    let got = server.call::<Book>(token, "UpdateBook", &request).await;
    got.err().map(|status| refusal(&status))
}

/// An agent has what its person has and has agreed to, and never more.
#[tokio::test]
async fn delegated_callers() {
    let server = Running::start().await;
    let emma = format!("{FICTION}/books/emma");
    let no_get = Some(denied("books.get", &emma));
    let no_update = Some(denied("books.update", &emma));
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    // What each says about a Get and about an Update.
    let decided = [
        ("agreed to reading", json!({}), [None, no_update.clone()]),
        (
            "agreed to writing",
            json!({ "scope": "books.write" }),
            [no_get.clone(), None],
        ),
        (
            "agreed to both",
            json!({ "scope": "openid books.write books.read" }),
            [None, None],
        ),
        (
            "agreed to nothing",
            json!({ "scope": "" }),
            [no_get.clone(), no_update.clone()],
        ),
        (
            "agreed to something else",
            json!({ "scope": "books.reads" }),
            [no_get.clone(), no_update.clone()],
        ),
        (
            "somebody without a branch",
            json!({ "memberships": null }),
            [no_get, no_update],
        ),
    ];
    let nobody = refused(Code::Unauthenticated);
    let fault = refused(Code::Internal);
    let gold = json!([{ "branch": "north", "role": "manager", "plan": "gold" }]);
    let unnamed = json!([["north", "manager", "full"]]);
    let suspended =
        json!([{ "branch": "north", "role": "manager", "plan": "full", "suspended": true }]);
    let refused = [
        (
            "a plan that is not known",
            json!({ "memberships": gold }),
            &fault,
        ),
        (
            "a subject with a slash",
            json!({ "sub": "machines/north" }),
            &fault,
        ),
        (
            "a suspended member",
            json!({ "memberships": suspended }),
            &nobody,
        ),
        // Nothing says which of them is what.
        (
            "a membership without names",
            json!({ "memberships": unnamed }),
            &nobody,
        ),
        (
            "an agent without names",
            json!({ "act": ["helper"] }),
            &nobody,
        ),
        ("no scope", json!({ "scope": null }), &nobody),
        (
            "scopes as a list",
            json!({ "scope": ["books.read"] }),
            &nobody,
        ),
        ("no agent", json!({ "act": null }), &nobody),
        ("an agent without a name", json!({ "act": {} }), &nobody),
        (
            "an agent with an empty name",
            json!({ "act": { "sub": "" } }),
            &nobody,
        ),
        ("no person", json!({ "sub": null }), &nobody),
        ("no name of its own", json!({ "jti": null }), &nobody),
        ("no end", json!({ "exp": null }), &nobody),
        ("has ended", json!({ "exp": now - 60 }), &nobody),
        ("not before later", json!({ "nbf": now + 60 }), &nobody),
        (
            "an end that no clock reaches",
            json!({ "exp": u64::MAX }),
            &nobody,
        ),
        (
            "of another issuer",
            json!({ "iss": "https://other.example" }),
            &nobody,
        ),
        (
            "for another service",
            json!({ "aud": "https://other.example" }),
            &nobody,
        ),
        (
            "for the holder of a key",
            json!({ "cnf": { "jkt": "1" } }),
            &nobody,
        ),
        (
            "with details",
            json!({ "authorization_details": [{ "type": "book" }] }),
            &nobody,
        ),
    ];
    let refused = refused.map(|(about, change, wanted)| {
        (about, change, [Some(wanted.clone()), Some(wanted.clone())])
    });
    for (about, change, wanted) in decided.into_iter().chain(refused) {
        let token = delegated(&change);
        let got = [
            read(&server, &token, &emma).await,
            update(&server, &token, &emma).await,
        ];
        assert_eq!(got, wanted, "{about}");
    }
}

#[tokio::test]
async fn forged_tokens() {
    let server = Running::start().await;
    let claims = ada_agrees();
    let known = delegated(&json!({}));
    let unsigned = {
        use base64::Engine;
        let encode =
            |value: Value| base64::prelude::BASE64_URL_SAFE_NO_PAD.encode(value.to_string());
        let header = encode(json!({ "alg": "none", "typ": "JWT" }));
        format!("{header}.{}.", encode(claims.clone()))
    };
    let another = sign(&claims, &"42".repeat(32));
    // It asks for something that nobody here knows (RFC 7515, section 4.1.11).
    let critical = {
        let mut header = Header::new(Algorithm::EdDSA);
        header.crit = Some(vec!["bound".to_owned()]);
        header.extras.insert("bound".to_owned(), "1".to_owned());
        sign_as(&header, &claims, SECRET)
    };
    let confused = {
        // The public key, taken for a shared secret.
        let key = jsonwebtoken::EncodingKey::from_secret(&public_key());
        jsonwebtoken::encode(&jsonwebtoken::Header::default(), &claims, &key).unwrap()
    };
    let cut = &known[..known.len() - 4];
    let emma = format!("{FICTION}/books/emma");
    let nobody = refused(Code::Unauthenticated);
    for token in [
        &unsigned,
        &another,
        &critical,
        &confused,
        cut,
        "",
        "session-nobody",
        "machine-none",
        "ada",
    ] {
        assert_eq!(
            read(&server, token, &emma).await,
            Some(nobody.clone()),
            "{token}"
        );
        let (status, body) = server.http(token, "GET", &format!("/v1/{emma}"), "").await;
        assert_eq!(refusal_of(status, &body), nobody, "{token}");
    }
    // Two callers at once.
    let mut request: Request<Vec<u8>> = authorized("session-ada", get(&emma).encode_to_vec());
    let other = "Bearer session-ben".parse().unwrap();
    request.metadata_mut().append("authorization", other);
    let got = server
        .send_raw(request, &format!("{LIBRARY}/GetBook"))
        .await;
    assert_eq!(refusal(&got.unwrap_err()), nobody);
}

/// Gives no answer.
struct Unreachable;

impl Issuer for Unreachable {
    fn look_up(&self, _: &str) -> Result<Option<Facts>, Cause> {
        Err("no route to the identity provider".into())
    }
}

/// Is broken.
struct Broken;

impl Issuer for Broken {
    fn look_up(&self, _: &str) -> Result<Option<Facts>, Cause> {
        panic!("the client of the identity provider has a defect")
    }
}

/// Credentials that cannot be looked up may be good, so nobody is told that they
/// are not.
#[tokio::test]
async fn an_issuer_that_does_not_answer() {
    let issuers: [Arc<dyn Issuer>; 2] = [Arc::new(Unreachable), Arc::new(Broken)];
    for issuer in issuers {
        let server = Running::prepare(|config| config.provider = Some(issuer)).await;
        server.app.publish(&bindings()).unwrap();
        let (emma, fault) = (format!("{FICTION}/books/emma"), refused(Code::Internal));
        assert_eq!(
            read(&server, "session-ada", &emma).await,
            Some(fault.clone())
        );
        let (status, body) = server
            .http("session-ada", "GET", &format!("/v1/{emma}"), "")
            .await;
        assert_eq!(refusal_of(status, &body), fault);
        // It is not asked about the credentials of others.
        assert_eq!(read(&server, "machine-north", &emma).await, None);
    }
}

/// Somebody of the former catalogue goes on with the token from there, as an
/// editor at the most. It is no cookie here.
#[tokio::test]
async fn former_callers() {
    let server = Running::start().await;
    let (ann, emma) = ("former-ann", format!("{SOUTH}/books/emma"));
    assert_eq!(update(&server, ann, &emma).await, None);
    let deletion = DeleteBookRequest {
        name: emma.clone(),
        ..DeleteBookRequest::default()
    };
    let got = server.call::<()>(ann, "DeleteBook", &deletion).await;
    assert_eq!(refusal(&got.unwrap_err()), denied("books.delete", &emma));
    let north = format!("{FICTION}/books/emma");
    assert_eq!(
        read(&server, ann, &north).await,
        Some(denied("books.get", &north))
    );
    let path = format!("/v1/{emma}");
    assert_eq!(server.http(ann, "GET", &path, "").await.0, 200);
    let cookie = [("cookie", "__Host-session=former-ann")];
    assert_eq!(server.send("GET", &path, &cookie, "").await.status(), 401);
}

/// A header with any other form than `Bearer` and a token is wrong, and nothing
/// else is tried instead of it.
#[tokio::test]
async fn forms_of_credentials() {
    let server = Running::start().await;
    let emma = format!("/v1/{FICTION}/books/emma");
    let session = ("cookie", "__Host-session=session-ada");
    for (headers, wanted) in [
        (vec![("authorization", "bearer session-ada")], 200),
        (vec![("authorization", "Basic session-ada")], 401),
        (vec![("authorization", "session-ada")], 401),
        (vec![("authorization", "Bearer")], 401),
        (vec![session], 200),
        // Another cookie that nobody can read is not about the session.
        (vec![("cookie", "theme=é; __Host-session=session-ada")], 200),
        (vec![session, ("authorization", "Basic session-ada")], 401),
        (
            vec![session, ("authorization", "Bearer session-nobody")],
            401,
        ),
    ] {
        let got = server.send("GET", &emma, &headers, "").await;
        assert_eq!(got.status(), wanted, "{headers:?}");
    }
}

/// A local server takes whoever brings nothing for its operator. Credentials that
/// are wrong stay wrong, and a browser sends nothing for the page of another site.
#[tokio::test]
async fn local_callers() {
    let server = Running::prepare(|config| config.is_local = true).await;
    server.app.publish("{}").unwrap();
    let emma = format!("/v1/{FICTION}/books/emma");
    let port = server.url.rsplit(':').next().unwrap().to_owned();
    let (named, other) = (
        format!("localhost:{port}"),
        format!("library.example:{port}"),
    );
    for (headers, wanted) in [
        (vec![], 200),
        (vec![("host", named.as_str())], 200),
        (vec![("sec-fetch-site", "same-origin")], 200),
        (vec![("sec-fetch-site", "none")], 200),
        (vec![("sec-fetch-site", "cross-site")], 403),
        (vec![("sec-fetch-site", "same-site")], 403),
        (vec![("origin", "https://other.example")], 403),
        // A name that somebody has lead here.
        (vec![("host", other.as_str())], 403),
        (vec![("authorization", "Bearer session-nobody")], 401),
        (vec![("authorization", "Bearer ada")], 401),
        (vec![("cookie", "__Host-session=session-nobody")], 401),
        (vec![("cookie", "__Host-session=sé")], 401),
        (vec![("cookie", "__Host-session=")], 401),
        (vec![("cookie", "theme=dark; __Host-session")], 401),
        (vec![("cookie", "theme=é")], 200),
    ] {
        let got = server.send("GET", &emma, &headers, "").await;
        assert_eq!(got.status(), wanted, "{headers:?}");
    }
    assert_eq!(
        server.http("session-nobody", "DELETE", &emma, "").await.0,
        401
    );
    assert_eq!(server.send("DELETE", &emma, &[], "").await.status(), 200);
}

/// A server for its own computer does not listen to others.
#[tokio::test]
async fn a_local_server_stays_local() {
    let server = Running::prepare(|config| config.is_local = true).await;
    let listen = async |address| tokio::net::TcpListener::bind(address).await.unwrap();
    for (native, web) in [("0.0.0.0:0", "127.0.0.1:0"), ("127.0.0.1:0", "0.0.0.0:0")] {
        let another = server.app.server(std::time::Duration::ZERO);
        let served = another
            .serve(listen(native).await, listen(web).await, async {})
            .await;
        let error = served.unwrap_err().to_string();
        assert!(
            error.contains("can be reached from other computers"),
            "{error}"
        );
    }
}

/// Machines have their own port, and only they can report the stock.
#[tokio::test]
async fn machines() {
    let server = Running::start().await;
    let report = async |token: &str, branch: &str, book_count| {
        let request = ReportStockRequest {
            branch: format!("branches/{branch}"),
            book_count,
        };
        let rpc = "library.v1.StockService/ReportStock";
        let got = server.raw(token, rpc, request.encode_to_vec()).await;
        got.err().map(|status| refusal(&status))
    };
    assert_eq!(report("machine-north", "north", 3).await, None);
    let south = Some(denied("", "branches/south"));
    assert_eq!(report("machine-north", "south", 3).await, south);
    let invalid = Some(refused(Code::InvalidArgument));
    assert_eq!(report("machine-north", "north", -3).await, invalid);
    let north = Some(denied("", "branches/north"));
    assert_eq!(report("session-ada", "north", 3).await, north);
    // It reads the books of its own branch, and no others.
    let (emma, south) = (
        format!("{FICTION}/books/emma"),
        format!("{SOUTH}/books/emma"),
    );
    assert_eq!(read(&server, "machine-north", &emma).await, None);
    let refusal = read(&server, "machine-north", &south).await;
    assert_eq!(refusal, Some(denied("books.get", &south)));
    let (path, body) = ("/v1/branches/north:reportStock", r#"{"bookCount":4}"#);
    let (status, body) = server.http("machine-north", "POST", path, body).await;
    assert_eq!(refusal_of(status, &body), refused(Code::Unauthenticated));
    // A key that was lost stops working while the server runs.
    let keys = BTreeMap::from([(digest("machine-new"), "north".to_owned())]);
    server.machines.set(keys);
    let nobody = Some(refused(Code::Unauthenticated));
    assert_eq!(report("machine-north", "north", 3).await, nobody);
    assert_eq!(report("machine-new", "north", 3).await, None);
}

/// A session that is over stops working, and so does one whose facts change. No
/// answer of the provider is kept.
#[tokio::test]
async fn sessions_that_change() {
    let server = Running::start().await;
    let emma = format!("{FICTION}/books/emma");
    assert_eq!(read(&server, "session-ada", &emma).await, None);
    let moved = json!({
        "kind": "signed", "subject": "ada", "session": "1", "secondFactor": true,
        "memberships": [{ "branch": "south", "role": "manager", "plan": "full" }],
    });
    server.sign_in("session-ada", &moved, crate::support::HOUR);
    let refusal = read(&server, "session-ada", &emma).await;
    assert_eq!(refusal, Some(denied("books.get", &emma)));
    server.provider.sign_out("session-ada");
    let refusal = read(&server, "session-ada", &emma).await;
    assert_eq!(refusal, Some(refused(Code::Unauthenticated)));
    // One that the provider still knows after its end.
    server.sign_in("session-ben", &moved, std::time::Duration::ZERO);
    let refusal = read(&server, "session-ben", &emma).await;
    assert_eq!(refusal, Some(refused(Code::Unauthenticated)));
}
