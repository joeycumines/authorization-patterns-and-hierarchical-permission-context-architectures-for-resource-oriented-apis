//! What the ports refuse before the service sees a call, and what they show to
//! everybody.

use crate::support::{
    FICTION, LIBRARY, RARE, Refusal, Running, SOUTH, bindings, denied, refusal, refusal_of, refused,
};
use authz::descriptor::{AuthzExtensions, Catalog};
use authz_tonic::{DESCRIPTORS_PATH, MANIFEST_PATH};
use http_body_util::BodyExt;
use prost::Message;
use serde_json::Value;
use tonic::Code;

/// An answer is about one caller and one moment, whether it is a refusal or not.
#[tokio::test]
async fn answers_that_nobody_keeps() {
    let server = Running::start().await;
    for (token, status) in [("session-ada", 200), ("session-dan", 403), ("", 401)] {
        let bearer = format!("Bearer {token}");
        let path = format!("/v1/{FICTION}/books/emma");
        let headers = [("authorization", &*bearer)];
        let got = server.send("GET", &path, &headers, "").await;
        assert_eq!(got.status(), status);
        assert_eq!(got.headers()["cache-control"], "no-store");
        assert_eq!(got.headers()["x-content-type-options"], "nosniff");
    }
}

/// A path that two readers could take apart differently is refused before
/// anything reads it (§3.4).
#[tokio::test]
async fn paths_with_two_readings() {
    let server = Running::start().await;
    let invalid = || Some(refused(Code::InvalidArgument));
    let missing = || Some(refused(Code::NotFound));
    for (path, wanted) in [
        (format!("/v1/{FICTION}/books/emma"), None),
        (format!("/v1/{FICTION}/books/emm%61"), None),
        // The parameters are unknown, and that is all that is wrong.
        (format!("/v1/{FICTION}/books/emma?a=%2F&b=//.."), invalid()),
        (format!("/v1/{FICTION}/books/emma/"), invalid()),
        (format!("/v1/{FICTION}//books/emma"), invalid()),
        (format!("//v1/{FICTION}/books/emma"), invalid()),
        (format!("/v1/{FICTION}/books/../books/emma"), invalid()),
        (format!("/v1/{FICTION}/books/./emma"), invalid()),
        (format!("/v1/{FICTION}/books/%2e%2E/books/emma"), invalid()),
        (format!("/v1/{FICTION}/books%2Femma"), invalid()),
        (format!("/v1/{FICTION}%2fbooks/emma"), invalid()),
        (format!("/v1/{FICTION}/books/x%5Cemma"), invalid()),
        (format!("/v1/{FICTION}/books/%ff"), invalid()),
        (format!("/v1/{FICTION}/books/%f"), invalid()),
        (format!("/v1/{FICTION}/books/v1..2"), missing()),
        (format!("/v1/{FICTION}/books/v%2e1"), missing()),
        (
            format!("/v1/{FICTION}/books/%252F"),
            Some(denied("books.get", &format!("{FICTION}/books/%2F"))),
        ),
        ("/".into(), invalid()),
        ("/v2".into(), Some(denied("", ""))),
    ] {
        let (status, body) = server.http("session-ada", "GET", &path, "").await;
        assert_eq!(
            (status != 200).then(|| refusal_of(status, &body)),
            wanted,
            "{path}"
        );
    }
}

#[tokio::test]
async fn strict_requests() {
    let server = Running::start().await;
    let emma = format!("/v1/{FICTION}/books/emma");
    let long = format!(r#"{{"title":"{}"}}"#, "a".repeat(5 << 20));
    let form = ("content-type", "application/x-www-form-urlencoded");
    let invalid = || refused(Code::InvalidArgument);
    let south = format!("{SOUTH}/books/emma");
    for (about, verb, path, body, headers, wanted) in [
        (
            "an unknown field",
            "PATCH",
            emma.clone(),
            r#"{"cover":"red"}"#,
            vec![],
            invalid(),
        ),
        (
            "not JSON",
            "PATCH",
            emma.clone(),
            r#"{"title":"#,
            vec![],
            invalid(),
        ),
        (
            "two values",
            "PATCH",
            emma.clone(),
            r#"{"title":"a","title":"b"}"#,
            vec![],
            invalid(),
        ),
        (
            "an unknown parameter",
            "GET",
            format!("{emma}?cover=red"),
            "",
            vec![],
            invalid(),
        ),
        (
            "a field in the path and in the query",
            "GET",
            format!("{emma}?name={south}"),
            "",
            vec![],
            invalid(),
        ),
        ("too much", "PATCH", emma.clone(), &long, vec![], invalid()),
        (
            "another method",
            "POST",
            emma.clone(),
            "{}",
            vec![("x-http-method-override", "DELETE"), form],
            denied("", ""),
        ),
        (
            "a form instead of a GET",
            "POST",
            emma.clone(),
            "",
            vec![form],
            denied("", ""),
        ),
        (
            "metadata in a header",
            "GET",
            format!("/v1/{south}"),
            "",
            vec![("grpc-metadata-authorization", "Bearer session-dan")],
            denied("books.get", &south),
        ),
    ] {
        let mut headers = headers;
        headers.push(("authorization", "Bearer session-ada"));
        let got = read(server.send(verb, &path, &headers, body).await).await;
        assert_eq!(got.map(drop), Err(wanted), "{about}");
    }
    assert_eq!(
        server
            .title(&format!("{FICTION}/books/emma"))
            .await
            .as_deref(),
        Some("Emma")
    );
}

async fn read(response: http::Response<hyper::body::Incoming>) -> Result<Value, Refusal> {
    let status = response.status().as_u16();
    let body = response.into_body().collect().await.unwrap().to_bytes();
    let body = serde_json::from_slice(&body).unwrap();
    if status == 200 {
        Ok(body)
    } else {
        Err(refusal_of(status, &body))
    }
}

/// A browser sends the cookie by itself, even if another site has made it call.
#[tokio::test]
async fn cookies() {
    let server = Running::start().await;
    let emma = format!("/v1/{FICTION}/books/emma");
    let host = server.url.strip_prefix("http://").unwrap();
    let (here, elsewhere) = (format!("https://{host}"), "https://other.example");
    let cookie = ("cookie", "theme=dark; __Host-session=session-ada");
    let patch = |headers: Vec<(&'static str, String)>| {
        let (server, emma) = (&server, &emma);
        async move {
            let headers: Vec<_> = headers
                .iter()
                .map(|(name, value)| (*name, value.as_str()))
                .chain([cookie])
                .collect();
            read(
                server
                    .send("PATCH", emma, &headers, r#"{"title":"Emma"}"#)
                    .await,
            )
            .await
            .map(drop)
        }
    };
    assert_eq!(
        patch(vec![("sec-fetch-site", "same-origin".into())]).await,
        Ok(())
    );
    assert_eq!(patch(vec![("origin", here)]).await, Ok(()));
    assert_eq!(patch(vec![]).await, Ok(()));
    assert_eq!(
        patch(vec![("sec-fetch-site", "cross-site".into())]).await,
        Err(denied("", ""))
    );
    assert_eq!(
        patch(vec![("sec-fetch-site", "same-site".into())]).await,
        Err(denied("", ""))
    );
    assert_eq!(
        patch(vec![("origin", elsewhere.into())]).await,
        Err(denied("", ""))
    );
    // A header names the caller, whatever the browser adds to it.
    let nobody = ("authorization", "Bearer session-nobody");
    assert_eq!(
        read(server.send("GET", &emma, &[cookie, nobody], "").await).await,
        Err(refused(Code::Unauthenticated))
    );
    let two = (
        "cookie",
        "__Host-session=session-ada; __Host-session=session-ben",
    );
    assert_eq!(
        read(server.send("GET", &emma, &[two], "").await).await,
        Err(refused(Code::Unauthenticated))
    );
}

/// Clients interpret what this server interprets, and see when it changes.
#[tokio::test]
async fn published_documents() {
    let interpret = |descriptors: &[u8]| {
        let extensions = AuthzExtensions::find(descriptors, "library.options.v1")
            .unwrap()
            .unwrap();
        Catalog::interpret_with(descriptors, "library.v1.LibraryService", extensions).unwrap()
    };
    let server = Running::start().await;
    let descriptors = server
        .send("GET", DESCRIPTORS_PATH, &[], "")
        .await
        .into_body()
        .collect()
        .await
        .unwrap()
        .to_bytes();
    let (served, shared) = (
        interpret(&descriptors),
        interpret(include_bytes!("../../../../tests/fixtures/library.pb")),
    );
    let manifest = server
        .send("GET", MANIFEST_PATH, &[], "")
        .await
        .into_body()
        .collect()
        .await
        .unwrap()
        .to_bytes();
    assert_eq!(manifest, served.manifest().unwrap());
    let without = |manifest: &[u8]| {
        let mut manifest: Value = serde_json::from_slice(manifest).unwrap();
        (
            manifest
                .as_object_mut()
                .unwrap()
                .remove("descriptorEtag")
                .unwrap(),
            manifest,
        )
    };
    let ((etag, served), (_, shared)) = (without(&manifest), without(&shared.manifest().unwrap()));
    assert_eq!(
        served, shared,
        "the server was built from other descriptors"
    );
    for path in [DESCRIPTORS_PATH, MANIFEST_PATH] {
        let first = server.send("GET", path, &[], "").await;
        assert_eq!(first.headers()["etag"], etag.as_str().unwrap());
        let again = server
            .send(
                "GET",
                path,
                &[("if-none-match", etag.as_str().unwrap())],
                "",
            )
            .await;
        assert_eq!(again.status(), 304);
        assert!(
            again
                .into_body()
                .collect()
                .await
                .unwrap()
                .to_bytes()
                .is_empty()
        );
        assert_eq!(
            server
                .send("GET", path, &[("if-none-match", "\"other\"")], "")
                .await
                .status(),
            200
        );
        assert_eq!(server.send("POST", path, &[], "").await.status(), 405);
    }
}

/// An unreadable message names nothing that a permission could be for, and who
/// may not call at all learns no more than that (§4.3).
#[tokio::test]
async fn malformed_messages() {
    let server = Running::start().await;
    let name = format!("{FICTION}/books/emma");
    let name = [&[0x0a, u8::try_from(name.len()).unwrap()], name.as_bytes()].concat();
    for rest in [&b"\x12\x05a"[..], b"\x80", b"\x0a\x01\xff"] {
        let message = [&name, rest].concat();
        for token in ["session-ben", "session-dan"] {
            let got = server
                .raw(token, &format!("{LIBRARY}/GetBook"), message.clone())
                .await;
            assert_eq!(refusal(&got.unwrap_err()), denied("books.get", ""));
            let got = server
                .stream(token, &format!("{LIBRARY}/WatchBook"), message.clone())
                .await;
            assert_eq!(refusal(&got.unwrap_err()), denied("books.get", ""));
        }
    }
}

/// What is public is so without a caller, and nothing else is.
#[tokio::test]
async fn public_services() {
    let server = Running::start().await;
    for (rpc, wanted) in [
        ("grpc.health.v1.Health/Check", Code::Ok),
        ("grpc.health.v1.Health/Destroy", Code::Unimplemented),
        ("grpc.health.v1.Healthy/Check", Code::Unauthenticated),
        (
            "authz.v1.PermissionContextService/Other",
            Code::Unauthenticated,
        ),
        (
            "grpc.reflection.v1.ServerReflection.x/Info",
            Code::Unauthenticated,
        ),
        ("library.v1.LibraryService/GetBook", Code::Unauthenticated),
        ("library.v1.LibraryService/BurnBook", Code::Unauthenticated),
        (
            "library.v1.LibraryService/ImportBooks",
            Code::Unauthenticated,
        ),
        (
            "google.longrunning.Operations/GetOperation",
            Code::Unauthenticated,
        ),
        (
            "authz.v1.PermissionContextService/QueryPermissionContexts/too",
            Code::Unauthenticated,
        ),
    ] {
        let got = server.raw("", rpc, Vec::new()).await;
        assert_eq!(
            got.map_or_else(|status| status.code(), |_| Code::Ok),
            wanted,
            "{rpc}"
        );
    }
}

/// A server without a policy allows nothing, and says that it is not its turn.
#[tokio::test]
async fn no_policy_yet() {
    let server = Running::prepare(|_| {}).await;
    let health = || server.raw("", "grpc.health.v1.Health/Check", Vec::new());
    assert_eq!(health().await.unwrap(), [8, 2], "NOT_SERVING");
    let (status, body) = server
        .http("session-ada", "GET", &format!("/v1/{RARE}/books/folio"), "")
        .await;
    assert_eq!(refusal_of(status, &body), refused(Code::Unavailable));
    let request =
        library_server::api::proto::library::v1::ImportBooksRequest::default().encode_to_vec();
    for rpc in ["GetBook", "WatchBook", "ImportBooks", "BurnBook"] {
        let got = server
            .raw("session-ada", &format!("{LIBRARY}/{rpc}"), request.clone())
            .await;
        assert_eq!(
            refusal(&got.unwrap_err()),
            refused(Code::Unavailable),
            "{rpc}"
        );
    }
    server.app.publish(&bindings()).unwrap();
    while health().await.unwrap() != [8, 1] {
        tokio::task::yield_now().await;
    }
}
