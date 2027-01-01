//! What calls change, and what they leave alone.

use crate::support::{
    FICTION, RARE, Running, SOUTH, bindings, delegated, denied, policy_with, refusal, refusal_of,
    refused,
};
use authz_tonic::{Access, CONTEXTS};
use library_server::api::proto::authz::v1::{
    Anchor, Profile, QueryPermissionContextsRequest, QueryPermissionContextsResponse, ServiceRoot,
    anchor::Target,
};
use library_server::api::proto::google::longrunning::{GetOperationRequest, Operation, operation};
use library_server::api::proto::library::v1::{
    BatchUpdateBooksRequest, BatchUpdateBooksResponse, Book, CreateBookRequest, DeleteBookRequest,
    LendBooksMetadata, LendBooksRequest, LendBooksResponse, MoveBookRequest, SearchBooksRequest,
    SearchBooksResponse, UpdateBookRequest,
};
use prost::Message;
use serde_json::json;
use std::collections::BTreeMap;
use std::sync::atomic::Ordering;
use std::time::SystemTime;
use tonic::{Code, Status};

const ADA: &str = "session-ada";

fn update(name: &str, title: &str) -> UpdateBookRequest {
    let book = Some(Book {
        name: name.into(),
        title: title.into(),
        ..Book::default()
    });
    UpdateBookRequest {
        book,
        ..UpdateBookRequest::default()
    }
}

fn create(shelf: &str, id: &str, title: &str) -> CreateBookRequest {
    let book = Some(Book {
        title: title.into(),
        ..Book::default()
    });
    CreateBookRequest {
        parent: shelf.into(),
        book_id: id.into(),
        book,
        ..CreateBookRequest::default()
    }
}

#[tokio::test]
async fn changes() {
    let server = Running::start().await;
    let (emma, none) = (
        format!("{FICTION}/books/emma"),
        format!("{FICTION}/books/none"),
    );
    let mut request = create(FICTION, "it", "It");
    request.book.as_mut().unwrap().name = "ignored".into();
    request.book.as_mut().unwrap().labels =
        BTreeMap::from([("a".into(), "1".into()), ("b".into(), "2".into())]);
    let created: Book = server.call(ADA, "CreateBook", &request).await.unwrap();
    assert_eq!(created.name, format!("{FICTION}/books/it"));
    assert!(
        SystemTime::try_from(created.create_time.unwrap())
            .unwrap()
            .elapsed()
            .unwrap()
            .as_secs()
            < 60
    );
    let generated: Book = server
        .call(ADA, "CreateBook", &create(FICTION, "", "Dune"))
        .await
        .unwrap();
    assert_eq!(server.title(&generated.name).await.as_deref(), Some("Dune"));
    let tried = CreateBookRequest {
        validate_only: true,
        ..create(FICTION, "tried", "Tried")
    };
    server
        .call::<Book>(ADA, "CreateBook", &tried)
        .await
        .unwrap();
    assert_eq!(server.title(&format!("{FICTION}/books/tried")).await, None);

    // A mask names what is written, down to one label, and nothing else is.
    let mut request = update(&created.name, "It again");
    request.book.as_mut().unwrap().author = "not in the mask".into();
    request.book.as_mut().unwrap().labels = BTreeMap::from([("a".into(), "3".into())]);
    let paths = ["title", "labels.a", "labels.b", "create_time"]
        .map(String::from)
        .into();
    request.update_mask = Some(prost_types::FieldMask { paths });
    let updated: Book = server.call(ADA, "UpdateBook", &request).await.unwrap();
    let labels = BTreeMap::from([("a".into(), "3".into())]);
    assert_eq!(
        updated,
        Book {
            title: "It again".into(),
            labels,
            ..created.clone()
        }
    );

    let upsert = UpdateBookRequest {
        allow_missing: true,
        ..update(&format!("{RARE}/books/new"), "New")
    };
    server
        .call::<Book>(ADA, "UpdateBook", &upsert)
        .await
        .unwrap();
    assert_eq!(
        server.title(&format!("{RARE}/books/new")).await.as_deref(),
        Some("New")
    );

    let request = MoveBookRequest {
        name: created.name.clone(),
        destination_parent: RARE.into(),
    };
    server
        .call::<Book>(ADA, "MoveBook", &request)
        .await
        .unwrap();
    assert_eq!(server.title(&created.name).await, None);
    assert_eq!(
        server.title(&format!("{RARE}/books/it")).await.as_deref(),
        Some("It again")
    );

    // All of a batch or nothing.
    let mut batch = BatchUpdateBooksRequest {
        parent: String::new(),
        requests: vec![update(&emma, "changed"), update(&none, "changed")],
    };
    let got = server
        .call::<BatchUpdateBooksResponse>(ADA, "BatchUpdateBooks", &batch)
        .await;
    assert_eq!(refusal(&got.unwrap_err()), refused(Code::NotFound));
    assert_eq!(server.title(&emma).await.as_deref(), Some("Emma"));
    batch.requests[1].allow_missing = true;
    server
        .call::<BatchUpdateBooksResponse>(ADA, "BatchUpdateBooks", &batch)
        .await
        .unwrap();
    assert_eq!(server.title(&emma).await.as_deref(), Some("changed"));
    assert_eq!(server.title(&none).await.as_deref(), Some("changed"));
    server
        .call::<()>(
            ADA,
            "DeleteBook",
            &DeleteBookRequest {
                name: none.clone(),
                allow_missing: false,
            },
        )
        .await
        .unwrap();
    assert_eq!(server.title(&none).await, None);
}

/// Whoever may not see a book that is in the way only learns that it may not
/// create one of that name (§4.3).
#[tokio::test]
async fn hidden_collisions() {
    let server = Running::start().await;
    let policy = policy_with(|grants| {
        for operation in ["create", "move"] {
            grants.push(json!({
                "subject": "eve", "scope": "branches/north",
                "selectors": [{ "resourceType": "library.example/Book", "operation": operation }],
            }));
        }
    });
    server.rule(&policy).unwrap();
    let eve = "session-eve";
    let taken = server
        .call::<Book>(eve, "CreateBook", &create(FICTION, "emma", "Mine"))
        .await;
    assert_eq!(
        refusal(&taken.unwrap_err()),
        denied("books.create", FICTION)
    );
    let free = server
        .call::<Book>(eve, "CreateBook", &create(RARE, "emma", "Mine"))
        .await;
    assert_eq!(free.unwrap().title, "Mine");
    let request = MoveBookRequest {
        name: format!("{RARE}/books/emma"),
        destination_parent: FICTION.into(),
    };
    let moved = server.call::<Book>(eve, "MoveBook", &request).await;
    assert_eq!(
        refusal(&moved.unwrap_err()),
        denied("books.create", FICTION)
    );
    assert_eq!(
        server
            .title(&format!("{FICTION}/books/emma"))
            .await
            .as_deref(),
        Some("Emma")
    );
}

/// Pages are made of what the caller may see, and a token names nothing else.
#[tokio::test]
async fn pages() {
    let server = Running::start().await;
    let mut request = SearchBooksRequest {
        parent: "branches/north/shelves/-".into(),
        page_size: 1,
        ..SearchBooksRequest::default()
    };
    let mut seen = Vec::new();
    loop {
        let page: SearchBooksResponse = server
            .call("session-cleo", "SearchBooks", &request)
            .await
            .unwrap();
        assert_eq!((page.total_size, page.books.len()), (3, 1));
        seen.extend(page.books.into_iter().map(|book| book.title));
        request.page_token = page.next_page_token;
        if request.page_token.is_empty() {
            break;
        }
        let other = SearchBooksRequest {
            query: "e".into(),
            ..request.clone()
        };
        let got = server
            .call::<SearchBooksResponse>("session-cleo", "SearchBooks", &other)
            .await;
        assert_eq!(refusal(&got.unwrap_err()), refused(Code::InvalidArgument));
    }
    assert_eq!(seen, ["Emma", "Ulysses", "First Folio"]);
    // Of the other branch, dan may search everything and only see his own book.
    // Not even the number of the others is for him.
    let policy = policy_with(|grants| {
        grants.retain(|grant| grant["subject"] != "dan" || grant["when"] == "book_owner");
        grants.push(json!({
            "subject": "dan", "scope": "branches/south",
            "selectors": [{ "resourceType": "library.example/Book", "operation": "search" }],
        }));
    });
    server.rule(&policy).unwrap();
    let request = SearchBooksRequest {
        parent: "branches/south/shelves/-".into(),
        ..SearchBooksRequest::default()
    };
    let page: SearchBooksResponse = server
        .call("session-dan", "SearchBooks", &request)
        .await
        .unwrap();
    let all: SearchBooksResponse = server
        .call("session-ben", "SearchBooks", &request)
        .await
        .unwrap();
    let own = all
        .books
        .iter()
        .filter(|book| book.owner.as_deref() == Some("users/dan"))
        .count();
    assert!(all.books.len() > own);
    assert_eq!(
        (page.books.len(), page.total_size),
        (own, i32::try_from(own).unwrap())
    );
}

fn outcome(operation: &Operation) -> (Vec<String>, BTreeMap<i32, crate::support::Refusal>) {
    let metadata = operation.metadata.as_ref().unwrap();
    assert_eq!(
        metadata.type_url,
        "type.googleapis.com/library.v1.LendBooksMetadata"
    );
    let failed = LendBooksMetadata::decode(&*metadata.value)
        .unwrap()
        .failed_requests
        .into_iter()
        .map(|(i, status)| {
            let code = Code::from_i32(status.code);
            (
                i,
                refusal(&Status::with_details(
                    code,
                    status.message.clone(),
                    status.encode_to_vec().into(),
                )),
            )
        });
    let lent = match &operation.result {
        Some(operation::Result::Response(response)) => {
            LendBooksResponse::decode(&*response.value).unwrap().books
        }
        _ => Vec::new(),
    };
    (
        lent.into_iter().map(|book| book.name).collect(),
        failed.collect(),
    )
}

#[tokio::test]
async fn lending() {
    let server = Running::start().await;
    let names = [
        format!("{FICTION}/books/emma"),
        format!("{RARE}/books/folio"),
        format!("{SOUTH}/books/emma"),
        format!("{FICTION}/books/none"),
    ];
    let lend = |names: &[String], partial| LendBooksRequest {
        names: names.into(),
        return_partial_success: partial,
        ..LendBooksRequest::default()
    };
    let operation: Operation = server
        .call(ADA, "LendBooks", &lend(&names, true))
        .await
        .unwrap();
    let wanted = [
        (1, refused(Code::FailedPrecondition)),
        (2, denied("books.lend", &names[2])),
        (3, refused(Code::NotFound)),
    ];
    assert_eq!(
        outcome(&operation),
        (vec![names[0].clone()], BTreeMap::from(wanted))
    );

    // Only who began it can look at it, and only while it still could begin it.
    let rpc = "google.longrunning.Operations/GetOperation";
    let request = GetOperationRequest {
        name: operation.name.clone(),
    }
    .encode_to_vec();
    let again = server.raw(ADA, rpc, request.clone()).await.unwrap();
    assert_eq!(Operation::decode(&*again).unwrap(), operation);
    let (status, body) = server
        .http(ADA, "GET", &format!("/v1/{}", operation.name), "")
        .await;
    assert_eq!(
        (status, body["name"].as_str()),
        (200, Some(operation.name.as_str()))
    );
    assert_eq!(body["response"]["books"][0]["name"], names[0]);
    let got = server.raw("session-ben", rpc, request.clone()).await;
    assert_eq!(refusal(&got.unwrap_err()), denied("", &operation.name));

    // Without partial results nothing is lent.
    let ulysses = format!("{FICTION}/books/ulysses");
    let got = server
        .call::<Operation>(
            ADA,
            "LendBooks",
            &lend(&[ulysses.clone(), names[1].clone()], false),
        )
        .await;
    assert_eq!(
        refusal(&got.unwrap_err()),
        refused(Code::FailedPrecondition)
    );
    server
        .call::<Operation>(ADA, "LendBooks", &lend(&[ulysses], false))
        .await
        .expect("it was not lent before");

    // The operation fails if every item does, and the call that began it does not.
    let none: Operation = server
        .call(ADA, "LendBooks", &lend(&names[..3], true))
        .await
        .unwrap();
    assert_eq!(outcome(&none).1.len(), 3);
    let Some(operation::Result::Error(error)) = none.result else {
        panic!("{none:?}")
    };
    assert_eq!(Code::from_i32(error.code), Code::Aborted);
    assert_eq!(
        error.message,
        "None of the requests succeeded, refer to the LendBooksMetadata.failed_requests for individual error details"
    );

    server
        .rule(&policy_with(|grants| drop(grants.remove(0))))
        .unwrap();
    let got = server.raw(ADA, rpc, request).await;
    assert_eq!(refusal(&got.unwrap_err()), denied("", &operation.name));
}

/// What an agent does is on record, and it does nothing that is not.
#[tokio::test]
async fn audit() {
    let server = Running::start().await;
    let sql = "SELECT coalesce(group_concat(agent || ' for ' || subject || ': ' || effects, '; ' ORDER BY id), '') FROM audit";
    let recorded = || -> String {
        server
            .store
            .begin(Access::Read)
            .unwrap()
            .query_row(sql, [], |row| row.get(0))
            .unwrap()
    };
    let emma = format!("{FICTION}/books/emma");
    let agent = delegated(&json!({ "scope": "books.write" }));
    server
        .call::<Book>(ADA, "UpdateBook", &update(&emma, "by herself"))
        .await
        .unwrap();
    let tried = UpdateBookRequest {
        validate_only: true,
        ..update(&emma, "tried")
    };
    server
        .call::<Book>(&agent, "UpdateBook", &tried)
        .await
        .unwrap();
    let batch = BatchUpdateBooksRequest {
        parent: String::new(),
        requests: vec![
            update(&emma, "lost"),
            update(&format!("{FICTION}/books/none"), "lost"),
        ],
    };
    let got = server
        .call::<BatchUpdateBooksResponse>(&agent, "BatchUpdateBooks", &batch)
        .await;
    assert_eq!(refusal(&got.unwrap_err()), refused(Code::NotFound));
    assert_eq!(recorded(), "");
    server
        .call::<Book>(&agent, "UpdateBook", &update(&emma, "by an agent"))
        .await
        .unwrap();
    assert_eq!(recorded(), format!("helper for ada: write {emma}"));

    let transaction = server.store.begin(Access::Write).unwrap();
    transaction.execute("DROP TABLE audit", []).unwrap();
    transaction.commit().unwrap();
    let got = server
        .call::<Book>(&agent, "UpdateBook", &update(&emma, "off the record"))
        .await;
    assert_eq!(got.unwrap_err().code(), Code::Internal);
    assert_eq!(server.title(&emma).await.as_deref(), Some("by an agent"));
}

/// A policy that is not valid changes nothing.
#[tokio::test]
async fn invalid_policies() {
    let server = Running::start().await;
    let read = json!([{ "resourceType": "library.example/Book", "accessClass": "READ" }]);
    let maps = json!([{ "resourceType": "library.example/Map", "accessClass": "READ" }]);
    let permit = json!({ "subject": "eve", "selectors": read, "scope": "" });
    for (about, policy) in [
        (
            "no such type",
            json!({ "grants": [{ "subject": "eve", "selectors": maps, "scope": "" }] }),
        ),
        (
            "a bad scope",
            json!({ "grants": [{ "subject": "eve", "selectors": read, "scope": "branches//x" }] }),
        ),
        (
            "a bad forbid",
            json!({ "grants": [permit, { "subject": "eve", "forbid": true, "selectors": read, "scope": "branches/a%2Fb" }] }),
        ),
        (
            "a bad parent",
            json!({ "grants": [permit], "visibleParents": [{ "subject": "eve", "scope": "branches/a%2Fb" }] }),
        ),
        (
            "no such role",
            json!({ "grants": [{ "subject": "eve", "roles": ["owner"], "scope": "" }] }),
        ),
        (
            "a bad predicate",
            json!({ "grants": [{ "subject": "eve", "when": "is_monday", "selectors": read, "scope": "" }] }),
        ),
        (
            "an unknown field",
            json!({ "grants": [{ "subject": "eve", "selectors": read, "scope": "", "except": "branches/south" }] }),
        ),
    ] {
        assert!(server.rule(&policy.to_string()).is_err(), "{about}");
    }
    assert_eq!(
        server
            .title(&format!("{FICTION}/books/emma"))
            .await
            .as_deref(),
        Some("Emma")
    );
    let eve = server
        .call::<Book>(
            "session-eve",
            "UpdateBook",
            &update(&format!("{FICTION}/books/emma"), "Mine"),
        )
        .await;
    assert_eq!(
        refusal(&eve.unwrap_err()),
        denied("books.update", &format!("{FICTION}/books/emma"))
    );
}

/// Asks what a caller may do at the service root and at each shelf.
async fn contexts(
    server: &Running,
    token: &str,
    shelves: &[&str],
    floor: &str,
) -> Result<QueryPermissionContextsResponse, Status> {
    let root = Target::ServiceRoot(ServiceRoot {});
    let shelves = shelves
        .iter()
        .map(|shelf| Target::Resource((*shelf).into()));
    let request = QueryPermissionContextsRequest {
        service: "library.example".into(),
        anchors: std::iter::once(root)
            .chain(shelves)
            .map(|target| Anchor {
                target: Some(target),
            })
            .collect(),
        max_profile: Profile::ScopedClaims.into(),
        min_snapshot_token: floor.into(),
    };
    let response = server.raw(token, CONTEXTS, request.encode_to_vec()).await?;
    Ok(QueryPermissionContextsResponse::decode(&*response).unwrap())
}

/// A token stands for one state of the policy. It is the same for every caller,
/// and a state that comes back is a new one (§3.6, §3.8).
#[tokio::test]
async fn revisions() {
    let server = Running::start().await;
    let token = async |user: &str| {
        contexts(&server, user, &[], "")
            .await
            .unwrap()
            .snapshot_token
    };
    let first = token(ADA).await;
    assert_eq!(token("session-dan").await, first);
    let (before, without) = (bindings(), r#"{"teams":[]}"#);
    server.app.publish(&before).unwrap();
    assert_eq!(token(ADA).await, first, "the same bindings");
    server.app.publish(without).unwrap();
    let second = token("session-dan").await;
    server.app.publish(&before).unwrap();
    let third = token(ADA).await;
    assert!(
        first != second && second != third && third != first,
        "{first}, {second}, {third}"
    );

    // Another server with the same database counts on. This one is then behind,
    // and says so to who has seen the other.
    let other = server.beside().await;
    other.app.publish(without).unwrap();
    let newer = contexts(&other, ADA, &[], "").await.unwrap().snapshot_token;
    let authority = third.split(':').nth(1).unwrap();
    for (floor, wanted) in [
        (first, None),
        (third.clone(), None),
        (newer.clone(), Some(Code::Unavailable)),
        (format!("v1:{authority}:2:0"), Some(Code::Unavailable)),
        ("v1:other:9:9".into(), None),
        ("yesterday".into(), Some(Code::InvalidArgument)),
        (
            format!("{third}0000000000000000000"),
            Some(Code::InvalidArgument),
        ),
    ] {
        let got = contexts(&server, ADA, &[], &floor).await;
        assert_eq!(
            got.err().map(|status| refusal(&status)),
            wanted.map(refused),
            "{floor}"
        );
    }
    // A copy of the database tells its revisions from those of the first one, once
    // its identity is gone.
    server.meddle("DELETE FROM identity");
    let copy = server.beside().await;
    copy.app.publish(&before).unwrap();
    let token = contexts(&copy, ADA, &[], &newer)
        .await
        .unwrap()
        .snapshot_token;
    assert_ne!(token.split(':').nth(1), newer.split(':').nth(1));
}

/// What was computed for an anchor is not computed again, until it is old.
#[tokio::test]
async fn shared_proofs() {
    let server = Running::start().await;
    let first = contexts(&server, ADA, &[FICTION], "").await.unwrap();
    assert_eq!(server.app.service.proofs(), 2, "one for each anchor");
    let more = contexts(&server, ADA, &[RARE, FICTION], "").await.unwrap();
    assert_eq!(server.app.service.proofs(), 3);
    assert_eq!(more.contexts.len(), 3);
    // Another session of the same user has a context of its own, from the same
    // proofs. Another user has other rights.
    let agent = delegated(&json!({}));
    contexts(&server, "session-ben", &[], "").await.unwrap();
    contexts(&server, &agent, &[], "").await.unwrap();
    assert_eq!(server.app.service.proofs(), 5);
    let same = contexts(&server, ADA, &[FICTION], "").await.unwrap();
    assert_eq!(
        (&same.contexts, same.expire_time),
        (&first.contexts, first.expire_time),
        "it is as old as its proofs"
    );
    server.ahead.store(301, Ordering::Relaxed);
    let later = contexts(&server, ADA, &[FICTION], "").await.unwrap();
    assert_eq!(later.contexts, first.contexts);
    assert!(later.expire_time.unwrap().seconds > first.expire_time.unwrap().seconds);
    server
        .rule(&policy_with(|grants| drop(grants.remove(0))))
        .unwrap();
    assert_eq!(
        server.app.service.proofs(),
        0,
        "another policy has other proofs"
    );
    assert_ne!(
        contexts(&server, ADA, &[FICTION], "")
            .await
            .unwrap()
            .contexts,
        first.contexts
    );
}

/// Nobody is told about anybody else.
#[tokio::test]
async fn contexts_of_nobody() {
    let server = Running::start().await;
    let got = contexts(&server, "", &[], "").await;
    assert_eq!(refusal(&got.unwrap_err()), refused(Code::Unauthenticated));
    let (status, body) = server
        .http(
            "",
            "POST",
            "/v1:queryPermissionContexts",
            r#"{"service":"library.example","anchors":[{"serviceRoot":{}}]}"#,
        )
        .await;
    assert_eq!(refusal_of(status, &body), refused(Code::Unauthenticated));
}
