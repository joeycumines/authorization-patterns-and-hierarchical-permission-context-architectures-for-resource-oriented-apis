//! The client of the crate beside a running server: what it offers is what the
//! server allows.

use crate::support::{FICTION, LIBRARY, RARE, Running, SOUTH, policy_with};
use authz::Name;
use authz::client::{
    Client, Delivery, Features, Offer, Receipt, RefreshAction, Retention, Ticket, Verdict,
};
use authz::context::{Profile, Query, Response};
use authz::descriptor::{AuthzExtensions, Catalog};
use authz::freshness::Timestamp;
use authz::policy::Ceiling;
use authz::request::{Call, Encoding};
use authz_tonic::{CONTEXTS, DESCRIPTORS_PATH};
use http_body_util::BodyExt;
use library_server::api::API;
use library_server::api::proto::library::v1::{
    Book, DeleteBookRequest, GetBookRequest, UpdateBookRequest,
};
use prost::Message;
use prost_reflect::{DescriptorPool, DynamicMessage};
use prost_types::{FileDescriptorProto, FileDescriptorSet};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::time::{SystemTime, UNIX_EPOCH};
use tonic_reflection::pb::v1::ServerReflectionRequest;
use tonic_reflection::pb::v1::server_reflection_client::ServerReflectionClient;
use tonic_reflection::pb::v1::server_reflection_request::MessageRequest;
use tonic_reflection::pb::v1::server_reflection_response::MessageResponse;

pub fn now() -> Timestamp {
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    Timestamp::new(i64::try_from(now.as_secs()).unwrap(), 0).unwrap()
}

/// The descriptors that the server publishes, with their tag.
pub async fn published(server: &Running) -> (Vec<u8>, String) {
    let response = server.send("GET", DESCRIPTORS_PATH, &[], "").await;
    let etag = response.headers()["etag"].to_str().unwrap().to_owned();
    (
        response
            .into_body()
            .collect()
            .await
            .unwrap()
            .to_bytes()
            .into(),
        etag,
    )
}

fn extensions(descriptors: &[u8]) -> AuthzExtensions {
    AuthzExtensions::find(descriptors, "library.options.v1")
        .unwrap()
        .unwrap()
}

pub fn client(descriptors: &[u8], retention: Retention) -> Client {
    Client::from_descriptors(
        descriptors,
        LIBRARY,
        extensions(descriptors),
        Features::FieldGuards,
        "session",
        retention,
    )
    .unwrap()
}

async fn fetch(server: &Running, token: &str, query: &Query) -> Vec<u8> {
    server
        .raw(token, CONTEXTS, query.encode_protobuf())
        .await
        .unwrap()
}

async fn deliver(
    server: &Running,
    token: &str,
    client: &mut Client,
    (query, ticket): (Query, Ticket),
) -> Receipt {
    let bytes = fetch(server, token, &query).await;
    client.finish(
        ticket,
        Delivery::RawBytes {
            encoding: Encoding::Protobuf,
            bytes,
        },
        now(),
    )
}

/// Calls that differ in what they need, and what they are about.
fn attempts() -> Vec<(&'static str, String, Vec<u8>)> {
    let mut attempts = Vec::new();
    for shelf in [FICTION, RARE, SOUTH] {
        let name = format!("{shelf}/books/none");
        let change = |change: Book| {
            let book = Some(Book {
                name: name.clone(),
                ..change
            });
            UpdateBookRequest {
                book,
                validate_only: true,
                ..UpdateBookRequest::default()
            }
            .encode_to_vec()
        };
        attempts.push((
            "GetBook",
            name.clone(),
            GetBookRequest { name: name.clone() }.encode_to_vec(),
        ));
        attempts.push((
            "UpdateBook",
            name.clone(),
            change(Book {
                title: "A".into(),
                ..Book::default()
            }),
        ));
        // The guard of the field holds for its default value too.
        attempts.push((
            "UpdateBook",
            name.clone(),
            change(Book {
                owner: Some(String::new()),
                ..Book::default()
            }),
        ));
        let deletion = DeleteBookRequest {
            name: name.clone(),
            allow_missing: true,
        };
        attempts.push(("DeleteBook", name.clone(), deletion.encode_to_vec()));
    }
    attempts
}

/// Makes each attempt and holds the advice against what comes of it. Returns how
/// often the client was sure.
async fn compare(server: &Running, token: &str, offer: impl Fn(Call<'_>) -> Offer) -> usize {
    let mut sure = 0;
    for (method, name, body) in attempts() {
        let rpc = format!("{LIBRARY}/{method}");
        let verdict = verdict(offer(Call::protobuf(&rpc, &body)));
        let got = server.raw(token, &rpc, body).await;
        let denied = got.is_err_and(|status| status.code() == tonic::Code::PermissionDenied);
        match verdict {
            Verdict::Allow => assert!(!denied, "{token} {method} {name}"),
            Verdict::DenyPolicy | Verdict::DenyCeiling => {
                assert!(denied, "{token} {method} {name}")
            }
            _ => continue,
        }
        sure += 1;
    }
    sure
}

pub fn verdict(offer: Offer) -> Verdict {
    let Offer::Atomic(verdict) = offer else {
        panic!("no attempt is a batch")
    };
    verdict
}

/// The simplest client keeps nothing, and asks for the service root each time.
#[tokio::test]
async fn a_client_without_a_cache() {
    let server = Running::start().await;
    let (descriptors, etag) = published(&server).await;
    let catalog = Catalog::interpret_with(&descriptors, LIBRARY, extensions(&descriptors)).unwrap();
    for user in ["ada", "ben", "cleo", "dan", "eve"] {
        let token = format!("session-{user}");
        let query = Query {
            service: "library.example".into(),
            anchors: vec![Name::root()],
            maximum: Profile::GrantShaped,
            floor: None,
        };
        let response = Response::decode_protobuf(&fetch(&server, &token, &query).await).unwrap();
        let root = catalog.root_snapshot(&response, Some(&etag), now());
        assert!(root.accepted(), "{user}");
        assert_eq!(root.refresh(), RefreshAction::None);
        compare(&server, &token, |call| {
            root.advice().offer(call, &Ceiling::Unrestricted).unwrap()
        })
        .await;
    }
}

#[tokio::test]
async fn a_client_with_one_snapshot() {
    let server = Running::start().await;
    let (descriptors, etag) = published(&server).await;
    let mut client = client(&descriptors, Retention::Single)
        .with_etag(&etag)
        .unwrap();
    let fetch = client.dispatch_root().unwrap();
    assert!(
        deliver(&server, "session-ben", &mut client, fetch)
            .await
            .accepted()
    );
    let sure = compare(&server, "session-ben", |call| {
        client
            .at(now())
            .offer(call, &Ceiling::Unrestricted)
            .unwrap()
    })
    .await;
    assert!(sure > 0);
    // The policy changes, and the client learns of it with its next reply.
    server.app.publish("{}").unwrap();
    let fetch = client.dispatch_root().unwrap();
    assert!(
        deliver(&server, "session-ben", &mut client, fetch)
            .await
            .accepted()
    );
    let body = GetBookRequest {
        name: format!("{FICTION}/books/emma"),
    }
    .encode_to_vec();
    let rpc = format!("{LIBRARY}/GetBook");
    let offer = client
        .at(now())
        .offer(Call::protobuf(&rpc, &body), &Ceiling::Unrestricted)
        .unwrap();
    // A missing claim only says that nothing is known to be allowed (§4.4).
    assert_eq!(verdict(offer), Verdict::Unloaded);
}

/// A client with an entry for each place asks about many at once, and takes the
/// replies in any order.
#[tokio::test]
async fn a_client_with_many_snapshots() {
    let server = Running::start().await;
    let (descriptors, etag) = published(&server).await;
    for user in ["ada", "ben", "cleo", "dan", "eve"] {
        let token = format!("session-{user}");
        let mut client = client(&descriptors, Retention::Multi)
            .with_etag(&etag)
            .unwrap();
        let shelf = |shelf: &str| vec![shelf.parse::<Name>().unwrap()];
        let first = client
            .dispatch(vec![Name::root()], Profile::ScopedClaims)
            .unwrap();
        assert!(
            deliver(&server, &token, &mut client, first)
                .await
                .accepted()
        );
        let fiction = client
            .dispatch(shelf(FICTION), Profile::ScopedClaims)
            .unwrap();
        let others = client
            .dispatch(
                [RARE, SOUTH].map(|name| name.parse().unwrap()).into(),
                Profile::ScopedClaims,
            )
            .unwrap();
        assert!(
            deliver(&server, &token, &mut client, others)
                .await
                .accepted()
        );
        assert!(
            deliver(&server, &token, &mut client, fiction)
                .await
                .accepted()
        );
        let offer = |call: Call<'_>| {
            client
                .at(now())
                .with_profile(Profile::ScopedClaims)
                .offer(call, &Ceiling::Unrestricted)
                .unwrap()
        };
        let sure = compare(&server, &token, offer).await;
        assert!(sure > 0, "{user}");
    }
    // A reply that was asked for before the policy changed comes after it.
    let mut client = client(&descriptors, Retention::Multi)
        .with_etag(&etag)
        .unwrap();
    let root = client.dispatch_root().unwrap();
    assert!(
        deliver(&server, "session-ada", &mut client, root)
            .await
            .accepted()
    );
    let (query, late) = client.dispatch_root().unwrap();
    let old = fetch(&server, "session-ada", &query).await;
    server.rule(&policy_with(|grants| grants.push(json!({
        "subject": "ada", "scope": "", "forbid": true, "selectors": [{ "resourceType": "*", "accessClass": "READ" }],
    })))).unwrap();
    let new = client.dispatch_root().unwrap();
    assert!(
        deliver(&server, "session-ada", &mut client, new)
            .await
            .accepted()
    );
    let receipt = client.finish(
        late,
        Delivery::RawBytes {
            encoding: Encoding::Protobuf,
            bytes: old,
        },
        now(),
    );
    assert!(!receipt.accepted());
    let body = GetBookRequest {
        name: format!("{FICTION}/books/emma"),
    }
    .encode_to_vec();
    let rpc = format!("{LIBRARY}/GetBook");
    let offer = client
        .at(now())
        .offer(Call::protobuf(&rpc, &body), &Ceiling::Unrestricted)
        .unwrap();
    // A missing claim only says that nothing is known to be allowed (§4.4).
    assert_eq!(verdict(offer), Verdict::Unloaded);
}

/// Asks the reflection service for a symbol and all that it imports.
async fn reflect(server: &Running, symbol: &str) -> Vec<u8> {
    let mut client = ServerReflectionClient::new(server.channel.clone());
    let mut files = BTreeMap::new();
    let mut wanted = vec![MessageRequest::FileContainingSymbol(symbol.into())];
    while let Some(request) = wanted.pop() {
        let request = ServerReflectionRequest {
            host: String::new(),
            message_request: Some(request),
        };
        let mut replies = client
            .server_reflection_info(tokio_stream::once(request))
            .await
            .unwrap()
            .into_inner();
        let Some(MessageResponse::FileDescriptorResponse(reply)) =
            replies.message().await.unwrap().unwrap().message_response
        else {
            panic!("not found");
        };
        for bytes in reply.file_descriptor_proto {
            // The unknown fields of the options are the declarations.
            let file = FileDescriptorProto::decode(&*bytes).unwrap();
            let new = file
                .dependency
                .iter()
                .filter(|name| !files.contains_key(*name));
            wanted.extend(new.cloned().map(MessageRequest::FileByFilename));
            files.insert(file.name.clone().unwrap(), bytes);
        }
    }
    // The set has its files in the order of their imports.
    let mut set = Vec::new();
    while !files.is_empty() {
        let ready = files.iter().find(|(_, bytes)| {
            FileDescriptorProto::decode(&***bytes)
                .unwrap()
                .dependency
                .iter()
                .all(|name| !files.contains_key(name))
        });
        let name = ready.expect("no import is circular").0.clone();
        let bytes = files.remove(&name).unwrap();
        // The field of a FileDescriptorSet, with the bytes as they were sent.
        set.push(0x0a);
        prost::encode_length_delimiter(bytes.len(), &mut set).unwrap();
        set.extend(bytes);
    }
    assert!(FileDescriptorSet::decode(&*set).is_ok());
    set
}

fn interpretation(descriptors: &[u8]) -> Value {
    let catalog = Catalog::interpret_with(descriptors, LIBRARY, extensions(descriptors)).unwrap();
    let mut manifest: Value = serde_json::from_slice(&catalog.manifest().unwrap()).unwrap();
    manifest.as_object_mut().unwrap().remove("descriptorEtag");
    manifest
}

/// The same descriptors without the guard of `Book.owner`, as a server before
/// this one could have had them.
fn without_guard(descriptors: &[u8]) -> Vec<u8> {
    fn named<'a>(
        list: &'a mut prost_reflect::Value,
        field: &str,
        name: &str,
    ) -> &'a mut DynamicMessage {
        let messages = list
            .as_list_mut()
            .unwrap()
            .iter_mut()
            .map(|value| value.as_message_mut().unwrap());
        messages
            .into_iter()
            .find(|message| message.get_field_by_name(field).unwrap().as_str() == Some(name))
            .unwrap()
    }
    let set = DescriptorPool::global()
        .get_message_by_name("google.protobuf.FileDescriptorSet")
        .unwrap();
    let mut set = DynamicMessage::decode(set, descriptors).unwrap();
    let file = named(
        set.get_field_by_name_mut("file").unwrap(),
        "package",
        "library.v1",
    );
    let book = named(
        file.get_field_by_name_mut("message_type").unwrap(),
        "name",
        "Book",
    );
    named(
        book.get_field_by_name_mut("field").unwrap(),
        "name",
        "owner",
    )
    .clear_field_by_name("options");
    set.encode_to_vec()
}

/// Reflection has no tag. A client records that of the first reply, and looks at
/// the descriptors once more, because the server can have been replaced between
/// the two (§4.2).
#[tokio::test]
async fn a_client_of_reflection() {
    let server = Running::start().await;
    let live = reflect(&server, LIBRARY).await;
    assert_eq!(interpretation(&live), interpretation(API.descriptors()));
    for (first, is_old) in [(live.clone(), false), (without_guard(&live), true)] {
        let mut client = client(&first, Retention::Single);
        let root = client.dispatch_root().unwrap();
        assert!(
            deliver(&server, "session-cleo", &mut client, root)
                .await
                .accepted()
        );
        let etag = client.loaded_etag().expect("that of the reply").to_owned();

        // The server guards the owner, and the older descriptors do not say so.
        let book = Some(Book {
            name: format!("{FICTION}/books/emma"),
            owner: Some(String::new()),
            ..Book::default()
        });
        let body = UpdateBookRequest {
            book,
            ..UpdateBookRequest::default()
        }
        .encode_to_vec();
        let rpc = format!("{LIBRARY}/UpdateBook");
        let offer = client
            .at(now())
            .offer(Call::protobuf(&rpc, &body), &Ceiling::Unrestricted)
            .unwrap();
        assert_eq!(verdict(offer) == Verdict::Allow, is_old);

        let again = reflect(&server, LIBRARY).await;
        assert_eq!(interpretation(&again) != interpretation(&first), is_old);
        if is_old {
            client
                .refresh_descriptors(
                    &again,
                    LIBRARY,
                    extensions(&again),
                    Features::FieldGuards,
                    &etag,
                )
                .unwrap();
            let root = client.dispatch_root().unwrap();
            assert!(
                deliver(&server, "session-cleo", &mut client, root)
                    .await
                    .accepted()
            );
        }
        let sure = compare(&server, "session-cleo", |call| {
            client
                .at(now())
                .offer(call, &Ceiling::Unrestricted)
                .unwrap()
        })
        .await;
        assert!(sure > 0);
    }
}
