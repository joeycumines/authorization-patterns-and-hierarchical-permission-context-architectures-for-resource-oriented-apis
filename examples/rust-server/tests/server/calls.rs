//! The calls that all servers of this API have to answer alike.

use crate::support::{Refusal, Running, code_of, denied, refusal, refusal_of, refused};
use library_server::api::API;
use prost_reflect::{DynamicMessage, MessageDescriptor};
use serde::Deserialize;
use serde_json::Value;
use tonic::Code;

#[derive(Deserialize)]
struct Fixture {
    calls: Vec<Call>,
}

#[derive(Deserialize)]
struct Call {
    about: String,
    rpc: String,
    /// Nobody if it is not there.
    caller: Option<String>,
    request: Value,
    /// Not every method has a route.
    http: Option<Http>,
    reply: Option<Value>,
    error: Option<Error>,
}

#[derive(Deserialize)]
struct Http {
    method: String,
    path: String,
    #[serde(default)]
    body: String,
}

#[derive(Deserialize)]
struct Error {
    code: String,
    #[serde(default)]
    permission: String,
    #[serde(default)]
    resource: String,
}

impl Error {
    fn wanted(&self) -> Refusal {
        match code_of(&self.code) {
            Code::PermissionDenied => denied(&self.permission, &self.resource),
            code => refused(code),
        }
    }
}

fn read(message: MessageDescriptor, json: &Value) -> DynamicMessage {
    DynamicMessage::deserialize(message, json).expect("the fixture fits the API")
}

#[tokio::test]
async fn both_ports_answer_alike() {
    let fixture: Fixture = serde_json::from_str(include_str!(
        "../../../../tests/fixtures/library.calls.json"
    ))
    .unwrap();
    let server = Running::start().await;
    assert!(!fixture.calls.is_empty());
    for call in fixture.calls {
        let about = &call.about;
        let token = call
            .caller
            .map(|caller| format!("session-{caller}"))
            .unwrap_or_default();
        let method = API.method(&call.rpc);
        let request = method
            .as_ref()
            .map(|method| prost::Message::encode_to_vec(&read(method.input(), &call.request)));
        let wanted = match (&call.error, &call.reply) {
            (Some(error), None) => Err(error.wanted()),
            (None, Some(reply)) => Ok(read(method.as_ref().unwrap().output(), reply)),
            _ => panic!("{about}: either a reply or an error"),
        };
        let got = server
            .raw(&token, &call.rpc, request.unwrap_or_default())
            .await;
        let got = got.map(|reply| {
            DynamicMessage::decode(method.as_ref().unwrap().output(), &*reply).unwrap()
        });
        assert_eq!(
            got.map_err(|status| refusal(&status)),
            wanted,
            "{about}, by gRPC"
        );
        if let Some(Http {
            method: verb,
            path,
            body,
        }) = call.http
        {
            let (status, got) = server.http(&token, &verb, &path, &body).await;
            let got = if status == 200 {
                Ok(read(method.unwrap().output(), &got))
            } else {
                Err(refusal_of(status, &got))
            };
            assert_eq!(got, wanted, "{about}, by HTTP");
        }
    }
}
