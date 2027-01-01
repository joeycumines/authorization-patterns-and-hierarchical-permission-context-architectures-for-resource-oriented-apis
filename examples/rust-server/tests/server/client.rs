//! What any client of the two ports sees.

use bytes::{Buf, BufMut, Bytes};
use http_body_util::{BodyExt, Full};
use hyper_util::client::legacy::connect::HttpConnector;
use serde_json::Value;
use tonic::codec::{Codec, DecodeBuf, Decoder, EncodeBuf, Encoder};
use tonic::transport::Channel;
use tonic::{Request, Status};

/// Sends and receives messages as they are.
#[derive(Clone, Copy, Default)]
pub struct Raw;

impl Codec for Raw {
    type Encode = Vec<u8>;
    type Decode = Vec<u8>;
    type Encoder = Self;
    type Decoder = Self;
    fn encoder(&mut self) -> Self {
        Self
    }
    fn decoder(&mut self) -> Self {
        Self
    }
}

impl Encoder for Raw {
    type Item = Vec<u8>;
    type Error = Status;
    fn encode(&mut self, item: Vec<u8>, into: &mut EncodeBuf<'_>) -> Result<(), Status> {
        into.put(&*item);
        Ok(())
    }
}

impl Decoder for Raw {
    type Item = Vec<u8>;
    type Error = Status;
    fn decode(&mut self, from: &mut DecodeBuf<'_>) -> Result<Option<Vec<u8>>, Status> {
        Ok(Some(from.copy_to_bytes(from.remaining()).to_vec()))
    }
}

pub fn connect(grpc: &str) -> Channel {
    Channel::from_shared(grpc.to_owned())
        .unwrap()
        .connect_lazy()
}

/// The clients of one server.
pub struct Client {
    pub channel: Channel,
    pub url: String,
    web: hyper_util::client::legacy::Client<HttpConnector, Full<Bytes>>,
}

impl Client {
    pub fn new(grpc: &str, url: String) -> Self {
        let executor = hyper_util::rt::TokioExecutor::new();
        Self {
            channel: connect(grpc),
            url,
            web: hyper_util::client::legacy::Client::builder(executor).build_http(),
        }
    }

    /// The response to a call with these bytes, and nothing that a generated
    /// client would make of them.
    pub async fn raw(&self, token: &str, rpc: &str, message: Vec<u8>) -> Result<Vec<u8>, Status> {
        self.send_raw(authorized(token, message), rpc).await
    }

    pub async fn send_raw(&self, request: Request<Vec<u8>>, rpc: &str) -> Result<Vec<u8>, Status> {
        let mut grpc = tonic::client::Grpc::new(self.channel.clone());
        grpc.ready()
            .await
            .map_err(|error| Status::unknown(error.to_string()))?;
        let path = format!("/{rpc}").parse().unwrap();
        Ok(grpc.unary(request, path, Raw).await?.into_inner())
    }

    pub async fn stream(
        &self,
        token: &str,
        rpc: &str,
        message: Vec<u8>,
    ) -> Result<tonic::Streaming<Vec<u8>>, Status> {
        let mut grpc = tonic::client::Grpc::new(self.channel.clone());
        grpc.ready()
            .await
            .map_err(|error| Status::unknown(error.to_string()))?;
        let path = format!("/{rpc}").parse().unwrap();
        Ok(grpc
            .server_streaming(authorized(token, message), path, Raw)
            .await?
            .into_inner())
    }

    /// Sends a request as it is, with the headers as they are. They can have bytes
    /// that are no ASCII.
    pub async fn send(
        &self,
        verb: &str,
        path: &str,
        headers: &[(&str, &str)],
        body: &str,
    ) -> http::Response<hyper::body::Incoming> {
        let mut request = http::Request::builder()
            .method(verb)
            .uri(format!("{}{path}", self.url));
        for (name, value) in headers {
            let value = http::HeaderValue::from_bytes(value.as_bytes()).unwrap();
            request = request.header(*name, value);
        }
        self.web
            .request(request.body(Full::from(body.to_owned())).unwrap())
            .await
            .unwrap()
    }

    /// The status and the body of a response over HTTP.
    pub async fn http(&self, token: &str, verb: &str, path: &str, body: &str) -> (u16, Value) {
        let bearer = format!("Bearer {token}");
        let response = self
            .send(verb, path, &[("authorization", &bearer)], body)
            .await;
        let status = response.status().as_u16();
        let body = response.into_body().collect().await.unwrap().to_bytes();
        (
            status,
            if body.is_empty() {
                Value::Null
            } else {
                serde_json::from_slice(&body).unwrap()
            },
        )
    }
}

pub fn authorized<T>(token: &str, message: T) -> Request<T> {
    let mut request = Request::new(message);
    if !token.is_empty() {
        request
            .metadata_mut()
            .insert("authorization", format!("Bearer {token}").parse().unwrap());
    }
    request
}
