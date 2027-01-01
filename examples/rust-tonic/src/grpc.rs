//! The gRPC port. The messages of the API pass through it as bytes, because the
//! decoder of a generated server would answer a malformed one before anybody
//! has asked who may call.

use crate::authn::{Chain, Credentials, Visitor, bearer};
use crate::failure::tell;
use crate::{Application, Failure, Service};
use authz::request::{EncodedCall, Encoding};
use axum::body::Body;
use axum::extract::{Request, State};
use axum::response::Response;
use bytes::{Buf, BufMut, Bytes};
use serde::Serialize;
use std::pin::Pin;
use std::sync::Arc;
use tokio_stream::{Stream, StreamExt};
use tonic::codec::{Codec, CompressionEncoding, DecodeBuf, Decoder, EncodeBuf, Encoder};
use tonic::server::{ClientStreamingService, Grpc, ServerStreamingService, UnaryService};
use tonic::{Status, Streaming};

/// The most that a request, or one message of a stream, can bring.
pub const MOST_BYTES: usize = 4 << 20;

type Pending<T> = Pin<Box<dyn Future<Output = Result<T, Status>> + Send>>;

/// Leaves messages as they are.
#[derive(Clone, Copy, Default)]
struct Raw;

impl Codec for Raw {
    type Encode = Bytes;
    type Decode = Bytes;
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
    type Item = Bytes;
    type Error = Status;

    fn encode(&mut self, item: Bytes, into: &mut EncodeBuf<'_>) -> Result<(), Status> {
        into.put(item);
        Ok(())
    }
}

impl Decoder for Raw {
    type Item = Bytes;
    type Error = Status;

    fn decode(&mut self, from: &mut DecodeBuf<'_>) -> Result<Option<Bytes>, Status> {
        Ok(Some(from.copy_to_bytes(from.remaining())))
    }
}

/// One call by a known caller.
struct Visit<A: Application, F> {
    service: Arc<Service<A, F>>,
    visitor: Arc<Visitor<F>>,
    rpc: String,
}

impl<A: Application, F> Visit<A, F> {
    fn encoded(&self, body: &Bytes) -> EncodedCall {
        EncodedCall {
            rpc: self.rpc.clone(),
            encoding: Encoding::Protobuf,
            body: body.to_vec(),
        }
    }

    fn telling(&self) -> impl Fn(Failure) -> Status + Send + 'static {
        let (domain, rpc) = (self.service.program.api.domain(), self.rpc.clone());
        move |failure| tell(domain, &rpc, failure)
    }
}

impl<A: Application, F: Serialize + Send + Sync + 'static> UnaryService<Bytes> for Visit<A, F> {
    type Response = Bytes;
    type Future = Pending<tonic::Response<Bytes>>;

    fn call(&mut self, request: tonic::Request<Bytes>) -> Self::Future {
        let (service, visitor) = (Arc::clone(&self.service), Arc::clone(&self.visitor));
        let (call, tell) = (self.encoded(request.get_ref()), self.telling());
        Box::pin(async move {
            let answer = service.unary(visitor, call).await.map_err(tell);
            answer.map(|response| tonic::Response::new(response.into()))
        })
    }
}

impl<A: Application, F: Serialize + Send + Sync + 'static> ServerStreamingService<Bytes>
    for Visit<A, F>
{
    type Response = Bytes;
    type ResponseStream = Pin<Box<dyn Stream<Item = Result<Bytes, Status>> + Send>>;
    type Future = Pending<tonic::Response<Self::ResponseStream>>;

    fn call(&mut self, request: tonic::Request<Bytes>) -> Self::Future {
        let (service, visitor) = (Arc::clone(&self.service), Arc::clone(&self.visitor));
        let (call, tell) = (self.encoded(request.get_ref()), self.telling());
        Box::pin(async move {
            // Not even headers are sent before the call is admitted.
            let messages = service.follow(visitor, call).await.map_err(&tell)?;
            let messages = messages.map(move |message| message.map(Bytes::from).map_err(&tell));
            Ok(tonic::Response::new(
                Box::pin(messages) as Self::ResponseStream
            ))
        })
    }
}

impl<A: Application, F: Serialize + Send + Sync + 'static> ClientStreamingService<Bytes>
    for Visit<A, F>
{
    type Response = Bytes;
    type Future = Pending<tonic::Response<Bytes>>;

    fn call(&mut self, request: tonic::Request<Streaming<Bytes>>) -> Self::Future {
        let (service, visitor) = (Arc::clone(&self.service), Arc::clone(&self.visitor));
        let (rpc, tell) = (self.rpc.clone(), self.telling());
        Box::pin(async move {
            // What ends the stream early is about the transport, and ends the call.
            let messages = request.into_inner().map(|message| {
                message.map_err(|status| match status.code() {
                    code @ (tonic::Code::Cancelled | tonic::Code::ResourceExhausted) => {
                        Failure::Code(code)
                    }
                    _ => Failure::Code(tonic::Code::Cancelled),
                })
            });
            let answer = service.collect(visitor, &rpc, messages).await.map_err(tell);
            answer.map(|response| tonic::Response::new(response.into()))
        })
    }
}

pub(crate) struct Native<A: Application, F> {
    pub service: Arc<Service<A, F>>,
    pub chain: Arc<Chain<F>>,
}

impl<A: Application, F> Clone for Native<A, F> {
    fn clone(&self) -> Self {
        Self {
            service: Arc::clone(&self.service),
            chain: Arc::clone(&self.chain),
        }
    }
}

/// Answers every call that is not for a service that knows no callers, such as
/// the health checks. The descriptor says whether to wait for a request. A
/// client that sends a stream may be waiting for an answer itself.
pub(crate) async fn answer<A: Application, F: Serialize + Send + Sync + 'static>(
    State(native): State<Native<A, F>>,
    request: Request,
) -> Response {
    let Native { service, chain } = native;
    let program = &service.program;
    let (api, domain) = (program.api, program.api.domain());
    let rpc = request.uri().path().strip_prefix('/').unwrap_or_default();
    let rpc = rpc.to_owned();
    let credentials =
        bearer(request.headers()).map(|token| token.map_or(Credentials::None, Credentials::Bearer));
    let visitor = match Visitor::new(chain, credentials, &program.clock).await {
        Ok(visitor) => visitor,
        Err(failure) => return tell(domain, &rpc, failure).into_http(),
    };
    let Some(method) = api.method(&rpc) else {
        return tell(domain, "", service.unknown()).into_http();
    };
    let shape = (method.is_client_streaming(), method.is_server_streaming());
    let visit = Visit {
        service,
        visitor,
        rpc,
    };
    let mut grpc = Grpc::new(Raw)
        .accept_compressed(CompressionEncoding::Gzip)
        .send_compressed(CompressionEncoding::Gzip)
        .max_decoding_message_size(MOST_BYTES);
    match shape {
        (false, false) => grpc.unary(visit, request).await,
        (false, true) => grpc.server_streaming(visit, request).await,
        (true, _) => grpc.client_streaming(visit, request).await,
    }
    .map(Body::new)
}
