use crate::authn::Chain;
use crate::grpc::{self, Native};
use crate::http::{self, Web};
use crate::{Application, Cause, Service};
use axum::Router;
use axum::body::Body;
use axum::extract::Request;
use axum::middleware::{Next, from_fn_with_state};
use axum::response::Response;
use bytes::Bytes;
use http_body::Frame;
use serde::Serialize;
use std::io;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use std::time::Duration;
use tokio::net::TcpListener;
use tokio::sync::watch;
use tokio_stream::wrappers::TcpListenerStream;
use tonic::service::Routes;
use tonic_health::ServingStatus;

/// An API on two ports: gRPC for programs, and JSON over HTTP for browsers and
/// everybody else. Both lead to the same handlers, and a caller gets the same
/// answer on either.
///
/// The gRPC port also answers health checks and reflection, to anybody.
pub struct Server<A: Application, F> {
    pub service: Arc<Service<A, F>>,
    /// Knows the callers of the gRPC port.
    pub native: Chain<F>,
    /// Knows the callers of the HTTP port.
    pub web: Chain<F>,
    /// How long calls may take to end once the server has to stop. What has not
    /// ended then has no effect any more, unless its commit has begun. Streams end
    /// at once, and a client that never ends its request can use up all of this.
    pub grace: Duration,
    /// For a server that lets whoever brings no credentials do something. It takes
    /// calls from its own computer only, and none that a browser sends for the page
    /// of another site.
    pub is_local: bool,
}

impl<A: Application, F: Serialize + Send + Sync + 'static> Server<A, F> {
    /// Takes calls on both ports until `stop` is done or a port fails. Calls that
    /// have begun may end within the time of grace. The service then takes no more,
    /// from another server either.
    pub async fn serve(
        self,
        native: TcpListener,
        web: TcpListener,
        stop: impl Future<Output = ()>,
    ) -> Result<(), Cause> {
        let service = self.service;
        for port in [&native, &web] {
            let address = port.local_addr()?;
            if self.is_local && !address.ip().is_loopback() {
                return Err(format!("{address} can be reached from other computers").into());
            }
        }
        let (ending, ended) = watch::channel(false);
        let wait = |mut ended: watch::Receiver<bool>| async move {
            let _ = ended.wait_for(|ended| *ended).await;
        };

        let (health, health_service) = tonic_health::server::health_reporter();
        health
            .set_service_status("", ServingStatus::NotServing)
            .await;
        let mut deployed = service.deployed.subscribe();
        let healthy = tokio::spawn(async move {
            if deployed.wait_for(|deployed| *deployed).await.is_ok() {
                health.set_service_status("", ServingStatus::Serving).await;
            }
        });
        let reflection = || {
            tonic_reflection::server::Builder::configure()
                .register_encoded_file_descriptor_set(service.program.api.all_descriptors())
        };
        let public = Routes::new(health_service)
            .add_service(reflection().build_v1()?)
            .add_service(reflection().build_v1alpha()?);
        let state = Native {
            service: Arc::clone(&service),
            chain: Arc::new(self.native),
        };
        // What the services above do not serve is for the API.
        let api = Router::new()
            .fallback(grpc::answer::<A, F>)
            .with_state(state);
        let router = public
            .into_axum_router()
            .reset_fallback()
            .route_layer(from_fn_with_state(ended.clone(), cut_off))
            .fallback_service(api);
        let grpc_port = tonic::transport::Server::builder()
            .add_routes(Routes::from(router))
            .serve_with_incoming_shutdown(TcpListenerStream::new(native), wait(ended.clone()));

        let state = Web {
            service: Arc::clone(&service),
            chain: Arc::new(self.web),
            is_local: self.is_local,
        };
        let router = Router::new()
            .fallback(http::answer::<A, F>)
            .with_state(state);
        let http_port = axum::serve(web, router).with_graceful_shutdown(wait(ended));

        let ports = async {
            let grpc_port = async { grpc_port.await.map_err(io::Error::other) };
            tokio::try_join!(grpc_port, async { http_port.await }).map(drop)
        };
        tokio::pin!(ports);
        let failed = tokio::select! {
            result = &mut ports => Some(result),
            () = stop => None,
        };
        healthy.abort();
        service.stop();
        ending.send_replace(true);
        let ended = match failed {
            Some(result) => Ok(result),
            None => tokio::time::timeout(self.grace, ports).await,
        };
        service.cut_off();
        if let Ok(result) = ended {
            return Ok(result?);
        }
        tracing::warn!("calls that took too long were cut off");
        Ok(())
    }
}

/// Ends the streams of the public services when the server has to stop. Anybody
/// can open one of these and never end it.
async fn cut_off(
    axum::extract::State(mut ended): axum::extract::State<watch::Receiver<bool>>,
    request: Request,
    next: Next,
) -> Response {
    let response = next.run(request).await;
    let end = Box::pin(async move {
        let _ = ended.wait_for(|ended| *ended).await;
    });
    response.map(|inner| {
        Body::new(Until {
            inner,
            end,
            over: false,
        })
    })
}

struct Until {
    inner: Body,
    end: Pin<Box<dyn Future<Output = ()> + Send>>,
    over: bool,
}

impl http_body::Body for Until {
    type Data = Bytes;
    type Error = axum::Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, axum::Error>>> {
        if self.over {
            return Poll::Ready(None);
        }
        if self.end.as_mut().poll(cx).is_ready() {
            self.over = true;
            let status = ::http::HeaderValue::from(tonic::Code::Unavailable as i32);
            let trailers = [(::http::HeaderName::from_static("grpc-status"), status)];
            return Poll::Ready(Some(Ok(Frame::trailers(trailers.into_iter().collect()))));
        }
        Pin::new(&mut self.inner).poll_frame(cx)
    }

    fn is_end_stream(&self) -> bool {
        self.over || self.inner.is_end_stream()
    }
}
