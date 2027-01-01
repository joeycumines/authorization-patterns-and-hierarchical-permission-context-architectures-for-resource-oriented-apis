//! The HTTP port, which has to be behind TLS unless it is for its own computer.
//! The routes are those that the API declares (AIP-127). The crate turns a
//! request into the same call that a gRPC client would make, so nothing is
//! allowed here that is not allowed there.

use crate::api::{CONTEXTS, to_json};
use crate::authn::{Chain, Credentials, Visitor, bearer};
use crate::failure::{in_stream, over_http, tell};
use crate::grpc::MOST_BYTES;
use crate::{Api, Application, Failure, Service};
use authz::request::{EncodedCall, Encoding, GatewayError, HttpMethod};
use axum::body::{Body, to_bytes};
use axum::extract::{Request, State};
use axum::response::Response;
use http::{HeaderMap, HeaderValue, Method, StatusCode, header};
use serde::Serialize;
use serde_json::json;
use std::sync::Arc;
use tokio_stream::StreamExt;

/// Has the descriptors of the API. A client needs them before it has anything to
/// do with a caller.
pub const DESCRIPTORS_PATH: &str = "/v1/descriptors.pb";
/// Has the same for browsers, already interpreted.
pub const MANIFEST_PATH: &str = "/v1/manifest.json";
/// The route of [`CONTEXTS`], which is not in the API's own descriptors.
const CONTEXTS_PATH: &str = "/v1:queryPermissionContexts";
/// Has the token of a signed-in browser.
pub const SESSION_COOKIE: &str = "__Host-session";

const JSON: (header::HeaderName, &str) = (header::CONTENT_TYPE, "application/json");

pub(crate) struct Web<A: Application, F> {
    pub service: Arc<Service<A, F>>,
    pub chain: Arc<Chain<F>>,
    pub is_local: bool,
}

impl<A: Application, F> Clone for Web<A, F> {
    fn clone(&self) -> Self {
        Self {
            service: Arc::clone(&self.service),
            chain: Arc::clone(&self.chain),
            is_local: self.is_local,
        }
    }
}

/// Answers every request. Nothing cleans or redirects a path before it.
pub(crate) async fn answer<A: Application, F: Serialize + Send + Sync + 'static>(
    State(web): State<Web<A, F>>,
    request: Request,
) -> Response {
    let target = request.uri().path_and_query();
    let target = target
        .map_or("", http::uri::PathAndQuery::as_str)
        .to_owned();
    let path = target.split('?').next().unwrap_or_default();
    let api = web.service.program.api;
    let mut response = if !has_one_reading(path) {
        refusal(&tell(api.domain(), "", Failure::invalid_argument()))
    } else if let Some(document) = document(api, path, &request) {
        return document;
    } else {
        let answer = web.call(&target, request).await;
        answer.unwrap_or_else(|status| refusal(&status))
    };
    let headers = response.headers_mut();
    headers.insert(header::CACHE_CONTROL, HeaderValue::from_static("no-store"));
    let nosniff = HeaderValue::from_static("nosniff");
    headers.insert(header::X_CONTENT_TYPE_OPTIONS, nosniff);
    response
}

/// Refuses a path that two readers could split or resolve differently (§3.4).
fn has_one_reading(path: &str) -> bool {
    path.strip_prefix('/').is_some_and(|path| {
        path.split('/').all(|segment| {
            let Some(text) = unescape(segment) else {
                return false;
            };
            !["", ".", ".."].contains(&&*text) && !text.contains(['/', '\\'])
        })
    })
}

fn unescape(segment: &str) -> Option<String> {
    let mut bytes = segment.bytes();
    let mut text = Vec::new();
    while let Some(byte) = bytes.next() {
        let mut digit = || char::from(bytes.next()?).to_digit(16);
        text.push(if byte == b'%' {
            u8::try_from(digit()? * 16 + digit()?).ok()?
        } else {
            byte
        });
    }
    String::from_utf8(text).ok()
}

/// Serves what only changes with a new release, to everybody.
fn document(api: &Api, path: &str, request: &Request) -> Option<Response> {
    let (kind, body) = match path {
        DESCRIPTORS_PATH => ("application/x-protobuf", api.descriptors()),
        MANIFEST_PATH => ("application/json", api.manifest()),
        _ => return None,
    };
    if ![Method::GET, Method::HEAD].contains(request.method()) {
        let allow = [(header::ALLOW, "GET, HEAD")];
        return Some(with(StatusCode::METHOD_NOT_ALLOWED, &allow, Vec::new()));
    }
    let known = request.headers().get_all(header::IF_NONE_MATCH).iter();
    let mut known = known
        .filter_map(|tags| tags.to_str().ok())
        .flat_map(|tags| tags.split(','))
        .map(|tag| tag.trim().trim_start_matches("W/"));
    let headers = [
        (header::CACHE_CONTROL, "public, no-cache"),
        (header::CONTENT_TYPE, kind),
        (header::ETAG, api.etag()),
    ];
    Some(if known.any(|tag| tag == "*" || tag == api.etag()) {
        with(StatusCode::NOT_MODIFIED, &headers, Vec::new())
    } else {
        with(StatusCode::OK, &headers, body.to_vec())
    })
}

impl<A: Application, F: Serialize + Send + Sync + 'static> Web<A, F> {
    async fn call(&self, target: &str, request: Request) -> Result<Response, tonic::Status> {
        let program = &self.service.program;
        let domain = program.api.domain();
        let refuse = |failure| tell(domain, "", failure);
        let (parts, body) = request.into_parts();
        if is_cross_origin(&parts.method, &parts.headers)
            || self.is_local && !is_from_here(&parts.headers)
        {
            return Err(refuse(self.service.unknown()));
        }
        let credentials = credentials(&parts.headers);
        let chain = Arc::clone(&self.chain);
        let visitor = Visitor::new(chain, credentials, &program.clock).await;
        let visitor = visitor.map_err(refuse)?;
        let body = to_bytes(body, MOST_BYTES).await;
        let body = body.map_err(|_| refuse(Failure::invalid_argument()))?;
        let call = self.route(&parts.method, target, &body).map_err(refuse)?;
        let Some(call) = call else {
            return Err(refuse(self.service.unknown()));
        };
        let rpc = call.rpc.clone();
        let answer = self.perform(visitor, call).await;
        answer.map_err(|failure| tell(domain, &rpc, failure))
    }

    async fn perform(
        &self,
        visitor: Arc<Visitor<F>>,
        call: EncodedCall,
    ) -> Result<Response, Failure> {
        let api = self.service.program.api;
        let method = api
            .method(&call.rpc)
            .ok_or_else(|| Failure::fault("a route without a method"))?;
        if !method.is_server_streaming() {
            let encoded = self.service.unary(visitor, call).await?;
            let body = to_json(method.output(), &encoded).map_err(Failure::Fault)?;
            return Ok(with(StatusCode::OK, &[JSON], body.to_string().into()));
        }
        // One line for each message, and a last one with the `google.rpc.Status`
        // that ended the stream.
        let rpc = call.rpc.clone();
        let messages = self.service.follow(visitor, call).await?;
        let lines = messages.map(move |message| {
            let line = message
                .and_then(|message| to_json(method.output(), &message).map_err(Failure::Fault));
            let line = line.map_or_else(
                |failure| in_stream(&tell(api.domain(), &rpc, failure)),
                |message| json!({ "result": message }),
            );
            Ok::<_, std::convert::Infallible>(format!("{line}\n"))
        });
        let mut response = Response::new(Body::from_stream(lines));
        let headers = response.headers_mut();
        headers.insert(JSON.0, HeaderValue::from_static(JSON.1));
        Ok(response)
    }

    /// The call that a request makes. There can be nothing in it that has no
    /// effect: who misspells `validate_only` has to learn of it. The error for that
    /// comes before the call is decided, because it tells nothing but what the
    /// published descriptors do.
    fn route(
        &self,
        method: &Method,
        target: &str,
        body: &[u8],
    ) -> Result<Option<EncodedCall>, Failure> {
        if target == CONTEXTS_PATH && method == Method::POST {
            return Ok(Some(EncodedCall {
                rpc: CONTEXTS.to_owned(),
                encoding: Encoding::ProtoJson,
                body: body.to_vec(),
            }));
        }
        let verb = match *method {
            Method::GET => HttpMethod::Get,
            Method::POST => HttpMethod::Post,
            Method::PUT => HttpMethod::Put,
            Method::PATCH => HttpMethod::Patch,
            Method::DELETE => HttpMethod::Delete,
            _ => return Ok(None),
        };
        for route in &self.service.routes {
            match route.normalize(verb, target, body, &[]) {
                Ok(request) => return Ok(Some(request.call)),
                Err(GatewayError::NoRoute) => {}
                Err(_) => return Err(Failure::invalid_argument()),
            }
        }
        Ok(None)
    }
}

fn with(status: StatusCode, headers: &[(header::HeaderName, &str)], body: Vec<u8>) -> Response {
    let mut response = Response::new(Body::from(body));
    *response.status_mut() = status;
    for (name, value) in headers {
        let value = HeaderValue::from_str(value).expect("printable");
        response.headers_mut().insert(name, value);
    }
    response
}

fn refusal(status: &tonic::Status) -> Response {
    let (code, body) = over_http(status);
    let code = StatusCode::from_u16(code).expect("a status");
    let mut response = with(code, &[JSON], body.to_string().into());
    if code == StatusCode::UNAUTHORIZED {
        let scheme = HeaderValue::from_static("Bearer");
        response
            .headers_mut()
            .insert(header::WWW_AUTHENTICATE, scheme);
    }
    response
}

/// Reads the header, and the cookie only if there is none. A browser adds the
/// cookie by itself to whatever a page asks for.
fn credentials(headers: &HeaderMap) -> Result<Credentials, Failure> {
    if let Some(token) = bearer(headers)? {
        return Ok(Credentials::Bearer(token));
    }
    // Other cookies can have any bytes in them, and say nothing about this one.
    let cookies = headers.get_all(header::COOKIE).iter();
    let cookies = cookies.flat_map(|cookies| cookies.as_bytes().split(|byte| *byte == b';'));
    let mut sessions = cookies.filter_map(|cookie| {
        let name_end = cookie.iter().position(|byte| *byte == b'=');
        let (name, value) = cookie.split_at(name_end.unwrap_or(cookie.len()));
        (name.trim_ascii() == SESSION_COOKIE.as_bytes()).then_some(value)
    });
    let Some(session) = sessions.next() else {
        return Ok(Credentials::None);
    };
    if sessions.next().is_some() {
        return Err(Failure::unauthenticated("there are two session cookies"));
    }
    // One without a token that can be read is wrong, and not as if it were missing.
    let token = std::str::from_utf8(session.trim_ascii()).ok();
    match token.and_then(|token| token.strip_prefix('=')) {
        Some(token) if !token.is_empty() => Ok(Credentials::Cookie(token.to_owned())),
        _ => Err(Failure::unauthenticated("the session cookie has no token")),
    }
}

fn text(headers: &HeaderMap, name: impl header::AsHeaderName) -> Option<&str> {
    headers.get(name).map(|value| value.to_str().unwrap_or("?"))
}

/// Whether a page of another site has its browser send this. A browser would add
/// the cookie to that (OWASP, "Cross-Site Request Forgery Prevention").
fn is_cross_origin(method: &Method, headers: &HeaderMap) -> bool {
    ![Method::GET, Method::HEAD, Method::OPTIONS].contains(method) && is_foreign(headers)
}

fn is_foreign(headers: &HeaderMap) -> bool {
    match (
        text(headers, "sec-fetch-site"),
        text(headers, header::ORIGIN),
    ) {
        (Some(site), _) => !["same-origin", "none"].contains(&site),
        // An older browser, or no browser at all.
        (None, Some(origin)) => {
            origin.split_once("://").map(|(_, host)| host) != text(headers, header::HOST)
        }
        (None, None) => false,
    }
}

/// Whether a request to a local server comes from a program of its computer, or
/// from a page that the server itself has sent. A local server has no credentials
/// that another page would lack, so it takes nothing from one, not even what only
/// reads, and not under a name that somebody else has lead here (DNS rebinding).
fn is_from_here(headers: &HeaderMap) -> bool {
    let host = text(headers, header::HOST).unwrap_or_default();
    let host = match host.strip_prefix('[') {
        Some(address) => address.split(']').next().unwrap_or_default(),
        None => host.split(':').next().unwrap_or_default(),
    };
    let address = host.parse::<std::net::IpAddr>();
    !is_foreign(headers)
        && (host.eq_ignore_ascii_case("localhost") || address.is_ok_and(|ip| ip.is_loopback()))
}
