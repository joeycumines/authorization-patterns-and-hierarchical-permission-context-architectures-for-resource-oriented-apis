use authz::server::{Code, Status};
use serde_json::{Value, json};
use std::collections::HashMap;
use tonic_types::{ErrorDetails, StatusExt};

/// Why something went wrong, for the operator alone.
pub type Cause = Box<dyn std::error::Error + Send + Sync>;

/// Why a call fails. What of it a caller is told is decided in one place, when
/// the answer is written (AIP-193).
///
/// In a handler, `?` makes a [`Failure::Fault`] of any error but a [`Status`],
/// so nothing about a database reaches a client by accident.
#[derive(Debug)]
pub enum Failure {
    /// The `authz` crate has decided what the caller may know.
    Refused(Status),
    /// Something that is not about permission, such as a book that is not there.
    /// The caller gets the code and a text that is the same for all.
    Code(tonic::Code),
    /// Nobody can tell who calls, or what the caller may do. Its credentials
    /// may be good, so that is a fault too, and not a denial.
    Unclear(Cause),
    /// A fault of the server. It is logged, and the caller learns only that.
    Fault(Cause),
}

impl Failure {
    pub fn fault(cause: impl Into<Cause>) -> Self {
        Self::Fault(cause.into())
    }

    pub fn unclear(cause: impl Into<Cause>) -> Self {
        Self::Unclear(cause.into())
    }

    /// What the call is about is not there, and the caller may know that.
    pub fn not_found() -> Self {
        Self::Code(tonic::Code::NotFound)
    }

    pub fn invalid_argument() -> Self {
        Self::Code(tonic::Code::InvalidArgument)
    }

    /// The credentials are missing, unknown or not valid any more. The caller is
    /// not told which, and the reason is for the log.
    pub fn unauthenticated(why: &str) -> Self {
        tracing::info!(why, "a caller was refused");
        Self::Code(tonic::Code::Unauthenticated)
    }
}

impl<E: std::error::Error + Send + Sync + 'static> From<E> for Failure {
    fn from(error: E) -> Self {
        match (Box::new(error) as Cause).downcast::<Status>() {
            Ok(status) => Self::Refused(*status),
            Err(cause) => Self::Fault(cause),
        }
    }
}

/// A refusal of the crate as gRPC sends it. Its details are a serialized
/// `google.rpc.Status`, for an operation or a batch that keeps it.
pub fn status(refusal: &Status) -> tonic::Status {
    let mut metadata = HashMap::new();
    if refusal.code() == Code::PermissionDenied {
        // Every denial has both, whether or not there is something to say.
        metadata.insert("permission".to_owned(), refusal.permission().to_owned());
        metadata.insert("resource".to_owned(), refusal.resource().to_owned());
    }
    let code = match refusal.code() {
        Code::InvalidArgument => tonic::Code::InvalidArgument,
        Code::NotFound => tonic::Code::NotFound,
        Code::AlreadyExists => tonic::Code::AlreadyExists,
        Code::PermissionDenied => tonic::Code::PermissionDenied,
        Code::FailedPrecondition => tonic::Code::FailedPrecondition,
        Code::Aborted => tonic::Code::Aborted,
        Code::Unimplemented => tonic::Code::Unimplemented,
        Code::Unavailable => tonic::Code::Unavailable,
        Code::ServerFault => tonic::Code::Internal,
    };
    let details = ErrorDetails::with_error_info(refusal.reason(), refusal.domain(), metadata);
    tonic::Status::with_error_details(code, refusal.message(), details)
}

/// What a client is told. Only here does anything become an error of a call.
pub(crate) fn tell(domain: &str, rpc: &str, failure: Failure) -> tonic::Status {
    use tonic::Code as Of;
    let (code, reason, message) = match failure {
        Failure::Refused(refusal) => {
            if refusal.code() == Code::ServerFault {
                tracing::error!(rpc, "the policy, a credential or a handler is at fault");
            }
            return status(&refusal);
        }
        // The crate has the texts of these.
        Failure::Code(Of::InvalidArgument) => return status(&Status::invalid_argument(domain)),
        Failure::Code(Of::NotFound) => return status(&Status::not_found(domain)),
        Failure::Code(Of::AlreadyExists) => return status(&Status::already_exists(domain)),
        Failure::Code(Of::FailedPrecondition) => {
            return status(&Status::failed_precondition(domain));
        }
        Failure::Code(Of::Aborted) => return status(&Status::aborted(domain)),
        Failure::Code(Of::Unimplemented) => return status(&Status::unimplemented(domain)),
        Failure::Code(Of::Unauthenticated) => {
            (Of::Unauthenticated, "UNAUTHENTICATED", "Not authenticated.")
        }
        Failure::Code(Of::Unavailable) => (Of::Unavailable, "UNAVAILABLE", "Service unavailable."),
        Failure::Code(Of::ResourceExhausted) => (
            Of::ResourceExhausted,
            "RESOURCE_EXHAUSTED",
            "Too much was sent.",
        ),
        Failure::Code(Of::Cancelled) => (Of::Cancelled, "CANCELLED", "The call was cancelled."),
        Failure::Unclear(cause) => {
            tracing::error!(rpc, ?cause, "nobody can tell who calls, or what it may do");
            (
                Of::Internal,
                "AUTHORIZATION_ERROR",
                "Authorization unavailable.",
            )
        }
        cause => {
            tracing::error!(rpc, ?cause, "a call failed");
            (Of::Internal, "INTERNAL", "Internal error.")
        }
    };
    let details = ErrorDetails::with_error_info(reason, domain, HashMap::new());
    tonic::Status::with_error_details(code, message, details)
}

/// The HTTP status and the body that AIP-193 gives a failure.
pub(crate) fn over_http(status: &tonic::Status) -> (u16, Value) {
    use tonic::Code::{
        Aborted, AlreadyExists, Cancelled, FailedPrecondition, InvalidArgument, NotFound,
        PermissionDenied, ResourceExhausted, Unauthenticated, Unavailable, Unimplemented,
    };
    let (http, name) = match status.code() {
        InvalidArgument => (400, "INVALID_ARGUMENT"),
        FailedPrecondition => (400, "FAILED_PRECONDITION"),
        Unauthenticated => (401, "UNAUTHENTICATED"),
        PermissionDenied => (403, "PERMISSION_DENIED"),
        NotFound => (404, "NOT_FOUND"),
        AlreadyExists => (409, "ALREADY_EXISTS"),
        Aborted => (409, "ABORTED"),
        ResourceExhausted => (429, "RESOURCE_EXHAUSTED"),
        Cancelled => (499, "CANCELLED"),
        Unimplemented => (501, "UNIMPLEMENTED"),
        Unavailable => (503, "UNAVAILABLE"),
        _ => (500, "INTERNAL"),
    };
    (
        http,
        json!({ "error": { "code": http, "status": name, "message": status.message(), "details": details(status) } }),
    )
}

/// The `google.rpc.Status` in JSON, which ends a stream. Its HTTP status was sent
/// long before.
pub(crate) fn in_stream(status: &tonic::Status) -> Value {
    json!({ "error": { "code": i32::from(status.code()), "message": status.message(), "details": details(status) } })
}

fn details(status: &tonic::Status) -> Vec<Value> {
    let info = status.get_details_error_info().map(|info| {
        json!({
            "@type": "type.googleapis.com/google.rpc.ErrorInfo",
            "reason": info.reason, "domain": info.domain, "metadata": info.metadata,
        })
    });
    info.into_iter().collect()
}
