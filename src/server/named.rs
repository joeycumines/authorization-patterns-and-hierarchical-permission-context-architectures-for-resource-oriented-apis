//! What a policy in the service's own code may read of a request, and what
//! its refusal may say (§4.2, §4.3). The interceptor binds no names for such
//! an RPC, so the policy takes them from the request as the caller wrote them.

use super::{Call, Code, Pin, Server, Status};
use crate::descriptor::{Catalog, Disposition, Method};
use crate::policy::Alert;
use crate::request::{self, Message};
use alloc::{string::String, vec::Vec};

/// The text of a request field, exactly as the caller supplied it. A refusal
/// can name only this, so it cannot show what an alias led to or which row a
/// policy looked at. [`NamedCall::texts`] alone makes one:
/// ```compile_fail,E0451
/// let resolved = String::from("companies/A");
/// let named = authz::server::ReportSpelling { text: resolved };
/// ```
#[derive(Clone, PartialEq, Eq)]
pub struct ReportSpelling {
    text: String,
}

impl ReportSpelling {
    pub fn as_str(&self) -> &str {
        &self.text
    }
}

/// The request of an RPC that a named or deployment policy decides, checked
/// against its descriptors. Nothing here is authorized yet.
pub struct NamedCall<'a> {
    catalog: &'a Catalog,
    method: &'a Method,
    domain: &'a str,
    alerts: Vec<Alert>,
    message: Message,
}

impl NamedCall<'_> {
    /// Every value of the string field at `path`, in request order. A path
    /// has a dot between its fields, and `[]` after a repeated one, as in
    /// `requests[].name`. That gives one text for every request in the list:
    /// a plain proto3 field that is left out is an empty text, as it is when
    /// decoded. An `optional` field and one in a oneof have no value then. The
    /// text need not be a valid resource name. A path that is not to a string
    /// field of this request is a server fault.
    pub fn texts(&self, path: &str) -> Result<Vec<ReportSpelling>, Status> {
        let path = String::from(path);
        let Some(always_set) = self.catalog.text_always_set(self.method, &path) else {
            return Err(self.report(Status::fault(self.domain)));
        };
        let Some(found) = request::texts(&self.message, &path, always_set) else {
            return Err(self.report(Status::denied(self.domain, "", "")));
        };
        Ok(spellings(&found))
    }

    fn report(&self, mut status: Status) -> Status {
        status.alerts = self.alerts.clone();
        status
    }
}

fn spellings(texts: &[String]) -> Vec<ReportSpelling> {
    let mut spellings = Vec::new();
    for text in texts {
        spellings.push(ReportSpelling { text: text.clone() });
    }
    spellings
}

impl<'a> Pin<'a> {
    /// Read the request of a call that waits for a named or deployment policy.
    /// A request that does not decode gets that policy's own refusal, since
    /// the caller may not have been allowed to send any (§4.3). An RPC that
    /// the interceptor decides is a server fault.
    pub fn named_call(&self, call: Call<'_>) -> Result<NamedCall<'a>, Status> {
        let server: &'a Server = self.server;
        let catalog = server.store.catalog();
        let Some(method) = catalog.method(call.rpc) else {
            return Err(self.refusal("", ""));
        };
        if !matches!(
            method.disposition,
            Disposition::HandlerPolicy(_) | Disposition::Undeclared
        ) {
            let mut status = Status::fault(self.server.domain());
            status.alerts = self.authority.alerts.clone();
            return Err(status);
        }
        let Ok(message) = request::decode(catalog, method, call) else {
            return Err(self.refusal("", ""));
        };
        Ok(NamedCall {
            catalog,
            method,
            domain: server.domain(),
            alerts: self.authority.alerts.clone(),
            message,
        })
    }
}

/// What a named or deployment policy decided about a call.
pub enum PolicyOutcome {
    Allowed,
    /// The refusal says only what is given here.
    Denied {
        /// The status of a [`Point::Denied`](super::Point::Denied) that the
        /// decision rests on. The refusal carries its permission, but not its
        /// resource. Any other status is a server fault.
        permission: Option<Status>,
        /// The field of this same request that the refusal is about.
        resource: Option<ReportSpelling>,
    },
}

/// The refusal of a named policy (§4.3), or a server fault if `permission` is
/// not a denial of one key by this API.
pub(super) fn denial(
    domain: &str,
    permission: &Option<Status>,
    resource: &Option<ReportSpelling>,
) -> Status {
    let supplied = match resource {
        Some(spelling) => spelling.as_str(),
        None => "",
    };
    let Some(point) = permission else {
        return Status::denied(domain, "", supplied);
    };
    if point.code() != Code::PermissionDenied
        || point.domain() != domain
        || point.permission().is_empty()
    {
        return Status::fault(domain);
    }
    Status::denied(domain, point.permission(), supplied)
}
