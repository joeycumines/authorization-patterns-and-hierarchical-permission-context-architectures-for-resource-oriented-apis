//! Two callers with the same facts cannot hold different things, or a client
//! would take what one was told for the other (§3.8).

use crate::library::{read, send, serve, service};
use authz::freshness::Revision;
use authz::policy::{Ceiling, Policy};
use authz_tonic::{Authenticator, Caller, Credentials, Deployment, Failure, SESSION_COOKIE};
use std::sync::Arc;
use std::time::{Duration, SystemTime};

#[derive(Clone, serde::Serialize)]
struct Facts {
    subject: String,
    /// What the mapping looks at, and the context leaves out by mistake.
    #[serde(skip)]
    is_limited: bool,
    /// The end of a session changes nothing of what somebody may do.
    #[serde(skip)]
    expiry: SystemTime,
}

/// Takes the cookie for the facts.
struct Session;

impl Authenticator<Facts> for Session {
    fn authenticate(&self, credentials: &Credentials) -> Result<Option<Facts>, Failure> {
        let Credentials::Cookie(session) = credentials else {
            return Ok(None);
        };
        let minutes = if session == "long" { 20 } else { 10 };
        Ok(Some(Facts {
            subject: "ada".to_owned(),
            is_limited: session == "limited",
            expiry: SystemTime::now() + Duration::from_secs(60 * minutes),
        }))
    }
}

#[tokio::test]
async fn facts_that_the_context_leaves_out() {
    let service = Arc::new(service::<Facts>(|_| {}).unwrap());
    let deployment = Deployment {
        policy: Policy::new(),
        caller: Box::new(|facts: &Facts| {
            let mut caller = Caller::new(&facts.subject, facts.expiry);
            if facts.is_limited {
                caller.ceiling = Ceiling::Restricted(Vec::new());
            }
            Ok(caller)
        }),
        revision: Revision::new("test", 1, 1).unwrap(),
    };
    service.deploy(deployment).unwrap();
    let address = serve(service, Arc::new(Session)).await;
    let body = r#"{"service":"library.example","anchors":[{"serviceRoot":{}}]}"#;
    for (session, status) in [("short", "200"), ("long", "200"), ("limited", "500")] {
        let headers =
            format!("Cookie: {SESSION_COOKIE}={session}\r\nContent-Type: application/json\r\n");
        let line = "POST /v1:queryPermissionContexts";
        let response = read(send(address, line, &headers, body).await).await;
        let found = response.split(' ').nth(1);
        assert_eq!(found, Some(status), "{session}: {response}");
    }
}
