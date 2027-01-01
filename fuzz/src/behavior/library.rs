//! The example library with the crate in front of it: what a service has to
//! do that keeps to the specification.
//!
//! The crate says what a call may do and what the host has to look up for it.
//! This host looks it up in its own copy of the contents, and its handlers do
//! no more than the crate has released.

use super::schema::Schema;
use authz::policy::Facts;
use authz::request::Call;
use authz::server::{
    Caller, Code, Effect, Evidence, Obligation, Observation, Pending, Presence, Ready, Server,
    Status, Step,
};
use authz::{Name, Pattern};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub const SERVICE: &str = "library.v1.LibraryService/";
const REVISION: &str = "r1";
/// The most books on one page.
const MOST: i64 = 1000;

/// What a client gets.
#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    /// The failure in the form of [`refusal`].
    Refused(Value),
    /// The response in ProtoJSON, apart from what every server makes up.
    Done(Value),
}

/// A failure as `code`, `message`, `reason`, `domain` and `metadata`.
pub fn refusal(status: &Status) -> Value {
    let code = match status.code() {
        Code::InvalidArgument => 3,
        Code::NotFound => 5,
        Code::AlreadyExists => 6,
        Code::PermissionDenied => 7,
        Code::FailedPrecondition => 9,
        Code::Aborted => 10,
        Code::Unimplemented => 12,
        Code::ServerFault => 13,
        Code::Unavailable => 14,
    };
    // The keys stay even if there is nothing to say (AIP-193).
    let metadata = match status.code() {
        Code::PermissionDenied => {
            json!({ "permission": status.permission(), "resource": status.resource() })
        }
        _ => json!({}),
    };
    failure(
        code,
        status.message(),
        status.reason(),
        status.domain(),
        metadata,
    )
}

/// The refusal of a permission on a name that a client can read (AIP-193).
pub fn denial(domain: &str, permission: &str, resource: &str) -> Value {
    let message = format!(
        "Permission '{permission}' denied on resource '{resource}' (or it might not exist)."
    );
    let metadata = json!({ "permission": permission, "resource": resource });
    failure(7, &message, "PERMISSION_DENIED", domain, metadata)
}

/// A failure as the ProtoJSON of a `google.rpc.Status`.
pub fn status(failure: &Value) -> Value {
    json!({ "code": failure["code"], "message": failure["message"], "details": [{
        "@type": "type.googleapis.com/google.rpc.ErrorInfo",
        "reason": failure["reason"], "domain": failure["domain"], "metadata": failure["metadata"],
    }] })
}

/// The same form for a failure that arrived in ProtoJSON.
pub fn received(status: &Value) -> Value {
    let info = &status["details"][0];
    let field = |name: &str| info[name].as_str().unwrap_or_default();
    let metadata = info["metadata"].as_object().cloned().unwrap_or_default();
    let message = status["message"].as_str().unwrap_or_default();
    let code = status["code"].as_i64().unwrap_or_default();
    failure(
        code,
        message,
        field("reason"),
        field("domain"),
        metadata.into(),
    )
}

fn failure(code: i64, message: &str, reason: &str, domain: &str, metadata: Value) -> Value {
    json!({ "code": code, "message": message, "reason": reason, "domain": domain, "metadata": metadata })
}

/// Books by their names, each without its name, and what is lent.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Library {
    pub shelves: BTreeSet<String>,
    pub books: BTreeMap<String, Map<String, Value>>,
    pub lent: BTreeSet<String>,
}

fn text<'a>(value: &'a Value, field: &str) -> &'a str {
    value[field].as_str().unwrap_or_default()
}

fn texts(value: &Value, field: &str) -> Vec<String> {
    let values = value[field].as_array().into_iter().flatten();
    values
        .map(|value| value.as_str().unwrap_or_default().into())
        .collect()
}

fn holds(value: &Value, field: &str) -> bool {
    value[field] == true
}

fn shelf_of(book: &str) -> &str {
    book.rsplitn(3, '/').nth(2).unwrap_or_default()
}

/// Whether a book is under this shelf, or under any of the branch for "-".
fn is_in(parent: &str, book: &str) -> bool {
    match parent.strip_suffix("/-") {
        Some(shelves) => shelf_of(book)
            .rsplit_once('/')
            .is_some_and(|(all, _)| all == shelves),
        None => shelf_of(book) == parent,
    }
}

/// How a server without a request from outside answers a call.
pub struct Host<'a> {
    pub server: &'a Server,
    pub schema: &'a Schema,
    pub library: &'a mut Library,
}

impl Host<'_> {
    fn fail(&self, make: fn(&str) -> Status) -> Answer {
        Answer::Refused(refusal(&make(self.server.domain())))
    }

    fn missing(&self) -> Answer {
        self.fail(Status::not_found)
    }

    fn invalid(&self) -> Answer {
        self.fail(Status::invalid_argument)
    }

    /// Answers a call in one encoding. The request is what it says.
    pub fn call(
        &mut self,
        subject: &str,
        caller: &Caller,
        call: Call<'_>,
        request: &Value,
    ) -> Answer {
        let rpc = call.rpc;
        let mut step = self
            .server
            .pin(caller, REVISION)
            .and_then(|pin| pin.authorize(call));
        loop {
            match step {
                Err(status)
                    if rpc.ends_with("/LendBooks") && !status.failed_requests().is_empty() =>
                {
                    // The operation has failed, and the call has not (AIP-233).
                    let failed = status.failed_requests();
                    let failed = failed
                        .iter()
                        .map(|(index, status)| (*index, refusal(status)));
                    return Answer::Done(operation(
                        json!({ "error": refusal(&status) }),
                        failed.collect(),
                    ));
                }
                Err(status) => return Answer::Refused(refusal(&status)),
                Ok(Step::Ready(ready)) => return self.perform(rpc, request, &ready),
                Ok(Step::Pending(pending)) => {
                    if matches!(pending.obligation(), Obligation::Destination { .. })
                        && let Some(answer) = self.before_destination(rpc, request)
                    {
                        return answer;
                    }
                    let evidence = self.evidence(&pending, subject, request);
                    step = pending.resume(evidence);
                }
            }
        }
    }

    /// What a handler finds wrong before it looks for a name to use.
    fn before_destination(&self, rpc: &str, request: &Value) -> Option<Answer> {
        match rpc.strip_prefix(SERVICE)? {
            "CreateBook" if request.get("book").is_none() => Some(self.invalid()),
            "CreateBook" if !self.library.shelves.contains(text(request, "parent")) => {
                Some(self.missing())
            }
            "MoveBook" if !self.library.books.contains_key(text(request, "name")) => {
                Some(self.missing())
            }
            "MoveBook"
                if !self
                    .library
                    .shelves
                    .contains(text(request, "destinationParent")) =>
            {
                Some(self.missing())
            }
            _ => None,
        }
    }

    fn exists(&self, name: &str) -> bool {
        self.library.shelves.contains(name) || self.library.books.contains_key(name)
    }

    fn observe(&self, pending: &Pending, subject: &str, name: &Name) -> Observation {
        let row = if self.exists(name.as_str()) {
            let mut facts = Facts::unknown();
            let demand = pending.demand_for(name);
            for predicate in demand.iter().flat_map(|demand| demand.predicates()) {
                if let Some(value) = self.says(predicate, subject, name.as_str()) {
                    facts.predicate_result(predicate, value);
                }
            }
            Presence::Member(facts)
        } else {
            Presence::Absent
        };
        Observation {
            name: name.clone(),
            revision: REVISION.into(),
            row,
        }
    }

    /// What a predicate of the library says of a book. Of a shelf they are all
    /// false. A caller can bring a grant with a predicate that the library does
    /// not know, and then nobody can tell.
    fn says(&self, predicate: &str, subject: &str, name: &str) -> Option<bool> {
        let (field, wanted) = match predicate {
            "book_owner" => ("owner", format!("users/{subject}")),
            "reference_only" => ("lending", "REFERENCE_ONLY".into()),
            _ => return None,
        };
        let book = self.library.books.get(name);
        Some(book.is_some_and(|book| book.get(field) == Some(&json!(wanted))))
    }

    fn matching(&self, patterns: &[Pattern]) -> Vec<Name> {
        let all = self.library.shelves.iter().chain(self.library.books.keys());
        let names = all.map(|name| name.parse::<Name>().expect("a stored name is valid"));
        names
            .filter(|name| patterns.iter().any(|pattern| pattern.matches(name)))
            .collect()
    }

    fn evidence(&self, pending: &Pending, subject: &str, request: &Value) -> Evidence {
        let revision = REVISION.to_string();
        let rows = |patterns: &[Pattern]| {
            let names = self.matching(patterns);
            names
                .iter()
                .map(|name| self.observe(pending, subject, name))
                .collect::<Vec<_>>()
        };
        match pending.obligation() {
            Obligation::Read(demand) => {
                Evidence::Row(self.observe(pending, subject, demand.target()))
            }
            Obligation::Resolve { candidates, .. } => Evidence::Matches {
                revision,
                rows: rows(std::slice::from_ref(candidates)),
            },
            Obligation::FilterParents { candidates, .. } => Evidence::Parents {
                revision,
                rows: rows(std::slice::from_ref(candidates)),
            },
            Obligation::FilterItems { patterns, .. } => Evidence::Items {
                revision,
                rows: rows(patterns),
            },
            Obligation::Destination { parent, id, .. } => {
                // A book keeps its ID when it moves. For a new one without an
                // ID the service makes up one that nothing has yet.
                let id = match text(request, "name").rsplit('/').next() {
                    _ if !id.is_empty() => id,
                    Some(id) if !id.is_empty() => id,
                    _ => "new",
                };
                let name = format!("{parent}/books/{id}")
                    .parse()
                    .expect("the crate has read the ID");
                Evidence::Destination(self.observe(pending, subject, &name))
            }
            Obligation::PartialBatch => {
                let before = pending.batch_failures().expect("a partial batch");
                let mut failures = Vec::new();
                let mut lent = self.library.lent.clone();
                for (index, name) in texts(request, "names").into_iter().enumerate() {
                    if before.get(index).is_none_or(Option::is_some) {
                        continue;
                    }
                    match self.lendable(&name, &lent) {
                        Err(status) => failures.push((index, status)),
                        Ok(()) => drop(lent.insert(name)),
                    }
                }
                Evidence::Batch { revision, failures }
            }
            _ => panic!("the library has no such obligation"),
        }
    }

    fn lendable(&self, name: &str, lent: &BTreeSet<String>) -> Result<(), Status> {
        let domain = self.server.domain();
        match self.library.books.get(name) {
            None => Err(Status::not_found(domain)),
            Some(book)
                if lent.contains(name) || book.get("lending") == Some(&json!("REFERENCE_ONLY")) =>
            {
                Err(Status::failed_precondition(domain))
            }
            Some(_) => Ok(()),
        }
    }

    fn shown(&self, name: &str) -> Value {
        let mut book = self.library.books[name].clone();
        book.insert("name".into(), json!(name));
        book.into()
    }

    fn shelf_exists(&self, parent: &str) -> bool {
        parent.ends_with("/-") || self.library.shelves.contains(parent)
    }

    /// The effect of a call. What the crate released has to be what the
    /// request asks for.
    fn perform(&mut self, rpc: &str, request: &Value, ready: &Ready) -> Answer {
        match rpc.strip_prefix(SERVICE).unwrap_or(rpc) {
            "GetBook" | "WatchBook" => {
                let name = text(request, "name");
                assert!(ready.effects().iter().any(|effect| {
                    matches!(effect, Effect::Read(target) if target.as_str() == name)
                        || matches!(effect, Effect::OpenStream)
                }));
                if self.library.books.contains_key(name) {
                    Answer::Done(self.shown(name))
                } else {
                    self.missing()
                }
            }
            "BatchGetBooks" => {
                let names = texts(request, "names");
                if names
                    .iter()
                    .any(|name| !self.library.books.contains_key(name))
                {
                    return self.missing();
                }
                Answer::Done(books(names.iter().map(|name| self.shown(name)).collect()))
            }
            "ListBooks" => {
                let parent = text(request, "parent");
                let names = self
                    .library
                    .books
                    .keys()
                    .filter(|name| is_in(parent, name))
                    .cloned()
                    .collect();
                self.page(request, parent, names, false)
            }
            "SearchBooks" => {
                let query = text(request, "query").to_lowercase();
                let titled = |name: &str| {
                    let title = self.library.books[name]
                        .get("title")
                        .and_then(Value::as_str);
                    title.unwrap_or_default().to_lowercase().contains(&query)
                };
                let mut names: Vec<_> = ready
                    .selected()
                    .iter()
                    .map(|name| name.as_str().to_string())
                    .collect();
                names.retain(|name| titled(name));
                names.sort();
                self.page(request, text(request, "parent"), names, true)
            }
            "CreateBook" => self.create(request),
            "UpdateBook" => {
                let mut next = self.library.clone();
                let answer = self.update(request, &mut next);
                if !holds(request, "validateOnly") && matches!(answer, Answer::Done(_)) {
                    *self.library = next;
                }
                answer
            }
            "BatchUpdateBooks" => {
                let requests = || request["requests"].as_array().into_iter().flatten();
                // What does not exist is said before what else is wrong.
                if requests().any(|one| self.lacks(one)) {
                    return self.missing();
                }
                let mut next = self.library.clone();
                let mut written = Vec::new();
                for one in requests() {
                    match self.update(one, &mut next) {
                        Answer::Done(book) => written.push(book),
                        refused @ Answer::Refused(_) => return refused,
                    }
                }
                *self.library = next;
                Answer::Done(books(written))
            }
            "DeleteBook" => {
                let name = text(request, "name");
                self.library.lent.remove(name);
                if self.library.books.remove(name).is_none() && !holds(request, "allowMissing") {
                    return self.missing();
                }
                Answer::Done(json!({}))
            }
            "MoveBook" => {
                let name = text(request, "name");
                let id = name.rsplit('/').next().unwrap_or_default();
                let to = format!("{}/books/{id}", text(request, "destinationParent"));
                let book = self
                    .library
                    .books
                    .remove(name)
                    .expect("found before the destination");
                self.library.books.insert(to.clone(), book);
                if self.library.lent.remove(name) {
                    self.library.lent.insert(to.clone());
                }
                Answer::Done(self.shown(&to))
            }
            "LendBooks" => self.lend(request, ready),
            other => panic!("no handler for {other}"),
        }
    }

    fn page(&self, request: &Value, parent: &str, names: Vec<String>, counts: bool) -> Answer {
        if !self.shelf_exists(parent) {
            return self.missing();
        }
        let size = match request["pageSize"].as_i64().unwrap_or_default() {
            size if size < 0 => return self.invalid(),
            0 => 50,
            size => size.min(MOST),
        };
        // Only a server can make a token that is valid.
        if !text(request, "pageToken").is_empty() {
            return self.invalid();
        }
        let size = usize::try_from(size).expect("not negative");
        let mut page = books(
            names
                .iter()
                .take(size)
                .map(|name| self.shown(name))
                .collect(),
        );
        if names.len() > size {
            page["nextPageToken"] = json!("another");
        }
        if counts && !names.is_empty() {
            page["totalSize"] = json!(names.len());
        }
        Answer::Done(page)
    }

    fn create(&mut self, request: &Value) -> Answer {
        let Some(from) = request["book"].as_object() else {
            return self.invalid();
        };
        let id = Some(text(request, "bookId"))
            .filter(|id| !id.is_empty())
            .unwrap_or("new");
        let name = format!("{}/books/{id}", text(request, "parent"));
        assert!(
            !self.exists(&name),
            "the crate released a name that is taken"
        );
        let mut book = Map::new();
        for field in WRITABLE {
            copy(&mut book, from, field);
        }
        let mut shown = book.clone();
        shown.insert("name".into(), json!(name));
        if !holds(request, "validateOnly") {
            self.library.books.insert(name, tidy(book));
        }
        Answer::Done(tidy(shown).into())
    }

    /// Whether an update is of a book that is not there, and cannot be created.
    fn lacks(&self, request: &Value) -> bool {
        let name = text(&request["book"], "name");
        let can_create =
            holds(request, "allowMissing") && self.library.shelves.contains(shelf_of(name));
        !self.library.books.contains_key(name) && !can_create
    }

    fn update(&self, request: &Value, library: &mut Library) -> Answer {
        if self.lacks(request) {
            return self.missing();
        }
        let from = &request["book"];
        let name = text(from, "name").to_string();
        let mut book = library.books.get(&name).cloned().unwrap_or_default();
        let from = from.as_object().expect("the crate has read the name in it");
        let mask = texts(&request["updateMask"], "paths");
        if mask.is_empty() {
            for field in WRITABLE.iter().filter(|field| from.contains_key(**field)) {
                copy(&mut book, from, field);
            }
        }
        for path in &mask {
            match path.split_once('.') {
                None if path == "*" => WRITABLE
                    .iter()
                    .for_each(|field| copy(&mut book, from, field)),
                None if WRITABLE.contains(&path.as_str()) => copy(&mut book, from, path),
                None if path == "name" || path == "create_time" => {}
                Some(("labels", key)) => {
                    let key = key.trim_matches('`');
                    let labels = book.entry("labels").or_insert_with(|| json!({}));
                    let labels = labels.as_object_mut().expect("a map");
                    match from.get("labels").and_then(|labels| labels.get(key)) {
                        Some(value) => labels.insert(key.into(), value.clone()),
                        None => labels.remove(key),
                    };
                }
                _ => return self.invalid(),
            }
        }
        let book = tidy(book);
        library.books.insert(name.clone(), book.clone());
        let mut shown = book;
        shown.insert("name".into(), json!(name));
        Answer::Done(shown.into())
    }

    fn lend(&mut self, request: &Value, ready: &Ready) -> Answer {
        let names = texts(request, "names");
        let mut failed: Vec<_> = ready
            .failed_requests()
            .iter()
            .map(|(index, status)| (*index, refusal(status)))
            .collect();
        let partial = holds(request, "returnPartialSuccess");
        // What does not exist is said before what else is wrong.
        if !partial
            && names
                .iter()
                .any(|name| !self.library.books.contains_key(name))
        {
            return self.missing();
        }
        let mut lent = Vec::new();
        let mut all = self.library.lent.clone();
        for (index, name) in names.iter().enumerate() {
            if ready.effect_of(index).is_none() && partial {
                continue;
            }
            if let Err(status) = self.lendable(name, &all) {
                assert!(!partial, "the crate was told of this failure");
                return Answer::Refused(refusal(&status));
            }
            all.insert(name.clone());
            lent.push(name.clone());
        }
        failed.sort_by_key(|(index, _)| *index);
        let mut shown = books(lent.iter().map(|name| self.shown(name)).collect());
        shown["@type"] = json!("type.googleapis.com/library.v1.LendBooksResponse");
        self.library.lent = all;
        Answer::Done(operation(json!({ "response": shown }), failed))
    }
}

/// A finished operation. If every item failed, `result` is the error.
pub fn operation(result: Value, failed: Vec<(usize, Value)>) -> Value {
    let failed: Map<_, _> = failed
        .into_iter()
        .map(|(index, status)| (index.to_string(), status))
        .collect();
    let mut operation = json!({ "done": true, "metadata": { "@type": "type.googleapis.com/library.v1.LendBooksMetadata" } });
    if !failed.is_empty() {
        operation["metadata"]["failedRequests"] = failed.into();
    }
    for (field, value) in result.as_object().into_iter().flatten() {
        operation[field] = value.clone();
    }
    operation
}

fn books(books: Vec<Value>) -> Value {
    if books.is_empty() {
        json!({})
    } else {
        json!({ "books": books })
    }
}

const WRITABLE: [&str; 5] = ["title", "author", "owner", "lending", "labels"];

fn copy(into: &mut Map<String, Value>, from: &Map<String, Value>, field: &str) {
    match from.get(field) {
        Some(value) => into.insert(field.into(), value.clone()),
        None => into.remove(field),
    };
}

/// Without the fields that say as little as none would.
fn tidy(mut book: Map<String, Value>) -> Map<String, Value> {
    book.retain(|_, value| *value != json!("") && *value != json!({}));
    book
}
