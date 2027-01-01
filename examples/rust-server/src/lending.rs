//! Lending is an operation (AIP-151). It is done at once, and stays for whoever
//! began it. A partial batch lends what it can. An atomic one lends all or none.

use crate::api::proto::google::longrunning::{
    CancelOperationRequest, GetOperationRequest, Operation, operation,
};
use crate::api::proto::google::rpc;
use crate::api::proto::library::v1::{
    LendBooksMetadata, LendBooksRequest, LendBooksResponse, book::Lending,
};
use crate::library::{LEND, Work, existing, random_id};
use crate::store::Place;
use authz::request::Call;
use authz::server::{Code, PolicyOutcome, Ready, Status};
use authz_tonic::{Failure, decided, status};
use prost::Message;
use rusqlite::{OptionalExtension, params};
use std::collections::BTreeSet;

/// Why a book cannot be lent, although the caller may lend it.
fn obstacle(work: &mut Work<'_>, name: &str) -> Result<Option<Status>, Failure> {
    let at = Place::of(name).ok_or_else(|| Failure::fault("not the name of a book"))?;
    let tx = work.tx()?;
    Ok(match tx.book(at)? {
        None => Some(Status::not_found(work.domain())),
        Some(book) if book.lending() == Lending::ReferenceOnly || tx.is_lent(at)? => {
            Some(Status::failed_precondition(work.domain()))
        }
        Some(_) => None,
    })
}

/// The items of a partial batch that fail for another reason than permission.
pub fn unlendable(
    work: &mut Work<'_>,
    request: LendBooksRequest,
    before: &[Option<Status>],
) -> Result<Vec<(usize, Status)>, Failure> {
    let mut failures = Vec::new();
    let mut lent = BTreeSet::new();
    for (i, text) in request.names.iter().enumerate() {
        if before.get(i).is_none_or(Option::is_some) {
            continue;
        }
        let taken = lent
            .contains(text)
            .then(|| Status::failed_precondition(work.domain()));
        match taken.map_or_else(|| obstacle(work, text), |status| Ok(Some(status)))? {
            Some(status) => failures.push((i, status)),
            None => drop(lent.insert(text.clone())),
        }
    }
    Ok(failures)
}

pub fn lend(
    work: &mut Work<'_>,
    request: LendBooksRequest,
    ready: &Ready,
) -> Result<Operation, Failure> {
    let failed = ready.failed_requests();
    let passed = request
        .names
        .iter()
        .enumerate()
        .filter(|(i, _)| failed.iter().all(|(failed, _)| failed != i));
    let passed: Vec<_> = passed.map(|(_, name)| name).collect();
    let mut books = Vec::new();
    for name in &passed {
        // What does not exist is said before what else is wrong.
        books.push(existing(work, name)?);
    }
    for name in &passed {
        if let Some(status) = obstacle(work, name)? {
            return Err(status.into());
        }
        let at = Place::of(name).ok_or_else(|| Failure::fault("not the name of a book"))?;
        let sql = "INSERT INTO loans (branch, shelf, id, borrower) VALUES (?, ?, ?, ?)";
        let borrower = &work.caller().subject;
        let row = [at.branch, at.shelf, at.id, borrower].map(String::from);
        work.tx()?.execute(sql, row)?;
    }
    let names = passed.into_iter().cloned().collect();
    let response = any("LendBooksResponse", &LendBooksResponse { books });
    finish(work, operation::Result::Response(response), failed, names)
}

/// The operation has failed, and the call that began it has not.
pub fn all_failed(work: &mut Work<'_>, status: &Status) -> Result<Operation, Failure> {
    finish(
        work,
        operation::Result::Error(stored(status)?),
        &status.failed_requests(),
        Vec::new(),
    )
}

/// A refusal as an operation keeps it.
fn stored(refusal: &Status) -> Result<rpc::Status, Failure> {
    Ok(rpc::Status::decode(status(refusal).details())?)
}

fn any(name: &str, message: &impl Message) -> prost_types::Any {
    prost_types::Any {
        type_url: format!("type.googleapis.com/library.v1.{name}"),
        value: message.encode_to_vec(),
    }
}

/// Stores the operation, with a request to lend the same books again. By that it
/// is decided later who may still look at it.
fn finish(
    work: &mut Work<'_>,
    result: operation::Result,
    failed: &[(usize, Status)],
    names: Vec<String>,
) -> Result<Operation, Failure> {
    let failed: Result<_, Failure> = failed
        .iter()
        .map(|(i, status)| Ok((i32::try_from(*i)?, stored(status)?)))
        .collect();
    let metadata = LendBooksMetadata {
        failed_requests: failed?,
    };
    let id = random_id()?;
    let operation = Operation {
        name: format!("operations/{id}"),
        metadata: Some(any("LendBooksMetadata", &metadata)),
        done: true,
        result: Some(result),
    };
    let again = LendBooksRequest {
        names,
        ..LendBooksRequest::default()
    };
    let sql = "INSERT INTO operations (id, creator, request, operation) VALUES (?, ?, ?, ?)";
    let creator = work.caller().subject.clone();
    work.tx()?.execute(
        sql,
        params![
            id,
            creator,
            again.encode_to_vec(),
            operation.encode_to_vec()
        ],
    )?;
    Ok(operation)
}

/// Lets the creator of an operation see and cancel it, for as long as it has the
/// right to lend the books in it.
pub fn operation_creator(work: &mut Work<'_>, call: Call<'_>) -> Result<PolicyOutcome, Failure> {
    let name = work.named(call)?.texts("name")?.into_iter().next();
    let id = name
        .as_ref()
        .and_then(|name| name.as_str().strip_prefix("operations/"))
        .unwrap_or_default()
        .to_owned();
    let sql = "SELECT request FROM operations WHERE id = ? AND creator = ?";
    let creator = work.caller().subject.clone();
    let again: Option<Vec<u8>> = work
        .tx()?
        .query_row(sql, [id, creator], |row| row.get(0))
        .optional()?;
    let Some(again) = again else {
        return Ok(decided(false, name));
    };
    // One without books tells nothing but why its creator was refused.
    let again = LendBooksRequest::decode(&*again)?;
    let allowed = again.names.is_empty()
        || match work.admit(LEND, &again) {
            // It has the right, and a book is gone by now.
            Err(Failure::Refused(status)) => status.code() == Code::NotFound,
            Err(failure) => return Err(failure),
            Ok(_) => true,
        };
    Ok(decided(allowed, name))
}

pub fn get_operation(
    work: &mut Work<'_>,
    request: GetOperationRequest,
    _: &Ready,
) -> Result<Operation, Failure> {
    let id = request.name.strip_prefix("operations/").unwrap_or_default();
    let sql = "SELECT operation FROM operations WHERE id = ?";
    let stored: Option<Vec<u8>> = work
        .tx()?
        .query_row(sql, [id], |row| row.get(0))
        .optional()?;
    Ok(Operation::decode(&*stored.ok_or_else(Failure::not_found)?)?)
}

/// Every operation is done before its name is known, so there is nothing left to
/// cancel.
pub fn cancel_operation(
    _: &mut Work<'_>,
    _: CancelOperationRequest,
    _: &Ready,
) -> Result<(), Failure> {
    Ok(())
}
