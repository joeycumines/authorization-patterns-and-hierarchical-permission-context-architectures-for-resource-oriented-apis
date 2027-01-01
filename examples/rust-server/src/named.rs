//! The policies in the service's own code, with the handlers that they guard.
//! Their refusals name nothing but what the caller has sent.

use crate::api::proto::library::v1::{
    Author, GetAuthorRequest, ReportStockRequest, ReportStockResponse,
};
use crate::library::{Work, may_import};
use authz::request::Call;
use authz::server::{PolicyOutcome, Ready, ReportSpelling};
use authz_tonic::{Failure, Reach, decided};
use rusqlite::OptionalExtension;

/// Lets authors see their own entry, and those who may change every book see
/// all of them. The ID of an author can hold characters that a resource name of
/// this API cannot, so the request is read as it was written.
pub fn author_or_editor(work: &mut Work<'_>, call: Call<'_>) -> Result<PolicyOutcome, Failure> {
    let name = work.named(call)?.texts("name")?.into_iter().next();
    let text = name
        .as_ref()
        .map(ReportSpelling::as_str)
        .unwrap_or_default();
    let sql = "SELECT subject FROM authors WHERE 'authors/' || id = ?";
    let subject: Option<String> = work
        .tx()?
        .query_row(sql, [text], |row| row.get(0))
        .optional()?;
    let own = subject.as_ref() == Some(&work.caller().subject) && work.caller().agent.is_none();
    Ok(decided(
        own || work.reach("books.update")? == Reach::Everywhere,
        name,
    ))
}

pub fn author(
    work: &mut Work<'_>,
    request: GetAuthorRequest,
    _: &Ready,
) -> Result<Author, Failure> {
    let sql = "SELECT display_name FROM authors WHERE 'authors/' || id = ?";
    let found = work
        .tx()?
        .query_row(sql, [&request.name], |row| row.get(0))
        .optional()?;
    let display_name = found.ok_or_else(Failure::not_found)?;
    Ok(Author {
        name: request.name,
        display_name,
    })
}

/// Lets a caller begin an import who can create a book somewhere. Where each one
/// goes is decided as it comes.
pub fn book_importer(work: &mut Work<'_>, _: Call<'_>) -> Result<PolicyOutcome, Failure> {
    Ok(decided(may_import(work)?, None))
}

/// Lets the machine of a branch report for that branch. No grant gives this to a
/// person.
pub fn branch_controller(work: &mut Work<'_>, call: Call<'_>) -> Result<PolicyOutcome, Failure> {
    let branch = work.named(call)?.texts("branch")?.into_iter().next();
    let id = branch
        .as_ref()
        .and_then(|branch| branch.as_str().strip_prefix("branches/"));
    let machine = work.caller().subject.strip_prefix("machines/");
    Ok(decided(id.is_some() && id == machine, branch))
}

pub fn report_stock(
    work: &mut Work<'_>,
    request: ReportStockRequest,
    _: &Ready,
) -> Result<ReportStockResponse, Failure> {
    if request.book_count < 0 {
        return Err(Failure::invalid_argument());
    }
    let sql = "INSERT INTO stock (branch, book_count) VALUES (?, ?) ON CONFLICT DO UPDATE SET book_count = excluded.book_count";
    let branch = request.branch.strip_prefix("branches/").unwrap_or_default();
    work.tx()?
        .execute(sql, rusqlite::params![branch, request.book_count])?;
    Ok(ReportStockResponse {})
}
