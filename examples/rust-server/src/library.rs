//! The library behind the API, and the handlers of its books. Each runs in the
//! transaction that its call was decided in, and only after that.

use crate::api::proto::library::v1::book::Lending;
use crate::api::proto::library::v1::{
    BatchGetBooksRequest, BatchGetBooksResponse, BatchUpdateBooksRequest, BatchUpdateBooksResponse,
    Book, CreateBookRequest, DeleteBookRequest, GetBookRequest, ImportBooksRequest,
    ImportBooksResponse, ListBooksRequest, ListBooksResponse, MoveBookRequest, SearchBooksRequest,
    SearchBooksResponse, UpdateBookRequest, WatchBookRequest,
};
use crate::lending;
use crate::named;
use crate::store::{BOOK_OWNER, Place, REFERENCE_ONLY, Store, Transaction, stored_time};
use authz::request::WriteSelection;
use authz::server::{Effect, Ready};
use authz::{Name, Pattern};
use authz_tonic::{
    Access, Application, Cause, Failure, Identity, New, Reach, Roster, Route, Row, digest,
};
use std::ops::ControlFlow;
use std::sync::Arc;

/// One call to the library, for the same caller and in the same transaction.
pub type Work<'a> = authz_tonic::Work<'a, Library>;

/// The library, as the calls to its API need it.
pub struct Library(pub Arc<Store>);

impl Application for Library {
    type Transaction = Transaction;

    const PREDICATES: &'static [&'static str] = &[BOOK_OWNER, REFERENCE_ONLY];

    fn begin(&self, access: Access) -> Result<Transaction, Cause> {
        Ok(self.0.begin(access)?)
    }

    fn commit(&self, tx: Transaction) -> Result<(), Cause> {
        Ok(tx.commit()?)
    }

    fn find(
        &self,
        tx: &mut Transaction,
        caller: &Identity,
        names: &[Name],
        _: &[String],
    ) -> Result<Vec<Row>, Cause> {
        let owner = format!("users/{}", caller.subject);
        let mut rows = Vec::new();
        for name in names {
            match Place::of(name.as_str()) {
                Some(at) if at.id.is_empty() => {
                    if tx.has_shelf(at)? {
                        rows.push(shelf(name.clone()));
                    }
                }
                Some(at) => rows.extend(tx.book(at)?.map(|book| {
                    Row::new(name.clone())
                        .with(BOOK_OWNER, book.owner.as_ref() == Some(&owner))
                        .with(REFERENCE_ONLY, book.lending() == Lending::ReferenceOnly)
                })),
                None => {}
            }
        }
        Ok(rows)
    }

    /// Only a Search has open names here, and those are of shelves.
    fn matching(
        &self,
        tx: &mut Transaction,
        _: &Identity,
        pattern: &Pattern,
        _: &[String],
    ) -> Result<Vec<Row>, Cause> {
        let names = tx.shelves()?;
        let names = names.iter().map(|name| Ok(name.parse::<Name>()?));
        let mut names = names.collect::<Result<Vec<_>, Cause>>()?;
        names.retain(|name| pattern.matches(name));
        Ok(names.into_iter().map(shelf).collect())
    }

    /// Records what an agent is about to change for somebody.
    fn record(
        &self,
        tx: &mut Transaction,
        caller: &Identity,
        rpc: &str,
        effects: &[Effect],
    ) -> Result<(), Cause> {
        if let Some(agent) = &caller.agent {
            let effects: Vec<_> = effects.iter().map(describe).collect();
            let sql = "INSERT INTO audit (agent, subject, rpc, effects) VALUES (?, ?, ?, ?)";
            tx.execute(sql, [agent, &caller.subject, rpc, &effects.join("\n")])?;
        }
        Ok(())
    }
}

fn shelf(name: Name) -> Row {
    Row::new(name)
        .with(BOOK_OWNER, false)
        .with(REFERENCE_ONLY, false)
}

fn describe(effect: &Effect) -> String {
    match effect {
        Effect::Write(name) => format!("write {}", name.as_str()),
        Effect::Delete(name) => format!("delete {}", name.as_str()),
        Effect::Move {
            source,
            destination,
        } => format!("move {} {}", source.as_str(), destination.as_str()),
        Effect::NoChange => "nothing".to_owned(),
        _ => "other".to_owned(),
    }
}

pub const CREATE: &str = "library.v1.LibraryService/CreateBook";
pub const IMPORT: &str = "library.v1.LibraryService/ImportBooks";
pub const LEND: &str = "library.v1.LibraryService/LendBooks";

const PAGE: usize = 50;
const MOST_ON_A_PAGE: usize = 1000;

/// The whole API, as this server has it.
pub fn roster() -> Roster<Library> {
    Roster {
        routes: vec![
            Route::read("library.v1.LibraryService/GetBook", get),
            Route::read("library.v1.LibraryService/ListBooks", list),
            Route::write(CREATE, create).naming(new_name),
            Route::write("library.v1.LibraryService/UpdateBook", update),
            Route::write("library.v1.LibraryService/DeleteBook", delete),
            Route::read("library.v1.LibraryService/BatchGetBooks", batch_get),
            Route::write("library.v1.LibraryService/BatchUpdateBooks", batch_update),
            Route::read("library.v1.LibraryService/SearchBooks", search).finding(candidates),
            Route::write("library.v1.LibraryService/MoveBook", rename).naming(moved_name),
            Route::follow(
                "library.v1.LibraryService/WatchBook",
                |request: &WatchBookRequest| Some(&request.name),
                watched,
            ),
            Route::write(LEND, lending::lend)
                .failing(lending::unlendable)
                .recording(lending::all_failed),
            Route::collect(IMPORT, import),
            Route::read("library.v1.LibraryService/GetAuthor", named::author),
            Route::write("library.v1.StockService/ReportStock", named::report_stock),
            Route::read(
                "google.longrunning.Operations/GetOperation",
                lending::get_operation,
            ),
            Route::write(
                "google.longrunning.Operations/CancelOperation",
                lending::cancel_operation,
            ),
        ],
        policies: vec![
            ("author_or_editor", named::author_or_editor),
            ("book_importer", named::book_importer),
            ("branch_controller", named::branch_controller),
            ("operation_creator", lending::operation_creator),
        ],
    }
}

/// A name from a request that the crate has bound.
pub fn name(text: &str) -> Result<Name, Failure> {
    text.parse().map_err(Failure::fault)
}

fn place(name: &str) -> Result<Place<'_>, Failure> {
    Place::of(name).ok_or_else(|| Failure::fault("the crate binds no other names"))
}

/// A book that the caller may know of.
pub fn existing(work: &mut Work<'_>, name: &str) -> Result<Book, Failure> {
    work.tx()?
        .book(place(name)?)?
        .ok_or_else(Failure::not_found)
}

/// "-" stands for any shelves that there are.
fn need_shelf(work: &mut Work<'_>, at: Place<'_>) -> Result<(), Failure> {
    if at.shelf == "-" || work.tx()?.has_shelf(at)? {
        Ok(())
    } else {
        Err(Failure::not_found())
    }
}

fn get(work: &mut Work<'_>, request: GetBookRequest, _: &Ready) -> Result<Book, Failure> {
    existing(work, &request.name)
}

/// The book as it is now, if it is not what the caller has already.
fn watched(
    work: &mut Work<'_>,
    request: WatchBookRequest,
    _: &Ready,
    last: &mut Option<Book>,
) -> Result<ControlFlow<Vec<Book>, Vec<Book>>, Failure> {
    let book = existing(work, &request.name)?;
    let news = if last.as_ref() == Some(&book) {
        Vec::new()
    } else {
        vec![book.clone()]
    };
    *last = Some(book);
    Ok(ControlFlow::Continue(news))
}

/// One part of a list. Its token names the last book that the caller was given,
/// so it tells nothing about books in between that the caller cannot see.
struct Page {
    size: usize,
    after: [String; 2],
    /// What the pages are of. A token does not work for another list.
    what: String,
}

impl Page {
    /// Reads the fields that AIP-158 defines.
    fn of(size: i32, token: &str, what: &[&str]) -> Result<Self, Failure> {
        let size = match usize::try_from(size).map_err(|_| Failure::invalid_argument())? {
            0 => PAGE,
            size => size.min(MOST_ON_A_PAGE),
        };
        let mut page = Self {
            size,
            after: Default::default(),
            what: digest(&what.join("\0")),
        };
        if !token.is_empty() {
            let last =
                unhex(token).and_then(|token| serde_json::from_slice::<[String; 3]>(&token).ok());
            let Some([shelf, id, _]) = last.filter(|[_, _, what]| *what == page.what) else {
                return Err(Failure::invalid_argument());
            };
            page.after = [shelf, id];
        }
        Ok(page)
    }

    /// Whether a book belongs on this page or on a later one.
    fn reaches(&self, at: Place<'_>) -> bool {
        [at.shelf, at.id] > [self.after[0].as_str(), self.after[1].as_str()]
    }

    /// Leaves the books of the page, and returns the token of the next one. It
    /// is given one book more than the page can hold if there is a next one.
    fn cut(&self, books: &mut Vec<Book>) -> Result<String, Failure> {
        if books.len() <= self.size {
            return Ok(String::new());
        }
        books.truncate(self.size);
        let last = place(&books[self.size - 1].name)?;
        let token = serde_json::to_vec(&[last.shelf, last.id, &self.what])?;
        Ok(token.iter().map(|byte| format!("{byte:02x}")).collect())
    }
}

fn unhex(text: &str) -> Option<Vec<u8>> {
    let digits: Option<Vec<_>> = text.chars().map(|digit| digit.to_digit(16)).collect();
    let digits = digits.filter(|digits| digits.len().is_multiple_of(2))?;
    digits
        .chunks(2)
        .map(|pair| u8::try_from(pair[0] * 16 + pair[1]).ok())
        .collect()
}

fn list(
    work: &mut Work<'_>,
    request: ListBooksRequest,
    _: &Ready,
) -> Result<ListBooksResponse, Failure> {
    let at = place(&request.parent)?;
    need_shelf(work, at)?;
    let page = Page::of(
        request.page_size,
        &request.page_token,
        &["ListBooks", &request.parent],
    )?;
    let mut books = Vec::new();
    work.tx()?
        .books(at, [&page.after[0], &page.after[1]], |book| {
            books.push(book);
            books.len() <= page.size
        })?;
    let next_page_token = page.cut(&mut books)?;
    Ok(ListBooksResponse {
        books,
        next_page_token,
    })
}

/// Every book that a search could return. SQL narrows them to the shelf or the
/// branch, and the crate then leaves out what the caller cannot get.
fn candidates(
    work: &mut Work<'_>,
    request: SearchBooksRequest,
    patterns: &[Pattern],
) -> Result<Vec<Name>, Failure> {
    let query = request.query.to_lowercase();
    let mut found = Vec::new();
    work.tx()?
        .books(place(&request.parent)?, ["", ""], |book| {
            if book.title.to_lowercase().contains(&query) {
                found.extend(
                    book.name
                        .parse::<Name>()
                        .ok()
                        .filter(|name| patterns.iter().any(|pattern| pattern.matches(name))),
                );
            }
            true
        })?;
    Ok(found)
}

/// Counts and cuts into pages only what the caller can see.
fn search(
    work: &mut Work<'_>,
    request: SearchBooksRequest,
    ready: &Ready,
) -> Result<SearchBooksResponse, Failure> {
    need_shelf(work, place(&request.parent)?)?;
    let what = ["SearchBooks", &request.parent, &request.query];
    let page = Page::of(request.page_size, &request.page_token, &what)?;
    let mut selected = ready
        .selected()
        .iter()
        .map(|name| place(name.as_str()))
        .collect::<Result<Vec<_>, _>>()?;
    selected.sort_unstable();
    let mut books = Vec::new();
    for at in selected
        .iter()
        .filter(|at| page.reaches(**at))
        .take(page.size + 1)
    {
        books.extend(work.tx()?.book(*at)?);
    }
    let next_page_token = page.cut(&mut books)?;
    let total_size = i32::try_from(selected.len()).unwrap_or(i32::MAX);
    Ok(SearchBooksResponse {
        books,
        next_page_token,
        total_size,
    })
}

/// Chooses the name of a new book. The caller learns that a name is taken only
/// if it may see the book there, which is for the crate to say (§4.3).
fn new_name(
    work: &mut Work<'_>,
    request: CreateBookRequest,
    New { parent, id, .. }: New<'_>,
) -> Result<Name, Failure> {
    if request.book.is_none() {
        return Err(Failure::invalid_argument());
    }
    need_shelf(work, place(parent.as_str())?)?;
    let id = if id.is_empty() { &random_id()? } else { id };
    name(&format!("{}/books/{id}", parent.as_str()))
}

/// An ID that nobody can guess.
pub fn random_id() -> Result<String, Failure> {
    let mut random = [0; 16];
    getrandom::fill(&mut random).map_err(|error| Failure::fault(error.to_string()))?;
    Ok(random.iter().map(|byte| format!("{byte:02x}")).collect())
}

fn new_book(work: &Work<'_>, name: &Name) -> Book {
    Book {
        name: name.as_str().to_owned(),
        create_time: Some(stored_time(work.now())),
        ..Book::default()
    }
}

fn create(work: &mut Work<'_>, request: CreateBookRequest, _: &Ready) -> Result<Book, Failure> {
    let name = work.chosen()?;
    let from = request.book.unwrap_or_default();
    let mut book = new_book(work, &name);
    for field in FIELDS {
        copy(&mut book, &from, field);
    }
    work.tx()?.put(&book)?;
    work.changes(name);
    Ok(book)
}

fn update(work: &mut Work<'_>, request: UpdateBookRequest, ready: &Ready) -> Result<Book, Failure> {
    write(
        work,
        &request,
        ready.plan().and_then(|plan| plan.writes().first()),
    )
}

fn batch_update(
    work: &mut Work<'_>,
    request: BatchUpdateBooksRequest,
    ready: &Ready,
) -> Result<BatchUpdateBooksResponse, Failure> {
    let writes = ready
        .plan()
        .map(authz::request::Plan::writes)
        .unwrap_or_default();
    // What is missing is said before what else is wrong (§4.3).
    for one in &request.requests {
        written(work, one)?;
    }
    let mut books = Vec::new();
    for (i, one) in request.requests.iter().enumerate() {
        if one.validate_only {
            // Only the batch as a whole could be tried out.
            return Err(Failure::invalid_argument());
        }
        books.push(write(
            work,
            one,
            writes.iter().find(|write| write.item() == Some(i)),
        )?);
    }
    Ok(BatchUpdateBooksResponse { books })
}

/// The book that an update is about, as it is before. If there is none, it is a
/// new one, and the request has to allow that.
fn written(work: &mut Work<'_>, request: &UpdateBookRequest) -> Result<Book, Failure> {
    let text = request.book.as_ref().map_or("", |book| &book.name);
    let at = place(text)?;
    match work.tx()?.book(at)? {
        Some(book) => Ok(book),
        None if !request.allow_missing => Err(Failure::not_found()),
        None => {
            need_shelf(work, at)?;
            Ok(new_book(work, &name(text)?))
        }
    }
}

/// Changes a book, or creates it if the request allows that. It writes the very
/// fields that the crate has decided about.
fn write(
    work: &mut Work<'_>,
    request: &UpdateBookRequest,
    selection: Option<&WriteSelection>,
) -> Result<Book, Failure> {
    let from = request.book.clone().unwrap_or_default();
    let name = name(&from.name)?;
    let mut book = written(work, request)?;
    let selection = selection.ok_or_else(|| Failure::fault("the crate plans every write"))?;
    let mask = selection.masks().concat();
    let paths = if mask.is_empty() {
        selection.populated().unwrap_or_default()
    } else {
        &mask
    };
    for path in paths {
        match path.split_once('.') {
            _ if path == "*" => FIELDS
                .iter()
                .for_each(|field| copy(&mut book, &from, field)),
            None if FIELDS.contains(&path.as_str()) => copy(&mut book, &from, path),
            Some(("labels", key)) if !key.is_empty() => {
                let key = key.trim_matches('`');
                match from.labels.get(key) {
                    Some(value) => book.labels.insert(key.to_owned(), value.clone()),
                    None => book.labels.remove(key),
                };
            }
            // Nobody can write them, and to say so is no mistake (AIP-203).
            _ if ["name", "create_time"].contains(&path.split('.').next().unwrap_or_default()) => {}
            _ => return Err(Failure::invalid_argument()),
        }
    }
    work.tx()?.put(&book)?;
    work.changes(name);
    Ok(book)
}

/// The fields that a caller can write.
const FIELDS: [&str; 5] = ["title", "author", "owner", "lending", "labels"];

fn copy(into: &mut Book, from: &Book, field: &str) {
    match field {
        "title" => into.title.clone_from(&from.title),
        "author" => into.author.clone_from(&from.author),
        // To name nobody is to have no owner.
        "owner" => into.owner = from.owner.clone().filter(|owner| !owner.is_empty()),
        "lending" => into.lending = from.lending,
        _ => into.labels.clone_from(&from.labels),
    }
}

fn delete(work: &mut Work<'_>, request: DeleteBookRequest, _: &Ready) -> Result<(), Failure> {
    let name = name(&request.name)?;
    if !work.tx()?.remove(place(&request.name)?)? && !request.allow_missing {
        return Err(Failure::not_found());
    }
    work.changes(name);
    Ok(())
}

fn batch_get(
    work: &mut Work<'_>,
    request: BatchGetBooksRequest,
    _: &Ready,
) -> Result<BatchGetBooksResponse, Failure> {
    let books = request
        .names
        .iter()
        .map(|name| existing(work, name))
        .collect::<Result<_, _>>()?;
    Ok(BatchGetBooksResponse { books })
}

/// A book keeps its ID when it moves.
fn moved_name(
    work: &mut Work<'_>,
    request: MoveBookRequest,
    New { parent, .. }: New<'_>,
) -> Result<Name, Failure> {
    existing(work, &request.name)?;
    need_shelf(work, place(parent.as_str())?)?;
    name(&format!(
        "{}/books/{}",
        parent.as_str(),
        place(&request.name)?.id
    ))
}

fn rename(work: &mut Work<'_>, request: MoveBookRequest, _: &Ready) -> Result<Book, Failure> {
    let (from, to) = (name(&request.name)?, work.chosen()?);
    work.tx()?
        .rename(place(from.as_str())?, place(to.as_str())?)?;
    let book = existing(work, to.as_str())?;
    work.changes(from);
    work.changes(to);
    Ok(book)
}

/// Adds every book or none. Each is decided as if its caller had created it with
/// a call of its own.
fn import(
    work: &mut Work<'_>,
    requests: Vec<ImportBooksRequest>,
) -> Result<ImportBooksResponse, Failure> {
    let imported_count = i32::try_from(requests.len()).unwrap_or(i32::MAX);
    for ImportBooksRequest {
        parent,
        book_id,
        book,
    } in requests
    {
        let names_a_book = !book_id.is_empty();
        let creation = CreateBookRequest {
            parent,
            book_id,
            book,
            validate_only: false,
        };
        work.run(CREATE, &creation)?;
        if !names_a_book {
            return Err(Failure::invalid_argument());
        }
    }
    Ok(ImportBooksResponse { imported_count })
}

/// Whether a caller can create a book anywhere at all.
pub fn may_import(work: &Work<'_>) -> Result<bool, Failure> {
    Ok(work.reach("books.create")? > Reach::Nowhere)
}
