//! What the library holds, in SQLite. The store knows nothing about policies:
//! it answers what is there and what is true of it.

use crate::api::proto::library::v1::{Book, book::Lending};
use authz::freshness::Revision;
use authz_tonic::Access;
use rusqlite::{Connection, OptionalExtension, Row, params, params_from_iter};
use std::collections::BTreeMap;
use std::ops::Deref;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, SystemTime};

/// Predicates that a policy can use. Of a shelf they are all false.
///
/// The caller answers for the book.
pub const BOOK_OWNER: &str = "book_owner";
/// The book cannot be taken home.
pub const REFERENCE_ONLY: &str = "reference_only";

const COLUMNS: &str = "branch, shelf, id, title, author, owner, lending, labels, create_time";

pub type Result<T> = rusqlite::Result<T>;

pub struct Store {
    path: PathBuf,
    /// Connections that no transaction has.
    idle: Mutex<Vec<Connection>>,
}

/// A transaction is rolled back unless it is committed.
pub struct Transaction {
    /// It is there until the end.
    connection: Option<Connection>,
    store: Arc<Store>,
}

/// Where a shelf or a book is. The order is that of lists.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place<'a> {
    pub branch: &'a str,
    pub shelf: &'a str,
    /// Empty for a shelf.
    pub id: &'a str,
}

impl<'a> Place<'a> {
    /// Returns nothing for the name of anything else. The shelf can be "-", which
    /// stands for all of them.
    pub fn of(name: &'a str) -> Option<Self> {
        let parts: Vec<_> = name.split('/').collect();
        match parts[..] {
            ["branches", branch, "shelves", shelf] => Some(Self {
                branch,
                shelf,
                id: "",
            }),
            ["branches", branch, "shelves", shelf, "books", id] => Some(Self { branch, shelf, id }),
            _ => None,
        }
    }
}

/// Everything that a library holds at first.
#[derive(Default)]
pub struct Contents {
    pub shelves: Vec<String>,
    pub books: Vec<Book>,
    /// ID, subject and display name.
    pub authors: Vec<[String; 3]>,
}

impl Store {
    /// Opens the library in a file and creates what is missing in it.
    pub fn open(path: impl Into<PathBuf>) -> Result<Arc<Self>> {
        let store = Self {
            path: path.into(),
            idle: Mutex::default(),
        };
        let connection = store.connect()?;
        connection.execute_batch(include_str!("schema.sql"))?;
        store.put_back(connection);
        Ok(Arc::new(store))
    }

    fn connect(&self) -> Result<Connection> {
        let connection = Connection::open(&self.path)?;
        connection.busy_timeout(Duration::from_secs(10))?;
        connection.pragma_update(None, "journal_mode", "WAL")?;
        connection.pragma_update(None, "foreign_keys", true)?;
        Ok(connection)
    }

    fn put_back(&self, connection: Connection) {
        self.idle
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(connection);
    }

    /// Begins a transaction. One that writes is the only one, so that nothing fails
    /// halfway because another has written in the meantime.
    pub fn begin(self: &Arc<Self>, access: Access) -> Result<Transaction> {
        let idle = self
            .idle
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .pop();
        let connection = match idle {
            Some(connection) => connection,
            None => self.connect()?,
        };
        connection.execute_batch(match access {
            Access::Read => "BEGIN",
            Access::Write => "BEGIN IMMEDIATE",
        })?;
        Ok(Transaction {
            connection: Some(connection),
            store: Arc::clone(self),
        })
    }

    /// Replaces all that the library holds.
    pub fn fill(self: &Arc<Self>, contents: &Contents) -> Result<()> {
        let tx = self.begin(Access::Write)?;
        for table in [
            "operations",
            "loans",
            "stock",
            "authors",
            "books",
            "shelves",
        ] {
            tx.execute(&format!("DELETE FROM {table}"), [])?;
        }
        for shelf in contents.shelves.iter().filter_map(|shelf| Place::of(shelf)) {
            tx.execute(
                "INSERT INTO shelves (branch, shelf) VALUES (?, ?)",
                [shelf.branch, shelf.shelf],
            )?;
        }
        for book in &contents.books {
            tx.put(book)?;
        }
        for author in &contents.authors {
            tx.execute(
                "INSERT INTO authors (id, subject, display_name) VALUES (?, ?, ?)",
                params_from_iter(author),
            )?;
        }
        tx.commit()
    }

    /// Stores what decides calls and returns its revision. The release identifies the
    /// program that decides with it, and with it the descriptors. The same document
    /// for the same release keeps its revision, also when the server starts again. If
    /// it comes back after another one, it is a new state: answers from its first
    /// time are older than those of the other (§3.8).
    pub fn publish(self: &Arc<Self>, release: &str, document: &str) -> Result<Revision> {
        let tx = self.begin(Access::Write)?;
        let sql = "SELECT release, document FROM bindings ORDER BY revision DESC LIMIT 1";
        let last: Option<[String; 2]> = tx
            .query_row(sql, [], |row| Ok([row.get(0)?, row.get(1)?]))
            .optional()?;
        if last.is_none_or(|last| last != [release, document]) {
            let sql = "INSERT INTO bindings (release, document) VALUES (?, ?)";
            tx.execute(sql, [release, document])?;
        }
        let sql = "SELECT authority, max(revision) FROM identity, bindings";
        let revision = tx.query_row(sql, [], |row| {
            let revision = Revision::new(&row.get::<_, String>(0)?, 1, unsigned(row, 1)?);
            revision.map_err(|error| rusqlite::Error::ToSqlConversionFailure(error.into()))
        })?;
        tx.commit()?;
        Ok(revision)
    }
}

impl Transaction {
    pub fn commit(mut self) -> Result<()> {
        if let Some(connection) = self.connection.take() {
            // Dropped if it fails, and SQLite then rolls back.
            connection.execute_batch("COMMIT")?;
            self.store.put_back(connection);
        }
        Ok(())
    }

    pub fn has_shelf(&self, at: Place<'_>) -> Result<bool> {
        let sql = "SELECT EXISTS (SELECT 1 FROM shelves WHERE branch = ? AND shelf = ?)";
        self.query_row(sql, [at.branch, at.shelf], |row| row.get(0))
    }

    /// The names of all shelves.
    pub fn shelves(&self) -> Result<Vec<String>> {
        let mut found =
            self.prepare_cached("SELECT branch, shelf FROM shelves ORDER BY branch, shelf")?;
        let read = |row: &Row<'_>| {
            Ok(shelf_name(
                &row.get::<_, String>(0)?,
                &row.get::<_, String>(1)?,
            ))
        };
        found.query_map([], read)?.collect()
    }

    pub fn book(&self, at: Place<'_>) -> Result<Option<Book>> {
        let sql = format!("SELECT {COLUMNS} FROM books WHERE branch = ? AND shelf = ? AND id = ?");
        self.prepare_cached(&sql)?
            .query_row([at.branch, at.shelf, at.id], read_book)
            .optional()
    }

    /// Visits the books of a shelf or, for the shelf "-", of the whole branch, in
    /// the order of their names, from after a shelf and an ID on. Ends early once
    /// it is told `false`.
    pub fn books(
        &self,
        at: Place<'_>,
        after: [&str; 2],
        mut visit: impl FnMut(Book) -> bool,
    ) -> Result<()> {
        let sql = format!(
            "SELECT {COLUMNS} FROM books WHERE branch = ?1 AND (?2 = '-' OR shelf = ?2) AND (shelf, id) > (?3, ?4)
             ORDER BY shelf, id"
        );
        let mut found = self.prepare_cached(&sql)?;
        let mut rows = found.query([at.branch, at.shelf, after[0], after[1]])?;
        while let Some(row) = rows.next()? {
            if !visit(read_book(row)?) {
                break;
            }
        }
        Ok(())
    }

    /// Stores a book as it is given, whether it exists or not.
    pub fn put(&self, book: &Book) -> Result<()> {
        let sql = format!(
            "INSERT INTO books ({COLUMNS}) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
             ON CONFLICT DO UPDATE SET title = excluded.title, author = excluded.author, owner = excluded.owner,
               lending = excluded.lending, labels = excluded.labels"
        );
        let invalid = |error: Box<dyn std::error::Error + Send + Sync>| {
            rusqlite::Error::ToSqlConversionFailure(error)
        };
        let at = Place::of(&book.name).ok_or_else(|| invalid("not the name of a book".into()))?;
        let labels = serde_json::to_string(&book.labels).map_err(|error| invalid(error.into()))?;
        let created = book.create_time.unwrap_or_default();
        self.prepare_cached(&sql)?.execute(params![
            at.branch,
            at.shelf,
            at.id,
            book.title,
            book.author,
            book.owner.as_deref().unwrap_or_default(),
            book.lending,
            labels,
            created.seconds * 1_000_000 + i64::from(created.nanos / 1000)
        ])?;
        Ok(())
    }

    /// Returns whether there was one.
    pub fn remove(&self, at: Place<'_>) -> Result<bool> {
        let sql = "DELETE FROM books WHERE branch = ? AND shelf = ? AND id = ?";
        Ok(self.execute(sql, [at.branch, at.shelf, at.id])? > 0)
    }

    pub fn rename(&self, from: Place<'_>, to: Place<'_>) -> Result<()> {
        let sql = "UPDATE books SET branch = ?, shelf = ?, id = ? WHERE branch = ? AND shelf = ? AND id = ?";
        self.execute(
            sql,
            [to.branch, to.shelf, to.id, from.branch, from.shelf, from.id],
        )
        .map(drop)
    }

    pub fn is_lent(&self, at: Place<'_>) -> Result<bool> {
        let sql = "SELECT EXISTS (SELECT 1 FROM loans WHERE branch = ? AND shelf = ? AND id = ?)";
        self.query_row(sql, [at.branch, at.shelf, at.id], |row| row.get(0))
    }
}

impl Deref for Transaction {
    type Target = Connection;

    fn deref(&self) -> &Connection {
        self.connection.as_ref().expect("it is there until the end")
    }
}

impl Drop for Transaction {
    fn drop(&mut self) {
        if let Some(connection) = self.connection.take()
            && connection.execute_batch("ROLLBACK").is_ok()
        {
            self.store.put_back(connection);
        }
    }
}

/// SQLite has signed numbers only. Nothing here is negative.
fn unsigned(row: &Row<'_>, index: usize) -> Result<u64> {
    let number: i64 = row.get(index)?;
    u64::try_from(number).map_err(|_| rusqlite::Error::IntegralValueOutOfRange(index, number))
}

fn shelf_name(branch: &str, shelf: &str) -> String {
    format!("branches/{branch}/shelves/{shelf}")
}

fn read_book(row: &Row<'_>) -> Result<Book> {
    let text = |index| row.get::<_, String>(index);
    let labels: BTreeMap<String, String> = serde_json::from_str(&text(7)?).map_err(|error| {
        rusqlite::Error::FromSqlConversionFailure(7, rusqlite::types::Type::Text, error.into())
    })?;
    let created: i64 = row.get(8)?;
    Ok(Book {
        name: format!("{}/books/{}", shelf_name(&text(0)?, &text(1)?), text(2)?),
        title: text(3)?,
        author: text(4)?,
        owner: Some(text(5)?).filter(|owner| !owner.is_empty()),
        lending: row.get(6)?,
        labels,
        create_time: Some(prost_types::Timestamp {
            seconds: created.div_euclid(1_000_000),
            nanos: i32::try_from(created.rem_euclid(1_000_000) * 1000).expect("less than a second"),
        }),
    })
}

/// The time as the store keeps it.
pub fn stored_time(time: SystemTime) -> prost_types::Timestamp {
    let mut time = prost_types::Timestamp::from(time);
    time.nanos -= time.nanos % 1000;
    time
}

/// A small library to try the server with.
pub fn demo() -> Contents {
    let book = |name: &str, title: &str, author: &str, owner: &str, lending: Lending| Book {
        name: format!("branches/{name}"),
        title: title.to_owned(),
        author: author.to_owned(),
        owner: Some(owner.to_owned()).filter(|owner| !owner.is_empty()),
        lending: lending.into(),
        ..Book::default()
    };
    let shelves = [
        "branches/north/shelves/fiction",
        "branches/north/shelves/rare",
        "branches/south/shelves/fiction",
    ];
    Contents {
        shelves: shelves.map(String::from).into(),
        books: vec![
            book(
                "north/shelves/fiction/books/emma",
                "Emma",
                "Jane Austen",
                "",
                Lending::Loan,
            ),
            book(
                "north/shelves/fiction/books/ulysses",
                "Ulysses",
                "James Joyce",
                "users/cleo",
                Lending::Loan,
            ),
            book(
                "north/shelves/rare/books/folio",
                "First Folio",
                "William Shakespeare",
                "users/ada",
                Lending::ReferenceOnly,
            ),
            book(
                "south/shelves/fiction/books/emma",
                "Emma",
                "Jane Austen",
                "users/dan",
                Lending::Loan,
            ),
            book(
                "south/shelves/fiction/books/dracula",
                "Dracula",
                "Bram Stoker",
                "",
                Lending::Loan,
            ),
        ],
        authors: [
            ["eve@example.com", "eve", "Eve"],
            ["100%real", "finn", "Finn"],
        ]
        .map(|author| author.map(String::from))
        .into(),
    }
}
