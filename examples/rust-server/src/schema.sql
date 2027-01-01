CREATE TABLE IF NOT EXISTS shelves (
  branch TEXT NOT NULL,
  shelf  TEXT NOT NULL,
  PRIMARY KEY (branch, shelf)
) STRICT, WITHOUT ROWID;

CREATE TABLE IF NOT EXISTS books (
  branch      TEXT NOT NULL,
  shelf       TEXT NOT NULL,
  id          TEXT NOT NULL,
  title       TEXT NOT NULL,
  author      TEXT NOT NULL,
  owner       TEXT NOT NULL,
  lending     INTEGER NOT NULL,
  labels      TEXT NOT NULL,
  create_time INTEGER NOT NULL,
  PRIMARY KEY (branch, shelf, id),
  FOREIGN KEY (branch, shelf) REFERENCES shelves
) STRICT, WITHOUT ROWID;

CREATE TABLE IF NOT EXISTS loans (
  branch   TEXT NOT NULL,
  shelf    TEXT NOT NULL,
  id       TEXT NOT NULL,
  borrower TEXT NOT NULL,
  PRIMARY KEY (branch, shelf, id),
  FOREIGN KEY (branch, shelf, id) REFERENCES books ON UPDATE CASCADE ON DELETE CASCADE
) STRICT, WITHOUT ROWID;

CREATE TABLE IF NOT EXISTS authors (
  id           TEXT PRIMARY KEY,
  subject      TEXT NOT NULL,
  display_name TEXT NOT NULL
) STRICT, WITHOUT ROWID;

CREATE TABLE IF NOT EXISTS stock (
  branch     TEXT PRIMARY KEY,
  book_count INTEGER NOT NULL
) STRICT, WITHOUT ROWID;

-- What an operation came to, with the call that began it.
CREATE TABLE IF NOT EXISTS operations (
  id        TEXT PRIMARY KEY,
  creator   TEXT NOT NULL,
  request   BLOB NOT NULL,
  operation BLOB NOT NULL
) STRICT, WITHOUT ROWID;

-- What an agent has changed for a user. It is written before the change.
CREATE TABLE IF NOT EXISTS audit (
  id      INTEGER PRIMARY KEY,
  time    INTEGER NOT NULL DEFAULT (unixepoch()),
  agent   TEXT NOT NULL,
  subject TEXT NOT NULL,
  rpc     TEXT NOT NULL,
  effects TEXT NOT NULL
) STRICT;

-- All bindings that were in force, under the revision that their answers name.
CREATE TABLE IF NOT EXISTS bindings (
  revision INTEGER PRIMARY KEY AUTOINCREMENT,
  release  TEXT NOT NULL,
  document TEXT NOT NULL
) STRICT;

-- What the revisions of this database are told from those of another by. After
-- it is restored from a backup or copied, DELETE FROM identity: the next start
-- makes another one. Otherwise clients would take its later revisions for
-- others with the same number, which they may have seen.
CREATE TABLE IF NOT EXISTS identity (
  only      INTEGER PRIMARY KEY CHECK (only = 1),
  authority TEXT NOT NULL
) STRICT;
INSERT OR IGNORE INTO identity (only, authority) VALUES (1, lower(hex(randomblob(16))));
