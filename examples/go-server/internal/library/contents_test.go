package library_test

import (
	"database/sql"
	"os"
	"path/filepath"
	"testing"

	"example.com/authz"
	"example.com/library/internal/library"
)

// A client takes one answer for newer than another by their revisions, so none
// may ever stand for two states (§3.8).
func TestRevisions(t *testing.T) {
	folder := t.TempDir()
	path, backup := filepath.Join(folder, "library.db"), filepath.Join(folder, "backup.db")
	open := func(path string) *sql.DB {
		t.Helper()
		db, err := library.Open(t.Context(), path)
		if err != nil {
			t.Fatal(err)
		}
		return db
	}
	publish := func(db *sql.DB, release, document string) authz.Revision {
		t.Helper()
		revision, err := library.Publish(t.Context(), db, release, []byte(document))
		if err != nil {
			t.Fatal(err)
		}
		return revision
	}
	db := open(path)
	first := publish(db, "1", "a")
	if _, err := db.Exec("VACUUM INTO ?", backup); err != nil {
		t.Fatal(err)
	}
	last := first
	for _, next := range [][2]string{{"1", "b"}, {"2", "b"}, {"2", "a"}, {"1", "a"}} {
		revision := publish(db, next[0], next[1])
		if revision.Authority != first.Authority || revision.Number <= last.Number {
			t.Errorf("%v: %+v does not follow %+v", next, revision, last)
		}
		last = revision
	}
	if err := db.Close(); err != nil {
		t.Fatal(err)
	}
	db = open(path)
	if again := publish(db, "1", "a"); again != last {
		t.Errorf("after a start: got %+v, want %+v", again, last)
	}
	if err := db.Close(); err != nil {
		t.Fatal(err)
	}

	// The backup does not know of the revisions that came after it.
	if err := os.Rename(backup, path); err != nil {
		t.Fatal(err)
	}
	db = open(path)
	if _, err := db.Exec("DELETE FROM identity"); err != nil {
		t.Fatal(err)
	}
	if err := db.Close(); err != nil {
		t.Fatal(err)
	}
	db = open(path)
	defer db.Close()
	if restored := publish(db, "1", "c"); restored.Authority == first.Authority || restored.Authority == "" {
		t.Errorf("after a restore: %+v can be taken for what was there before", restored)
	}
}
