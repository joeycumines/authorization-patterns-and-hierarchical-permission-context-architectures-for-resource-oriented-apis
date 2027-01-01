package library

import (
	"context"
	"database/sql"
	"errors"
	"fmt"

	"example.com/authz"
	pb "example.com/library/internal/gen/library/v1"
)

// Contents is what a library holds.
type Contents struct {
	// Shelves are the names of the shelves.
	Shelves []string
	Books   []*pb.Book
	Authors []Author
}

// Author is an entry about somebody who can sign in as the subject.
type Author struct{ ID, Subject, DisplayName string }

// Fill replaces all that a library holds.
func Fill(ctx context.Context, db *sql.DB, contents Contents) error {
	inner, err := db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer inner.Rollback()
	t := &tx{Tx: inner, caller: &authz.Caller{}}
	for _, table := range []string{"operations", "loans", "stock", "authors", "books", "shelves"} {
		if _, err := t.ExecContext(ctx, "DELETE FROM "+table); err != nil {
			return err
		}
	}
	for _, name := range contents.Shelves {
		at := placeOf(name)
		if _, err := t.ExecContext(ctx, "INSERT INTO shelves (branch, shelf) VALUES (?, ?)", at.branch, at.shelf); err != nil {
			return fmt.Errorf("%s: %w", name, err)
		}
	}
	for _, book := range contents.Books {
		if err := t.write(ctx, book); err != nil {
			return fmt.Errorf("%s: %w", book.GetName(), err)
		}
	}
	for _, author := range contents.Authors {
		if _, err := t.ExecContext(ctx, "INSERT INTO authors (id, subject, display_name) VALUES (?, ?, ?)",
			author.ID, author.Subject, author.DisplayName); err != nil {
			return fmt.Errorf("%s: %w", author.ID, err)
		}
	}
	return t.Commit()
}

// Publish stores what decides calls and returns its revision. The release
// identifies the program that decides with it, and with it the descriptors. The
// same document for the same release keeps its revision, also when the server
// starts again. If it comes back after another one, it is a new state: answers
// from its first time are older than those of the other (§3.8).
func Publish(ctx context.Context, db *sql.DB, release string, document []byte) (authz.Revision, error) {
	revision := authz.Revision{Epoch: 1}
	inner, err := db.BeginTx(ctx, nil)
	if err != nil {
		return revision, err
	}
	defer inner.Rollback()
	if err := inner.QueryRowContext(ctx, "SELECT authority FROM identity").Scan(&revision.Authority); err != nil {
		return revision, err
	}
	var last, lastRelease string
	err = inner.QueryRowContext(ctx, "SELECT revision, release, document FROM bindings ORDER BY revision DESC LIMIT 1").
		Scan(&revision.Number, &lastRelease, &last)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return revision, err
	}
	if err == nil && lastRelease == release && last == string(document) {
		return revision, nil
	}
	result, err := inner.ExecContext(ctx, "INSERT INTO bindings (release, document) VALUES (?, ?)", release, string(document))
	if err != nil {
		return revision, err
	}
	number, err := result.LastInsertId()
	if err != nil {
		return revision, err
	}
	revision.Number = uint64(number)
	return revision, inner.Commit()
}

// Demo returns a small library to try the server with.
func Demo() Contents {
	book := func(name, title, author, owner string, lending pb.Book_Lending) *pb.Book {
		b := &pb.Book{Name: name, Title: title, Author: author, Lending: lending}
		if owner != "" {
			b.Owner = &owner
		}
		return b
	}
	return Contents{
		Shelves: []string{"branches/north/shelves/fiction", "branches/north/shelves/rare", "branches/south/shelves/fiction"},
		Books: []*pb.Book{
			book("branches/north/shelves/fiction/books/emma", "Emma", "Jane Austen", "", pb.Book_LOAN),
			book("branches/north/shelves/fiction/books/ulysses", "Ulysses", "James Joyce", "users/cleo", pb.Book_LOAN),
			book("branches/north/shelves/rare/books/folio", "First Folio", "William Shakespeare", "users/ada", pb.Book_REFERENCE_ONLY),
			book("branches/south/shelves/fiction/books/emma", "Emma", "Jane Austen", "users/dan", pb.Book_LOAN),
			book("branches/south/shelves/fiction/books/dracula", "Dracula", "Bram Stoker", "", pb.Book_LOAN),
		},
		Authors: []Author{{ID: "eve@example.com", Subject: "eve", DisplayName: "Eve"}, {ID: "100%real", Subject: "finn", DisplayName: "Finn"}},
	}
}
