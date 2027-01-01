package library

import (
	"context"
	"database/sql"
	_ "embed" // for the schema
	"encoding/json"
	"errors"
	"fmt"
	"net/url"
	"strings"
	"time"

	"google.golang.org/protobuf/types/known/timestamppb"
	_ "modernc.org/sqlite" // the driver

	"example.com/authz"
	pb "example.com/library/internal/gen/library/v1"
)

//go:embed schema.sql
var schema string

// The predicates that a policy can use, and what they say of a book. Of a
// shelf they are all false.
const (
	// bookOwner: the caller answers for the book.
	bookOwner = "book_owner"
	// referenceOnly: the book cannot be taken home.
	referenceOnly = "reference_only"
)

// Open opens the library in a file and creates what is missing in it. Every
// transaction that writes begins as the only one, so none fails halfway.
func Open(ctx context.Context, path string) (*sql.DB, error) {
	options := url.Values{
		"_txlock": {"immediate"}, "_busy_timeout": {"10000"}, "_foreign_keys": {"1"}, "_journal_mode": {"WAL"},
	}
	db, err := sql.Open("sqlite", "file:"+(&url.URL{Path: path}).EscapedPath()+"?"+options.Encode())
	if err != nil {
		return nil, err
	}
	if _, err := db.ExecContext(ctx, schema); err != nil {
		return nil, errors.Join(fmt.Errorf("schema: %w", err), db.Close())
	}
	return db, nil
}

// place is where a book stands.
type place struct{ branch, shelf, id string }

func (p place) shelfName() string {
	return "branches/" + p.branch + "/shelves/" + p.shelf
}

func (p place) name() string { return p.shelfName() + "/books/" + p.id }

// placeOf reads the name of a shelf or a book, after the engine found that it
// is one.
func placeOf(name string) place {
	parts := strings.Split(name, "/")
	p := place{branch: parts[1], shelf: parts[3]}
	if len(parts) == 6 {
		p.id = parts[5]
	}
	return p
}

// tx is the transaction of one call. It answers what the engine asks.
type tx struct {
	*sql.Tx
	caller *authz.Caller
	// dry has nothing kept, even if all goes well.
	dry bool
}

const bookColumns = "branch, shelf, id, title, author, owner, lending, labels, create_time"

type scanner interface{ Scan(into ...any) error }

func scanBook(from scanner) (*pb.Book, error) {
	var at place
	var labels, owner string
	var created int64
	book := &pb.Book{}
	if err := from.Scan(&at.branch, &at.shelf, &at.id, &book.Title, &book.Author, &owner, &book.Lending, &labels, &created); err != nil {
		return nil, err
	}
	if err := json.Unmarshal([]byte(labels), &book.Labels); err != nil {
		return nil, fmt.Errorf("labels of %s: %w", at.name(), err)
	}
	if owner != "" {
		book.Owner = &owner
	}
	book.Name, book.CreateTime = at.name(), timestamppb.New(time.UnixMicro(created))
	return book, nil
}

// book returns nil if there is none.
func (t *tx) book(ctx context.Context, at place) (*pb.Book, error) {
	row := t.QueryRowContext(ctx, "SELECT "+bookColumns+" FROM books WHERE branch = ? AND shelf = ? AND id = ?", at.branch, at.shelf, at.id)
	book, err := scanBook(row)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, nil
	}
	return book, err
}

func (t *tx) hasShelf(ctx context.Context, at place) (bool, error) {
	var found bool
	err := t.QueryRowContext(ctx, "SELECT EXISTS (SELECT 1 FROM shelves WHERE branch = ? AND shelf = ?)", at.branch, at.shelf).Scan(&found)
	return found, err
}

// audit records what an agent is about to change. It is part of the same
// transaction, so there is no change without a record, and no record of what
// has failed.
func (t *tx) audit(ctx context.Context, action string, at place) error {
	if t.caller.Agent == "" {
		return nil
	}
	_, err := t.ExecContext(ctx, "INSERT INTO audit (agent, subject, action, resource) VALUES (?, ?, ?, ?)",
		t.caller.Agent, t.caller.Subject, action, at.name())
	return err
}

// write stores a book as it is given, whether it exists or not.
func (t *tx) write(ctx context.Context, book *pb.Book) error {
	at := placeOf(book.GetName())
	if err := t.audit(ctx, "write", at); err != nil {
		return err
	}
	labels, err := json.Marshal(book.GetLabels())
	if err != nil {
		return err
	}
	_, err = t.ExecContext(ctx, `
		INSERT INTO books (`+bookColumns+`) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
		ON CONFLICT DO UPDATE SET title = excluded.title, author = excluded.author, owner = excluded.owner,
			lending = excluded.lending, labels = excluded.labels`,
		at.branch, at.shelf, at.id, book.GetTitle(), book.GetAuthor(), book.GetOwner(), book.GetLending(), string(labels),
		book.GetCreateTime().AsTime().UnixMicro())
	return err
}

// row is what the policy can ask about a book.
func (t *tx) row(book *pb.Book) authz.Row {
	return authz.Row{Name: authz.Name(book.GetName()), Holds: map[string]bool{
		bookOwner:     book.GetOwner() == "users/"+t.caller.Subject,
		referenceOnly: book.GetLending() == pb.Book_REFERENCE_ONLY,
	}}
}

func shelfRow(name string) authz.Row {
	return authz.Row{Name: authz.Name(name), Holds: map[string]bool{bookOwner: false, referenceOnly: false}}
}

// Find implements [authz.Rows].
func (t *tx) Find(ctx context.Context, names []authz.Name, _ []string) ([]authz.Row, error) {
	var rows []authz.Row
	for _, name := range names {
		switch len(name.Segments()) {
		case 4:
			found, err := t.hasShelf(ctx, placeOf(string(name)))
			if err != nil {
				return nil, err
			}
			if found {
				rows = append(rows, shelfRow(string(name)))
			}
		case 6:
			book, err := t.book(ctx, placeOf(string(name)))
			if err != nil {
				return nil, err
			}
			if book != nil {
				rows = append(rows, t.row(book))
			}
		}
	}
	return rows, nil
}

// Match implements [authz.Rows]. Only a Search has open names, and those are
// of shelves.
func (t *tx) Match(ctx context.Context, pattern authz.Pattern, _ []string) ([]authz.Row, error) {
	found, err := t.QueryContext(ctx, "SELECT branch, shelf FROM shelves ORDER BY branch, shelf")
	if err != nil {
		return nil, err
	}
	defer found.Close()
	var rows []authz.Row
	for found.Next() {
		var at place
		if err := found.Scan(&at.branch, &at.shelf); err != nil {
			return nil, err
		}
		if name := at.shelfName(); pattern.Matches(authz.Name(name)) {
			rows = append(rows, shelfRow(name))
		}
	}
	return rows, found.Err()
}

// shelves returns the books of a shelf or, for the shelf "-", of the whole
// branch, in the order of their names from after a book on.
func (t *tx) shelved(ctx context.Context, at, after place, visit func(*pb.Book) (more bool)) error {
	found, err := t.QueryContext(ctx, `
		SELECT `+bookColumns+` FROM books
		WHERE branch = ? AND (? = '-' OR shelf = ?) AND (shelf, id) > (?, ?)
		ORDER BY shelf, id`, at.branch, at.shelf, at.shelf, after.shelf, after.id)
	if err != nil {
		return err
	}
	defer found.Close()
	for found.Next() {
		book, err := scanBook(found)
		if err != nil {
			return err
		}
		if !visit(book) {
			return nil
		}
	}
	return found.Err()
}
