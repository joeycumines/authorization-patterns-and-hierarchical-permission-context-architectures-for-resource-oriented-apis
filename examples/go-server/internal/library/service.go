// Package library is the service itself. Its handlers have the effects, each
// in one transaction with the checks that depend on what is stored.
package library

import (
	"cmp"
	"context"
	"database/sql"
	"encoding/base64"
	"encoding/json"
	"errors"
	"net/http"
	"strings"
	"time"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"

	"example.com/authz"
	"example.com/authz/authn"
	"example.com/authz/gate"
	"example.com/authz/server"
	pb "example.com/library/internal/gen/library/v1"
)

const service = "library.v1.LibraryService/"

// Service implements every service of the API. It knows callers only as the gate
// has admitted them, and not how any of them was authenticated.
type Service struct {
	pb.UnimplementedLibraryServiceServer
	pb.UnimplementedStockServiceServer
	longrunningpb.UnimplementedOperationsServer

	db      *sql.DB
	changes changes
}

// New returns the service on this database.
func New(db *sql.DB) *Service { return &Service{db: db} }

// API returns what the descriptors that this program was built from declare.
func API() (*authz.Interpretation, error) {
	return authz.Interpret(authz.Compiled(pb.File_library_proto), pb.LibraryService_ServiceDesc.ServiceName, "library.options.v1")
}

// Engine returns an engine that knows the handlers of this service.
func (s *Service) Engine(api *authz.Interpretation, policy *authz.Policy, options ...authz.EngineOption) (*authz.Engine, error) {
	return authz.New(api, policy, append(options,
		authz.WithPredicates(bookOwner, referenceOnly),
		authz.WithSettling(
			service+"GetBook", service+"ListBooks", service+"CreateBook", service+"UpdateBook", service+"DeleteBook",
			service+"BatchGetBooks", service+"BatchUpdateBooks", service+"SearchBooks", service+"MoveBook",
			service+"WatchBook", service+"LendBooks",
		),
		authz.WithHandlerPolicy("operation_creator", s.operationCreator),
		authz.WithHandlerPolicy("book_importer", bookImporter),
		authz.WithHandlerPolicy("author_or_editor", s.authorOrEditor),
		authz.WithHandlerPolicy("branch_controller", branchController),
	)...)
}

// Configure fills in what every server of the library has, whatever facts its
// callers are known by.
func Configure[F any](s *Service, api *authz.Interpretation, config server.Config[F]) server.Config[F] {
	config.API, config.Grace = api, 10*time.Second
	config.Register = func(to grpc.ServiceRegistrar) {
		pb.RegisterLibraryServiceServer(to, s)
		pb.RegisterStockServiceServer(to, s)
		server.RegisterOperations(to, s)
	}
	config.Route = func(ctx context.Context, mux *runtime.ServeMux, conn grpc.ClientConnInterface) error {
		return errors.Join(
			pb.RegisterLibraryServiceHandlerClient(ctx, mux, pb.NewLibraryServiceClient(conn)),
			pb.RegisterStockServiceHandlerClient(ctx, mux, pb.NewStockServiceClient(conn)),
			server.RouteOperations(mux, conn, "/v1"),
		)
	}
	config.Open = map[string]http.Handler{
		"/v1/descriptors.pb": server.Descriptors(api),
		"/v1/manifest.json":  server.Manifest(api),
	}
	return config
}

// begin starts a transaction. The caller has to end it.
func (s *Service) begin(ctx context.Context, caller *authz.Caller, readOnly bool) (*tx, error) {
	inner, err := s.db.BeginTx(ctx, &sql.TxOptions{ReadOnly: readOnly})
	if err != nil {
		return nil, err
	}
	return &tx{Tx: inner, caller: caller}, nil
}

// transact settles a call and has its effect, or neither. Both see one state
// of the database, so nothing can change between the check and the effect.
func (s *Service) transact(ctx context.Context, admission *gate.Admission, readOnly bool, do func(*tx) error) error {
	t, err := s.begin(ctx, admission.Caller, readOnly)
	if err != nil {
		return err
	}
	// It does nothing after a commit.
	defer t.Rollback()
	if err := admission.Call.Settle(ctx, t); err != nil {
		return err
	}
	if err := do(t); err != nil || t.dry {
		return err
	}
	return t.Commit()
}

func (s *Service) read(ctx context.Context, do func(*tx) error) error {
	return s.transact(ctx, gate.Admitted(ctx), true, do)
}

// write tells the watchers of these books about a change.
func (s *Service) write(ctx context.Context, do func(*tx) (changed []string, err error)) error {
	var changed []string
	dry := false
	err := s.transact(ctx, gate.Admitted(ctx), false, func(t *tx) error {
		var err error
		changed, err = do(t)
		dry = t.dry
		return err
	})
	if err == nil && !dry {
		s.changes.announce(changed)
	}
	return err
}

func fail(ctx context.Context, code codes.Code) error { return gate.Admitted(ctx).Engine.Fail(code) }

const (
	defaultPage = 50
	maxPage     = 1000
)

// page is a part of a list. Its token names the last book that the caller was
// given, so it tells nothing about books in between that it cannot see.
type page struct {
	after place
	what  string
	size  int
}

type pageToken struct {
	Shelf string
	ID    string
	// What the pages are of. A token does not work for another list.
	What string
}

// pageOf reads the fields that AIP-158 defines, for a list of something.
func pageOf(size int32, token string, what ...string) (page, error) {
	p := page{size: int(size), what: authn.Digest(strings.Join(what, "\x00"))}
	switch {
	case size < 0:
		return p, errors.New("a page has no negative size")
	case size == 0:
		p.size = defaultPage
	case size > maxPage:
		p.size = maxPage
	}
	if token == "" {
		return p, nil
	}
	data, err := base64.RawURLEncoding.DecodeString(token)
	if err != nil {
		return p, err
	}
	var last pageToken
	if err := json.Unmarshal(data, &last); err != nil {
		return p, err
	}
	if last.What != p.what {
		return p, errors.New("the token is of another list")
	}
	p.after = place{shelf: last.Shelf, id: last.ID}
	return p, nil
}

func (p page) isAfter(is place) bool {
	return cmp.Or(cmp.Compare(is.shelf, p.after.shelf), cmp.Compare(is.id, p.after.id)) > 0
}

// cut returns the books of the page and the token of the next. It is given one
// book more than the page can hold if there is a next.
func (p page) cut(books []*pb.Book) ([]*pb.Book, string) {
	if len(books) <= p.size {
		return books, ""
	}
	books = books[:p.size]
	last := placeOf(books[len(books)-1].GetName())
	data, err := json.Marshal(pageToken{Shelf: last.shelf, ID: last.id, What: p.what})
	if err != nil {
		panic(err) // Strings can always be encoded.
	}
	return books, base64.RawURLEncoding.EncodeToString(data)
}
