package library

import (
	"context"
	"database/sql"
	"errors"
	"io"
	"strings"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/proto"

	"example.com/authz"
	"example.com/authz/gate"
	pb "example.com/library/internal/gen/library/v1"
)

// authorOrEditor lets authors see their own entry, and those who may change
// every book see all of them.
func (s *Service) authorOrEditor(ctx context.Context, engine *authz.Engine, caller *authz.Caller, _ string, request proto.Message) error {
	name := request.(*pb.GetAuthorRequest).GetName()
	var subject string
	err := s.db.QueryRowContext(ctx, "SELECT subject FROM authors WHERE 'authors/' || id = ?", name).Scan(&subject)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return err
	}
	// An agent is not the author, whoever it acts for.
	if err == nil && subject == caller.Subject && caller.Agent == "" {
		return nil
	}
	if engine.AllowsEverywhere(ctx, caller, "books.update") != nil {
		return engine.Deny("", name)
	}
	return nil
}

// GetAuthor implements [pb.LibraryServiceServer].
func (s *Service) GetAuthor(ctx context.Context, request *pb.GetAuthorRequest) (*pb.Author, error) {
	author := &pb.Author{Name: request.GetName()}
	err := s.db.QueryRowContext(ctx, "SELECT display_name FROM authors WHERE 'authors/' || id = ?", author.GetName()).Scan(&author.DisplayName)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, fail(ctx, codes.NotFound)
	}
	return author, err
}

// bookImporter lets a caller begin an import who can create a book somewhere.
// Where each one goes is decided as for a CreateBook.
func bookImporter(ctx context.Context, engine *authz.Engine, caller *authz.Caller, _ string, _ proto.Message) error {
	if engine.AllowsSomewhere(ctx, caller, "books.create") != nil {
		return engine.Deny("", "")
	}
	return nil
}

// maxImport is the most books of one import. They are held in memory, because
// a client that sends slowly must not keep others from writing.
const maxImport = 1000

// ImportBooks implements [pb.LibraryServiceServer]. It adds every book or none.
func (s *Service) ImportBooks(stream grpc.ClientStreamingServer[pb.ImportBooksRequest, pb.ImportBooksResponse]) error {
	ctx := stream.Context()
	var creations []*pb.CreateBookRequest
	for {
		request, err := stream.Recv()
		if errors.Is(err, io.EOF) {
			break
		}
		if err != nil {
			return err
		}
		if len(creations) == maxImport {
			return fail(ctx, codes.ResourceExhausted)
		}
		creations = append(creations, &pb.CreateBookRequest{Parent: request.GetParent(), BookId: request.GetBookId(), Book: request.GetBook()})
	}
	// The client can have taken long. This is what was decided at its end.
	admission := gate.Admitted(ctx)
	var names []string
	err := s.keep(ctx, admission.Caller, func(t *tx) error {
		for _, creation := range creations {
			call, err := admission.Engine.Authorize(ctx, admission.Caller, service+"CreateBook", creation)
			if err != nil {
				return err
			}
			if err := call.Settle(ctx, t); err != nil {
				return err
			}
			if creation.GetBookId() == "" {
				return fail(ctx, codes.InvalidArgument)
			}
			book, err := s.create(ctx, t, call, creation)
			if err != nil {
				return err
			}
			names = append(names, book.GetName())
		}
		return nil
	})
	if err != nil {
		return err
	}
	s.changes.announce(names)
	return stream.SendAndClose(&pb.ImportBooksResponse{ImportedCount: int32(len(names))})
}

// branchController lets the machine of a branch report for that branch. No
// grant gives this to a person.
func branchController(_ context.Context, engine *authz.Engine, caller *authz.Caller, _ string, request proto.Message) error {
	branch := request.(*pb.ReportStockRequest).GetBranch()
	if id, ok := strings.CutPrefix(branch, "branches/"); ok && id != "" && caller.Subject == "machines/"+id {
		return nil
	}
	return engine.Deny("", branch)
}

// ReportStock implements [pb.StockServiceServer].
func (s *Service) ReportStock(ctx context.Context, request *pb.ReportStockRequest) (*pb.ReportStockResponse, error) {
	if request.GetBookCount() < 0 {
		return nil, fail(ctx, codes.InvalidArgument)
	}
	_, err := s.db.ExecContext(ctx, "INSERT INTO stock (branch, book_count) VALUES (?, ?) ON CONFLICT DO UPDATE SET book_count = excluded.book_count",
		strings.TrimPrefix(request.GetBranch(), "branches/"), request.GetBookCount())
	if err != nil {
		return nil, err
	}
	return &pb.ReportStockResponse{}, nil
}
