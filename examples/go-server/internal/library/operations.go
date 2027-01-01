package library

import (
	"context"
	"crypto/rand"
	"database/sql"
	"errors"
	"strings"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	rpcstatus "google.golang.org/genproto/googleapis/rpc/status"
	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/anypb"
	"google.golang.org/protobuf/types/known/emptypb"

	"example.com/authz"
	"example.com/authz/gate"
	pb "example.com/library/internal/gen/library/v1"
)

// LendBooks implements [pb.LibraryServiceServer]. It is done at once, and its
// operation stays for whoever began it. A partial batch lends what it can. An
// atomic one lends every book or none.
func (s *Service) LendBooks(ctx context.Context, request *pb.LendBooksRequest) (*longrunningpb.Operation, error) {
	admission := gate.Admitted(ctx)
	operation := &longrunningpb.Operation{Name: "operations/" + strings.ToLower(rand.Text()), Done: true}
	lent := &pb.LendBooksResponse{}
	err := s.write(ctx, func(t *tx) (changed []string, err error) {
		failed := map[int]*authz.Error{}
		for i, name := range request.GetNames() {
			if err := admission.Call.Failed()[i]; err != nil {
				failed[i] = err
				continue
			}
			book, err := s.lend(ctx, t, name)
			if refusal := (*authz.Error)(nil); errors.As(err, &refusal) && request.GetReturnPartialSuccess() {
				failed[i] = refusal
				continue
			}
			if err != nil {
				return nil, err
			}
			lent.Books = append(lent.Books, book)
			changed = append(changed, name)
		}
		if len(failed) == len(request.GetNames()) {
			return nil, admission.Call.AllFailed(failed)
		}
		return changed, s.finish(ctx, t, operation, lent, failed)
	})
	// If every item failed, the operation did, and not the call (AIP-233).
	if none := (*authz.Error)(nil); errors.As(err, &none) && none.Code == codes.Aborted {
		err = s.keep(ctx, admission.Caller, func(t *tx) error { return s.finish(ctx, t, operation, none, none.Failed) })
	}
	if err != nil {
		return nil, err
	}
	return operation, nil
}

// lend has the effect for one book, or says why it cannot be lent.
func (s *Service) lend(ctx context.Context, t *tx, name string) (*pb.Book, error) {
	book, err := t.mustBook(ctx, name)
	if err != nil {
		return nil, err
	}
	if book.GetLending() == pb.Book_REFERENCE_ONLY {
		return nil, fail(ctx, codes.FailedPrecondition)
	}
	at := placeOf(name)
	if err := t.audit(ctx, "lend", at); err != nil {
		return nil, err
	}
	result, err := t.ExecContext(ctx, "INSERT INTO loans (branch, shelf, id, borrower) VALUES (?, ?, ?, ?) ON CONFLICT DO NOTHING",
		at.branch, at.shelf, at.id, t.caller.Subject)
	if err != nil {
		return nil, err
	}
	added, err := result.RowsAffected()
	if err == nil && added == 0 {
		err = fail(ctx, codes.FailedPrecondition)
	}
	return book, err
}

// finish completes an operation and stores it with a request to lend the same
// books again, by which it is decided later who may still look at it.
func (s *Service) finish(ctx context.Context, t *tx, operation *longrunningpb.Operation, result any, failed map[int]*authz.Error) error {
	metadata := &pb.LendBooksMetadata{}
	for i, err := range failed {
		if metadata.FailedRequests == nil {
			metadata.FailedRequests = map[int32]*rpcstatus.Status{}
		}
		metadata.FailedRequests[int32(i)] = err.GRPCStatus().Proto()
	}
	var errs [4]error
	operation.Metadata, errs[0] = anypb.New(metadata)
	again := &pb.LendBooksRequest{}
	switch result := result.(type) {
	case *authz.Error:
		operation.Result = &longrunningpb.Operation_Error{Error: result.GRPCStatus().Proto()}
	case *pb.LendBooksResponse:
		for _, book := range result.GetBooks() {
			again.Names = append(again.Names, book.GetName())
		}
		response, err := anypb.New(result)
		operation.Result, errs[1] = &longrunningpb.Operation_Response{Response: response}, err
	}
	began, err := proto.Marshal(again)
	errs[2] = err
	ended, err := proto.Marshal(operation)
	errs[3] = err
	if err := errors.Join(errs[:]...); err != nil {
		return err
	}
	_, err = t.ExecContext(ctx, "INSERT INTO operations (id, creator, request, operation) VALUES (?, ?, ?, ?)",
		strings.TrimPrefix(operation.GetName(), "operations/"), t.caller.Subject, began, ended)
	return err
}

// keep stores something after the transaction of the call itself has failed.
func (s *Service) keep(ctx context.Context, caller *authz.Caller, do func(*tx) error) error {
	t, err := s.begin(ctx, caller, false)
	if err != nil {
		return err
	}
	defer t.Rollback()
	if err := do(t); err != nil {
		return err
	}
	return t.Commit()
}

// stored is an operation with what [Service.finish] stored beside it.
type stored struct {
	operation *longrunningpb.Operation
	again     *pb.LendBooksRequest
	creator   string
}

// storedOperation returns nil if there is none of this name.
func (s *Service) storedOperation(ctx context.Context, name string) (*stored, error) {
	id, ok := strings.CutPrefix(name, "operations/")
	if !ok {
		return nil, nil
	}
	var began, ended []byte
	o := &stored{operation: &longrunningpb.Operation{}, again: &pb.LendBooksRequest{}}
	err := s.db.QueryRowContext(ctx, "SELECT creator, request, operation FROM operations WHERE id = ?", id).Scan(&o.creator, &began, &ended)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, nil
	}
	return o, errors.Join(err, proto.Unmarshal(began, o.again), proto.Unmarshal(ended, o.operation))
}

// operationCreator lets the creator of an operation see and cancel it, for as
// long as it has the right to lend the books in it.
func (s *Service) operationCreator(ctx context.Context, engine *authz.Engine, caller *authz.Caller, _ string, request proto.Message) error {
	named, ok := request.(interface{ GetName() string })
	if !ok {
		return engine.Deny("", "")
	}
	denial := engine.Deny("", named.GetName())
	o, err := s.storedOperation(ctx, named.GetName())
	if err != nil {
		return err
	}
	if o == nil || o.creator != caller.Subject {
		return denial
	}
	if len(o.again.GetNames()) == 0 {
		// It tells nothing but why the creator was refused.
		return nil
	}
	call, err := engine.Authorize(ctx, caller, service+"LendBooks", o.again)
	if err == nil {
		var t *tx
		if t, err = s.begin(ctx, caller, true); err != nil {
			return err
		}
		defer t.Rollback()
		err = call.Settle(ctx, t)
	}
	var refusal *authz.Error
	if errors.As(err, &refusal) && refusal.Code == codes.NotFound {
		// It has the right, and a book is gone by now.
		return nil
	}
	if err != nil {
		return denial
	}
	return nil
}

// GetOperation implements [longrunningpb.OperationsServer].
func (s *Service) GetOperation(ctx context.Context, request *longrunningpb.GetOperationRequest) (*longrunningpb.Operation, error) {
	o, err := s.storedOperation(ctx, request.GetName())
	if err != nil {
		return nil, err
	}
	if o == nil {
		return nil, fail(ctx, codes.NotFound)
	}
	return o.operation, nil
}

// CancelOperation implements [longrunningpb.OperationsServer]. Every operation
// is done before its name is known, so there is nothing left to cancel.
func (s *Service) CancelOperation(context.Context, *longrunningpb.CancelOperationRequest) (*emptypb.Empty, error) {
	return &emptypb.Empty{}, nil
}
