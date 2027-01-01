package library

import (
	"context"
	"crypto/rand"
	"errors"
	"strings"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/known/emptypb"
	"google.golang.org/protobuf/types/known/timestamppb"

	"example.com/authz"
	"example.com/authz/gate"
	pb "example.com/library/internal/gen/library/v1"
)

// GetBook implements [pb.LibraryServiceServer].
func (s *Service) GetBook(ctx context.Context, request *pb.GetBookRequest) (*pb.Book, error) {
	var book *pb.Book
	err := s.read(ctx, func(t *tx) (err error) {
		book, err = t.mustBook(ctx, request.GetName())
		return err
	})
	return book, err
}

// mustBook returns a book that the caller may know of.
func (t *tx) mustBook(ctx context.Context, name string) (*pb.Book, error) {
	book, err := t.book(ctx, placeOf(name))
	if err == nil && book == nil {
		err = fail(ctx, codes.NotFound)
	}
	return book, err
}

// ListBooks implements [pb.LibraryServiceServer].
func (s *Service) ListBooks(ctx context.Context, request *pb.ListBooksRequest) (*pb.ListBooksResponse, error) {
	response := &pb.ListBooksResponse{}
	err := s.read(ctx, func(t *tx) error {
		at := placeOf(request.GetParent())
		if err := t.mustShelf(ctx, at); err != nil {
			return err
		}
		p, err := pageOf(request.GetPageSize(), request.GetPageToken(), "ListBooks", request.GetParent())
		if err != nil {
			return fail(ctx, codes.InvalidArgument)
		}
		var books []*pb.Book
		err = t.shelved(ctx, at, p.after, func(book *pb.Book) bool {
			books = append(books, book)
			return len(books) <= p.size
		})
		response.Books, response.NextPageToken = p.cut(books)
		return err
	})
	return response, err
}

// mustShelf fails if a shelf is not there. "-" stands for any there are.
func (t *tx) mustShelf(ctx context.Context, at place) error {
	if at.shelf == "-" {
		return nil
	}
	found, err := t.hasShelf(ctx, at)
	if err == nil && !found {
		err = fail(ctx, codes.NotFound)
	}
	return err
}

// SearchBooks implements [pb.LibraryServiceServer]. What the caller cannot get
// is left out before anything is counted or cut into pages.
func (s *Service) SearchBooks(ctx context.Context, request *pb.SearchBooksRequest) (*pb.SearchBooksResponse, error) {
	response := &pb.SearchBooksResponse{}
	err := s.read(ctx, func(t *tx) error {
		at := placeOf(request.GetParent())
		if err := t.mustShelf(ctx, at); err != nil {
			return err
		}
		p, err := pageOf(request.GetPageSize(), request.GetPageToken(), "SearchBooks", request.GetParent(), request.GetQuery())
		if err != nil {
			return fail(ctx, codes.InvalidArgument)
		}
		call := gate.Admitted(ctx).Call
		query := strings.ToLower(request.GetQuery())
		var books []*pb.Book
		err = t.shelved(ctx, at, place{}, func(book *pb.Book) bool {
			if !strings.Contains(strings.ToLower(book.GetTitle()), query) || !call.Shows(t.row(book)) {
				return true
			}
			response.TotalSize++
			if is := placeOf(book.GetName()); len(books) <= p.size && p.isAfter(is) {
				books = append(books, book)
			}
			return true
		})
		response.Books, response.NextPageToken = p.cut(books)
		return err
	})
	return response, err
}

// CreateBook implements [pb.LibraryServiceServer].
func (s *Service) CreateBook(ctx context.Context, request *pb.CreateBookRequest) (*pb.Book, error) {
	var created *pb.Book
	err := s.write(ctx, func(t *tx) (changed []string, err error) {
		t.dry = request.GetValidateOnly()
		created, err = s.create(ctx, t, gate.Admitted(ctx).Call, request)
		return []string{created.GetName()}, err
	})
	return created, err
}

// create has the effect of a CreateBook that was admitted.
func (s *Service) create(ctx context.Context, t *tx, call *authz.Call, request *pb.CreateBookRequest) (*pb.Book, error) {
	at := placeOf(request.GetParent())
	at.id = request.GetBookId()
	if at.id == "" {
		at.id = strings.ToLower(rand.Text())
	}
	if _, err := authz.ParseName(at.name()); err != nil || strings.Contains(at.id, "/") || request.GetBook() == nil {
		return nil, fail(ctx, codes.InvalidArgument)
	}
	if err := t.mustShelf(ctx, at); err != nil {
		return nil, err
	}
	existing, err := t.book(ctx, at)
	switch {
	case err != nil:
		return nil, err
	case existing != nil:
		return nil, call.Taken(ctx, t.row(existing))
	}
	created := s.newBook(at)
	if err := merge(created, request.GetBook(), nil); err != nil {
		return nil, err
	}
	return created, t.write(ctx, created)
}

func (s *Service) newBook(at place) *pb.Book {
	return &pb.Book{Name: at.name(), CreateTime: timestamppb.New(time.Now().Truncate(time.Microsecond))}
}

// UpdateBook implements [pb.LibraryServiceServer].
func (s *Service) UpdateBook(ctx context.Context, request *pb.UpdateBookRequest) (*pb.Book, error) {
	var updated *pb.Book
	err := s.write(ctx, func(t *tx) (changed []string, err error) {
		t.dry = request.GetValidateOnly()
		updated, err = s.update(ctx, t, request)
		return []string{updated.GetName()}, err
	})
	return updated, err
}

func (s *Service) update(ctx context.Context, t *tx, request *pb.UpdateBookRequest) (*pb.Book, error) {
	at := placeOf(request.GetBook().GetName())
	book, err := t.book(ctx, at)
	switch {
	case err != nil:
		return nil, err
	case book == nil && !request.GetAllowMissing():
		return nil, fail(ctx, codes.NotFound)
	case book == nil:
		if err := t.mustShelf(ctx, at); err != nil {
			return nil, err
		}
		book = s.newBook(at)
	}
	if err := merge(book, request.GetBook(), request.GetUpdateMask().GetPaths()); err != nil {
		return nil, fail(ctx, codes.InvalidArgument)
	}
	return book, t.write(ctx, book)
}

// BatchUpdateBooks implements [pb.LibraryServiceServer].
func (s *Service) BatchUpdateBooks(ctx context.Context, request *pb.BatchUpdateBooksRequest) (*pb.BatchUpdateBooksResponse, error) {
	response := &pb.BatchUpdateBooksResponse{}
	err := s.write(ctx, func(t *tx) (changed []string, err error) {
		for _, one := range request.GetRequests() {
			if one.GetValidateOnly() {
				// Only the batch as a whole could be tried out.
				return nil, fail(ctx, codes.InvalidArgument)
			}
			book, err := s.update(ctx, t, one)
			if err != nil {
				return nil, err
			}
			response.Books = append(response.Books, book)
			changed = append(changed, book.GetName())
		}
		return changed, nil
	})
	return response, err
}

// DeleteBook implements [pb.LibraryServiceServer].
func (s *Service) DeleteBook(ctx context.Context, request *pb.DeleteBookRequest) (*emptypb.Empty, error) {
	err := s.write(ctx, func(t *tx) (changed []string, err error) {
		at := placeOf(request.GetName())
		if err := t.audit(ctx, "delete", at); err != nil {
			return nil, err
		}
		result, err := t.ExecContext(ctx, "DELETE FROM books WHERE branch = ? AND shelf = ? AND id = ?", at.branch, at.shelf, at.id)
		if err != nil {
			return nil, err
		}
		deleted, err := result.RowsAffected()
		if err == nil && deleted == 0 && !request.GetAllowMissing() {
			err = fail(ctx, codes.NotFound)
		}
		return []string{request.GetName()}, err
	})
	return &emptypb.Empty{}, err
}

// BatchGetBooks implements [pb.LibraryServiceServer].
func (s *Service) BatchGetBooks(ctx context.Context, request *pb.BatchGetBooksRequest) (*pb.BatchGetBooksResponse, error) {
	response := &pb.BatchGetBooksResponse{}
	err := s.read(ctx, func(t *tx) error {
		for _, name := range request.GetNames() {
			book, err := t.mustBook(ctx, name)
			if err != nil {
				return err
			}
			response.Books = append(response.Books, book)
		}
		return nil
	})
	return response, err
}

// MoveBook implements [pb.LibraryServiceServer].
func (s *Service) MoveBook(ctx context.Context, request *pb.MoveBookRequest) (*pb.Book, error) {
	var moved *pb.Book
	err := s.write(ctx, func(t *tx) (changed []string, err error) {
		from, to := placeOf(request.GetName()), placeOf(request.GetDestinationParent())
		to.id = from.id
		if _, err := t.mustBook(ctx, from.name()); err != nil {
			return nil, err
		}
		if err := t.mustShelf(ctx, to); err != nil {
			return nil, err
		}
		existing, err := t.book(ctx, to)
		switch {
		case err != nil:
			return nil, err
		case existing != nil:
			return nil, gate.Admitted(ctx).Call.Taken(ctx, t.row(existing))
		}
		if err := errors.Join(t.audit(ctx, "move", from), t.audit(ctx, "write", to)); err != nil {
			return nil, err
		}
		if _, err := t.ExecContext(ctx, "UPDATE books SET branch = ?, shelf = ? WHERE branch = ? AND shelf = ? AND id = ?",
			to.branch, to.shelf, from.branch, from.shelf, from.id); err != nil {
			return nil, err
		}
		moved, err = t.book(ctx, to)
		return []string{from.name(), to.name()}, err
	})
	return moved, err
}

// WatchBook implements [pb.LibraryServiceServer]. The gate decided about the
// start of the stream. The call is decided again before each later message, so
// whatever takes the right away ends the stream.
func (s *Service) WatchBook(request *pb.WatchBookRequest, stream grpc.ServerStreamingServer[pb.Book]) error {
	ctx := stream.Context()
	admission := gate.Admitted(ctx)
	changed, stop := s.changes.watch(request.GetName())
	defer stop()
	var last *pb.Book
	for {
		var book *pb.Book
		err := s.transact(ctx, admission, true, func(t *tx) (err error) {
			book, err = t.mustBook(ctx, request.GetName())
			return err
		})
		if err != nil {
			return err
		}
		if !proto.Equal(book, last) {
			if err := stream.Send(book); err != nil {
				return err
			}
		}
		last = book
		if admission, err = admission.Wait(ctx, changed); err != nil {
			return err
		}
	}
}

var errMask = errors.New("the mask names no field that can be written so")

// merge writes the fields of a request to a book. A nil mask stands for the
// fields that have a value, and "*" for all of them (AIP-134).
func merge(into, from *pb.Book, mask []string) error {
	if len(mask) == 0 {
		from.ProtoReflect().Range(func(field protoreflect.FieldDescriptor, _ protoreflect.Value) bool {
			copyField(into, from, field)
			return true
		})
		return nil
	}
	fields := into.ProtoReflect().Descriptor().Fields()
	for _, path := range mask {
		if path == "*" {
			for i := range fields.Len() {
				copyField(into, from, fields.Get(i))
			}
			continue
		}
		name, key, nested := strings.Cut(path, ".")
		field := fields.ByTextName(name)
		switch {
		case field == nil, nested && (field.Name() != "labels" || key == ""):
			return errMask
		case !nested:
			copyField(into, from, field)
		default:
			copyLabel(into, from, strings.Trim(key, "`"))
		}
	}
	return nil
}

// copyField leaves alone what a caller cannot write: the name of the book and
// what the service itself records (AIP-203).
func copyField(into, from *pb.Book, field protoreflect.FieldDescriptor) {
	switch field.Name() {
	case "name", "create_time":
		return
	}
	if from.ProtoReflect().Has(field) {
		into.ProtoReflect().Set(field, from.ProtoReflect().Get(field))
	} else {
		into.ProtoReflect().Clear(field)
	}
}

func copyLabel(into, from *pb.Book, key string) {
	value, found := from.GetLabels()[key]
	if !found {
		delete(into.Labels, key)
		return
	}
	if into.Labels == nil {
		into.Labels = map[string]string{}
	}
	into.Labels[key] = value
}
