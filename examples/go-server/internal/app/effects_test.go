package app

import (
	"context"
	"fmt"
	"net/http"
	"strings"
	"testing"
	"time"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"github.com/golang-jwt/jwt/v5"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/encoding"
	"google.golang.org/grpc/mem"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/fieldmaskpb"

	"example.com/authz/authzv1"
	pb "example.com/library/internal/gen/library/v1"
)

// title returns the title that a book has, seen by somebody who sees them all.
func (r *running) title(name string) string {
	r.Helper()
	book, err := pb.NewLibraryServiceClient(r.conn).GetBook(r.as("ben"), &pb.GetBookRequest{Name: name})
	if status.Code(err) == codes.NotFound {
		return ""
	}
	if err != nil {
		r.Fatal(err)
	}
	return book.GetTitle()
}

func TestChanges(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	ada := r.as("ada")
	created, err := client.CreateBook(ada, &pb.CreateBookRequest{Parent: fiction, BookId: "it", Book: &pb.Book{Name: "ignored", Title: "It", Labels: map[string]string{"a": "1", "b": "2"}}})
	if err != nil || created.GetName() != fiction+"/books/it" || created.GetCreateTime().AsTime().Before(time.Now().Add(-time.Minute)) {
		t.Fatal(created, err)
	}
	generated, err := client.CreateBook(ada, &pb.CreateBookRequest{Parent: fiction, Book: &pb.Book{Title: "Dune"}})
	if err != nil || r.title(generated.GetName()) != "Dune" {
		t.Fatal(generated, err)
	}
	if _, err := client.CreateBook(ada, &pb.CreateBookRequest{Parent: fiction, BookId: "tried", Book: &pb.Book{Title: "Tried"}, ValidateOnly: true}); err != nil || r.title(fiction+"/books/tried") != "" {
		t.Error("only validated:", err, r.title(fiction+"/books/tried"))
	}
	updated, err := client.UpdateBook(ada, &pb.UpdateBookRequest{
		Book:       &pb.Book{Name: created.GetName(), Title: "It again", Author: "not in the mask", Labels: map[string]string{"a": "3"}},
		UpdateMask: &fieldmaskpb.FieldMask{Paths: []string{"title", "labels.a", "labels.b", "create_time"}},
	})
	if err != nil || updated.GetTitle() != "It again" || updated.GetAuthor() != "" || len(updated.GetLabels()) != 1 || updated.GetLabels()["a"] != "3" ||
		!proto.Equal(updated.GetCreateTime(), created.GetCreateTime()) {
		t.Error(updated, err)
	}
	upserted, err := client.UpdateBook(ada, &pb.UpdateBookRequest{Book: &pb.Book{Name: rare + "/books/new", Title: "New"}, AllowMissing: true})
	if err != nil || r.title(rare+"/books/new") != "New" {
		t.Error(upserted, err)
	}
	if _, err := client.MoveBook(ada, &pb.MoveBookRequest{Name: created.GetName(), DestinationParent: rare}); err != nil ||
		r.title(created.GetName()) != "" || r.title(rare+"/books/it") != "It again" {
		t.Error("moved:", err)
	}
	// All of a batch or nothing.
	batch := &pb.BatchUpdateBooksRequest{Requests: []*pb.UpdateBookRequest{
		{Book: &pb.Book{Name: fiction + "/books/emma", Title: "changed"}},
		{Book: &pb.Book{Name: fiction + "/books/none", Title: "changed"}},
	}}
	if _, err := client.BatchUpdateBooks(ada, batch); failureOf(t, err) != missing || r.title(fiction+"/books/emma") != "Emma" {
		t.Error("a batch with a missing book:", err, r.title(fiction+"/books/emma"))
	}
	batch.Requests[1].AllowMissing = true
	if _, err := client.BatchUpdateBooks(ada, batch); err != nil || r.title(fiction+"/books/emma") != "changed" || r.title(fiction+"/books/none") != "changed" {
		t.Error("a batch:", err)
	}
	if _, err := client.DeleteBook(ada, &pb.DeleteBookRequest{Name: fiction + "/books/none"}); err != nil || r.title(fiction+"/books/none") != "" {
		t.Error("deleted:", err)
	}
}

// A token of a page names only a book that the caller was given.
func TestPages(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	seen := []string{}
	request := &pb.SearchBooksRequest{Parent: "branches/north/shelves/-", PageSize: 1}
	for {
		page, err := client.SearchBooks(r.as("cleo"), request)
		if err != nil || page.GetTotalSize() != 3 || len(page.GetBooks()) != 1 {
			t.Fatal(page, err)
		}
		seen = append(seen, page.GetBooks()[0].GetTitle())
		if request.PageToken = page.GetNextPageToken(); request.PageToken == "" {
			break
		}
		other := proto.CloneOf(request)
		other.Query = "e"
		if _, err := client.SearchBooks(r.as("cleo"), other); failureOf(t, err) != invalid {
			t.Error("a token for another query:", err)
		}
	}
	if got := strings.Join(seen, ", "); got != "Emma, Ulysses, First Folio" {
		t.Error(got)
	}
}

func TestLending(t *testing.T) {
	r := start(t)
	client, operations := pb.NewLibraryServiceClient(r.conn), longrunningpb.NewOperationsClient(r.conn)
	ada := r.as("ada")
	names := []string{fiction + "/books/emma", rare + "/books/folio", south + "/books/emma", fiction + "/books/none"}
	operation, err := client.LendBooks(ada, &pb.LendBooksRequest{Names: names, ReturnPartialSuccess: true})
	if err != nil {
		t.Fatal(err)
	}
	outcome := func(operation *longrunningpb.Operation) (lent []string, failed map[int32]failure) {
		response, metadata := &pb.LendBooksResponse{}, &pb.LendBooksMetadata{}
		if operation.GetResponse() != nil {
			if err := operation.GetResponse().UnmarshalTo(response); err != nil {
				t.Fatal(err)
			}
		}
		if err := operation.GetMetadata().UnmarshalTo(metadata); err != nil {
			t.Fatal(err)
		}
		for _, book := range response.GetBooks() {
			lent = append(lent, book.GetName())
		}
		failed = map[int32]failure{}
		for i, one := range metadata.GetFailedRequests() {
			failed[i] = failureOf(t, status.FromProto(one).Err())
		}
		return lent, failed
	}
	precondition := failure{codes.FailedPrecondition, "Failed precondition.", "FAILED_PRECONDITION", "library.example", "", ""}
	lent, failed := outcome(operation)
	if len(lent) != 1 || lent[0] != names[0] || len(failed) != 3 || failed[1] != precondition || failed[2] != denied("books.lend", names[2]) || failed[3] != missing {
		t.Errorf("a partial batch: got %v, %+v", lent, failed)
	}
	// Only who began it can look at it, and only while it still could begin it.
	if got, err := operations.GetOperation(ada, &longrunningpb.GetOperationRequest{Name: operation.GetName()}); err != nil || !proto.Equal(got, operation) {
		t.Error(got, err)
	}
	if got := r.http(http.MethodGet, "/v1/"+operation.GetName(), "session-ada", ""); got.status != http.StatusOK || !strings.Contains(got.body, operation.GetName()) {
		t.Error("by HTTP:", got.body)
	}
	_, err = operations.GetOperation(r.as("ben"), &longrunningpb.GetOperationRequest{Name: operation.GetName()})
	if got := failureOf(t, err); got != denied("", operation.GetName()) {
		t.Errorf("by another: got %+v", got)
	}
	// Without partial results nothing is lent.
	_, err = client.LendBooks(ada, &pb.LendBooksRequest{Names: []string{fiction + "/books/ulysses", rare + "/books/folio"}})
	if got := failureOf(t, err); got != precondition {
		t.Errorf("an atomic batch: got %+v", got)
	}
	none, err := client.LendBooks(ada, &pb.LendBooksRequest{Names: names[:3], ReturnPartialSuccess: true})
	if err != nil {
		t.Fatal(err)
	}
	if _, failed := outcome(none); len(failed) != 3 || none.GetError().GetCode() != int32(codes.Aborted) ||
		none.GetError().GetMessage() != "None of the requests succeeded, refer to the LendBooksMetadata.failed_requests for individual error details" {
		t.Error("no success:", none)
	}
	if _, err := client.LendBooks(ada, &pb.LendBooksRequest{Names: []string{fiction + "/books/ulysses"}}); err != nil {
		t.Error("the book that the atomic batch did not lend:", err)
	}
	r.signIn("session-ada", `{"kind": "signed", "subject": "ada", "session": "1", "secondFactor": true, "memberships": [{"branch": "north", "role": "manager", "plan": "basic"}]}`)
	_, err = operations.GetOperation(ada, &longrunningpb.GetOperationRequest{Name: operation.GetName()})
	if got := failureOf(t, err); got != denied("", operation.GetName()) {
		t.Errorf("in a branch that no longer lends: got %+v", got)
	}
}

// What an agent does is on record, and it does nothing that is not.
func TestAudit(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	recorded := func() string {
		t.Helper()
		var all string
		query := "SELECT coalesce(group_concat(agent || ' for ' || subject || ': ' || action || ' ' || resource, '; ' ORDER BY id), '') FROM audit"
		if err := r.config.DB.QueryRowContext(t.Context(), query).Scan(&all); err != nil {
			t.Fatal(err)
		}
		return all
	}
	agent := withToken(t.Context(), r.delegated(func(claims jwt.MapClaims) { claims["scope"] = "books.write" }))
	change := func(name, title string) *pb.UpdateBookRequest {
		return &pb.UpdateBookRequest{Book: &pb.Book{Name: fiction + "/books/" + name, Title: title}}
	}
	if _, err := client.UpdateBook(r.as("ada"), change("emma", "by herself")); err != nil || recorded() != "" {
		t.Errorf("without an agent: got %q and %v", recorded(), err)
	}
	tried := change("emma", "tried")
	tried.ValidateOnly = true
	if _, err := client.UpdateBook(agent, tried); err != nil || recorded() != "" {
		t.Errorf("only validated: got %q and %v", recorded(), err)
	}
	batch := &pb.BatchUpdateBooksRequest{Requests: []*pb.UpdateBookRequest{change("emma", "lost"), change("none", "lost")}}
	if _, err := client.BatchUpdateBooks(agent, batch); failureOf(t, err) != missing || recorded() != "" {
		t.Errorf("a batch that fails: got %q and %v", recorded(), err)
	}
	want := "helper for ada: write " + fiction + "/books/emma"
	if _, err := client.UpdateBook(agent, change("emma", "by a helper")); err != nil || recorded() != want {
		t.Errorf("got %q and %v, want %q", recorded(), err, want)
	}
	if _, err := r.config.DB.ExecContext(t.Context(), "DROP TABLE audit"); err != nil {
		t.Fatal(err)
	}
	if _, err := client.UpdateBook(agent, change("emma", "off the record")); status.Code(err) != codes.Internal || r.title(fiction+"/books/emma") != "by a helper" {
		t.Errorf("without a record: got %v and the title %q", err, r.title(fiction+"/books/emma"))
	}
}

// What somebody may do follows from what is true of them at that moment, and the
// permission contexts say the same as the calls.
func TestFactsThatChange(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	// Whoever may lend or delete a book that is not there is told so.
	name, none := fiction+"/books/emma", fiction+"/books/none"
	seen := map[string]string{}
	for _, c := range []struct {
		about, token, memberships    string
		secondFactor                 bool
		get, lend, deletion, context failure
	}{
		{"a manager", "session-ada", `{"branch": "north", "role": "manager", "plan": "full"}`, true, failure{}, missing, missing, failure{}},
		{"in a branch that does not lend", "session-ada", `{"branch": "north", "role": "manager", "plan": "basic"}`, true, failure{}, denied("books.lend", ""), missing, failure{}},
		{"without a second factor", "session-ada", `{"branch": "north", "role": "manager", "plan": "full"}`, false, failure{}, missing, denied("books.delete", none), failure{}},
		{"a member", "session-ada", `{"branch": "north", "role": "member", "plan": "full"}`, true, failure{}, denied("books.lend", ""), denied("books.delete", none), failure{}},
		{"of another branch", "session-ada", `{"branch": "south", "role": "manager", "plan": "full"}`, true, denied("books.get", name), denied("books.lend", ""), denied("books.delete", none), failure{}},
		{"in a branch with a plan that is not known", "session-ada", `{"branch": "north", "role": "manager", "plan": "gold"}`, true, fault, fault, fault, fault},
	} {
		r.signIn(c.token, fmt.Sprintf(`{"kind": "signed", "subject": "ada", "session": "1", "secondFactor": %t, "memberships": [%s]}`, c.secondFactor, c.memberships))
		_, err := client.GetBook(r.as("ada"), &pb.GetBookRequest{Name: name})
		if got := failureOf(t, err); got != c.get {
			t.Errorf("%s, a get: got %+v", c.about, got)
		}
		_, err = client.LendBooks(r.as("ada"), &pb.LendBooksRequest{Names: []string{none}})
		if got := failureOf(t, err); got != c.lend {
			t.Errorf("%s, a loan: got %+v", c.about, got)
		}
		_, err = client.DeleteBook(r.as("ada"), &pb.DeleteBookRequest{Name: none})
		if got := failureOf(t, err); got != c.deletion {
			t.Errorf("%s, a deletion: got %+v", c.about, got)
		}
		response, err := authzv1.NewPermissionContextServiceClient(r.conn).QueryPermissionContexts(r.as("ada"), &authzv1.QueryPermissionContextsRequest{
			Service: "library.example", Anchors: []*authzv1.Anchor{{Target: &authzv1.Anchor_Resource{Resource: fiction}}},
			MaxProfile: authzv1.Profile_PROFILE_SCOPED_CLAIMS,
		})
		if got := failureOf(t, err); got != c.context {
			t.Errorf("%s, the context: got %+v", c.about, got)
		}
		if err != nil {
			continue
		}
		// Here each claim is for the whole shelf.
		allowed := map[string]bool{}
		for _, claim := range response.GetContexts()[0].GetClaims() {
			for _, set := range response.GetKeySets() {
				for _, key := range set.GetKeys() {
					allowed[key] = allowed[key] || set.GetId() == claim.GetKeySet() && claim.GetKind() == authzv1.Claim_ALLOW
				}
			}
		}
		for permission, refused := range map[string]failure{"books.get": c.get, "books.lend": c.lend, "books.delete": c.deletion} {
			if allowed[permission] != (refused.Code != codes.PermissionDenied) {
				t.Errorf("%s: the context says %t about %s", c.about, allowed[permission], permission)
			}
		}
		// A client has to notice that what it was told is out of date.
		if before, known := seen[response.GetSubjectContextId()]; known {
			t.Errorf("%s: the context is the same as for %s", c.about, before)
		}
		seen[response.GetSubjectContextId()] = c.about
	}
	r.provider.SignOut("session-ada")
	if _, err := client.GetBook(r.as("ada"), &pb.GetBookRequest{Name: name}); failureOf(t, err) != unauthenticated {
		t.Errorf("signed out: got %v", err)
	}
}

// Bindings that are not valid change nothing.
func TestBindingsThatCannotWork(t *testing.T) {
	r := start(t)
	for about, document := range map[string]string{
		"no such role":      `{"teams":[{"team":"inspectors","role":"owner","scope":""}]}`,
		"nothing":           `null`,
		"no scope":          `{"teams":[{"team":"inspectors","role":"reader"}]}`,
		"an empty scope":    `{"teams":[{"team":"inspectors","role":"reader","scope":null}]}`,
		"a scope twice":     `{"teams":[{"team":"inspectors","role":"reader","scope":"branches/south","scope":""}]}`,
		"a broken scope":    `{"teams":[{"team":"inspectors","role":"reader","scope":"branches//x"}]}`,
		"a pattern":         `{"teams":[{"team":"inspectors","role":"reader","scope":"branches/-"}]}`,
		"no team":           `{"teams":[{"role":"reader","scope":""}]}`,
		"above every plan":  `{"teams":[{"team":"inspectors","role":"librarian","scope":""}]}`,
		"an unknown field":  `{"teams":[{"team":"inspectors","role":"reader","scope":"","except":"branches/south"}]}`,
		"nothing readable":  `{"teams":`,
		"two in one":        `{"teams":[]}{"teams":[]}`,
		"one of two is bad": `{"teams":[{"team":"inspectors","role":"reader","scope":""},{"team":"inspectors","role":"owner","scope":""}]}`,
	} {
		if err := r.Publish(t.Context(), []byte(document)); err == nil {
			t.Error(about, "was accepted")
		}
	}
	if r.title(fiction+"/books/emma") != "Emma" {
		t.Error("the bindings before are not in force")
	}
}

func TestNoBindingsYet(t *testing.T) {
	r := prepare(t)
	if got := r.http(http.MethodGet, "/v1/"+fiction+"/books/emma", "session-ada", ""); got.failure(t) != unavailable {
		t.Errorf("got %d %s", got.status, got.body)
	}
}

// raw sends bytes as they are.
type raw struct{ encoding.CodecV2 }

func (r raw) Marshal(message any) (mem.BufferSlice, error) {
	if bytes, ok := message.(*[]byte); ok {
		return mem.BufferSlice{mem.SliceBuffer(*bytes)}, nil
	}
	return r.CodecV2.Marshal(message)
}

// An unreadable message names nothing that a permission could be for (§4.3).
func TestMalformedMessages(t *testing.T) {
	r := start(t)
	name := protowire.AppendString(protowire.AppendTag(nil, 1, protowire.BytesType), fiction+"/books/emma")
	watch := grpc.StreamDesc{ServerStreams: true}
	for about, rest := range map[string][]byte{
		"a field that ends too early": {0x12, 0x05, 'a'},
		"a tag that ends too early":   {0x80},
		"text that is not UTF-8":      {0x0a, 0x01, 0xff},
	} {
		request := append(append([]byte{}, name...), rest...)
		for _, subject := range []string{"ben", "dan"} {
			want := denied("books.get", "")
			err := r.conn.Invoke(r.as(subject), "/"+service+"GetBook", &request, &pb.Book{}, grpc.ForceCodecV2(raw{encoding.GetCodecV2("proto")}))
			if got := failureOf(t, err); got != want {
				t.Errorf("%s, by %s: got %+v, want %+v", about, subject, got, want)
			}
			stream, err := r.conn.NewStream(r.as(subject), &watch, "/"+service+"WatchBook", grpc.ForceCodecV2(raw{encoding.GetCodecV2("proto")}))
			if err != nil {
				t.Fatal(err)
			}
			if err := stream.SendMsg(&request); err != nil {
				t.Fatal(err)
			}
			if got := failureOf(t, stream.RecvMsg(&pb.Book{})); got != want {
				t.Errorf("%s in a stream, by %s: got %+v, want %+v", about, subject, got, want)
			}
		}
	}
}

func TestContexts(t *testing.T) {
	r := start(t)
	request := &authzv1.QueryPermissionContextsRequest{Service: "library.example", Anchors: []*authzv1.Anchor{{Target: &authzv1.Anchor_ServiceRoot{ServiceRoot: &authzv1.ServiceRoot{}}}}, MaxProfile: authzv1.Profile_PROFILE_SCOPED_CLAIMS}
	response, err := authzv1.NewPermissionContextServiceClient(r.conn).QueryPermissionContexts(r.as("cleo"), request)
	if err != nil || len(response.GetContexts()) != 1 {
		t.Fatal(response, err)
	}
	if got := response.GetExpireTime().AsTime(); got.After(time.Now().Add(6 * time.Minute)) {
		t.Error("it can be kept until", got)
	}
	_, err = authzv1.NewPermissionContextServiceClient(r.conn).QueryPermissionContexts(t.Context(), request)
	if got := failureOf(t, err); got != unauthenticated {
		t.Errorf("for nobody: got %+v", got)
	}
}

// contexts asks what a caller may do anywhere.
func (r *running) contexts(ctx context.Context, floor string) (*authzv1.QueryPermissionContextsResponse, error) {
	return authzv1.NewPermissionContextServiceClient(r.conn).QueryPermissionContexts(ctx, &authzv1.QueryPermissionContextsRequest{
		Service: "library.example", Anchors: []*authzv1.Anchor{{Target: &authzv1.Anchor_ServiceRoot{ServiceRoot: &authzv1.ServiceRoot{}}}},
		MaxProfile: authzv1.Profile_PROFILE_SCOPED_CLAIMS, MinSnapshotToken: floor,
	})
}

func (r *running) token(subject string) string {
	r.Helper()
	response, err := r.contexts(r.as(subject), "")
	if err != nil {
		r.Fatal(err)
	}
	return response.GetSnapshotToken()
}

// A token stands for one state of the bindings. It is the same for every caller,
// and a state that comes back is a new one (§3.6, §3.8).
func TestRevisions(t *testing.T) {
	r := start(t)
	before, without := string(readPeople(t).Bindings), `{"teams":[]}`
	first := r.token("ada")
	if other := r.token("dan"); other != first {
		t.Errorf("%q for one caller and %q for another", first, other)
	}
	r.publish(before)
	if again := r.token("ada"); again != first {
		t.Errorf("the same bindings: %q became %q", first, again)
	}
	r.publish(without)
	second := r.token("dan")
	r.publish(before)
	third := r.token("ada")
	if second == first || third == second || third == first {
		t.Errorf("three states: %q, %q and %q", first, second, third)
	}

	// Another server with the same database counts on.
	other := serve(t, r.config)
	other.publish(without)
	fourth := other.token("ada")

	// The first server is now behind, and says so to who has seen the other.
	for about, want := range map[string]struct {
		floor string
		err   failure
	}{
		"an older state":        {first, failure{}},
		"its own state":         {third, failure{}},
		"a newer state":         {fourth, unavailable},
		"another store":         {"v1:other:9:9", failure{}},
		"nothing of its kind":   {"yesterday", invalid},
		"a number written long": {third + "0000000000000000000", invalid},
	} {
		_, err := r.contexts(r.as("ada"), want.floor)
		if got := failureOf(t, err); got != want.err {
			t.Errorf("after %s: got %+v, want %+v", about, got, want.err)
		}
	}
	// A superseded epoch is behind, whatever its number.
	parts := strings.Split(third, ":")
	if _, err := r.contexts(r.as("ada"), "v1:"+parts[1]+":2:0"); failureOf(t, err) != unavailable {
		t.Errorf("after a later epoch: got %v", err)
	}
}
