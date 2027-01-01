package app

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"io"
	"net/http"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/metadata"

	"example.com/library/internal/access"
	"example.com/library/internal/credentials"
	pb "example.com/library/internal/gen/library/v1"
)

// watcher reads what a stream sends, from one port or the other.
type watcher func() (title string, err failure)

func (r *running) watch(subject, name string) watcher {
	r.Helper()
	stream, err := pb.NewLibraryServiceClient(r.conn).WatchBook(r.as(subject), &pb.WatchBookRequest{Name: name})
	if err != nil {
		r.Fatal(err)
	}
	return func() (string, failure) {
		book, err := stream.Recv()
		return book.GetTitle(), failureOf(r.T, err)
	}
}

// watchHTTP also returns the status of the response.
func (r *running) watchHTTP(subject, name string) (watcher, int) {
	r.Helper()
	request, err := http.NewRequestWithContext(r.Context(), http.MethodGet, r.url+"/v1/"+name+":watch", nil)
	if err != nil {
		r.Fatal(err)
	}
	request.Header.Set("Authorization", "Bearer session-"+subject)
	response, err := http.DefaultClient.Do(request)
	if err != nil {
		r.Fatal(err)
	}
	r.Cleanup(func() { response.Body.Close() })
	lines := bufio.NewReader(response.Body)
	return func() (string, failure) {
		line, err := lines.ReadBytes('\n')
		if err != nil && (len(line) == 0 || !errors.Is(err, io.EOF)) {
			r.Fatalf("%q: %v", line, err)
		}
		var chunk struct {
			Result struct{ Title string }
			Error  *struct {
				Message string
				Details []struct {
					Reason, Domain string
					Metadata       map[string]string
				}
				Code codes.Code
			}
		}
		if err := json.Unmarshal(line, &chunk); err != nil {
			r.Fatalf("%q: %v", line, err)
		}
		if e := chunk.Error; e != nil {
			info := e.Details[0]
			return "", failure{e.Code, e.Message, info.Reason, info.Domain, info.Metadata["permission"], info.Metadata["resource"]}
		}
		return chunk.Result.Title, failure{}
	}, response.StatusCode
}

func TestWatching(t *testing.T) {
	r := start(t)
	name := fiction + "/books/emma"
	rename := func(title string) {
		t.Helper()
		if _, err := pb.NewLibraryServiceClient(r.conn).UpdateBook(r.as("ada"), &pb.UpdateBookRequest{Book: &pb.Book{Name: name, Title: title}}); err != nil {
			t.Fatal(err)
		}
	}
	overHTTP, code := r.watchHTTP("ben", name)
	if code != http.StatusOK {
		t.Fatal(code)
	}
	watchers := map[string]watcher{"gRPC": r.watch("ben", name), "HTTP": overHTTP}
	expect := func(title string, want failure) {
		t.Helper()
		for port, next := range watchers {
			if got, err := next(); got != title || err != want {
				t.Fatalf("%s: got %q and %+v, want %q and %+v", port, got, err, title, want)
			}
		}
	}
	expect("Emma", failure{})
	rename("Emma, corrected")
	expect("Emma, corrected", failure{})
	// Nothing is sent for bindings that change nothing here. The next message is
	// the refusal.
	r.publish(`{"teams":[{"team":"inspectors","role":"reader","scope":"branches/north"},{"team":"inspectors","role":"reader","scope":""}]}`)
	r.publish(`{"teams":[]}`)
	expect("", denied("books.get", name))
}

// What is no longer true of a caller is not enforced by what was known when the
// stream began.
func TestWatchingAsFactsChange(t *testing.T) {
	r := start(t)
	name := fiction + "/books/emma"
	member, guest := r.watch("cleo", name), r.watch("dan-in-north", name)
	if _, err := guest(); err != unauthenticated {
		t.Fatal(err)
	}
	if title, err := member(); title != "Emma" {
		t.Fatal(title, err)
	}
	r.signIn("session-cleo", `{"kind": "signed", "subject": "cleo", "session": "5", "teams": ["fiction-desk"]}`)
	if _, err := pb.NewLibraryServiceClient(r.conn).UpdateBook(r.as("ada"), &pb.UpdateBookRequest{Book: &pb.Book{Name: name, Title: "secret"}}); err != nil {
		t.Fatal(err)
	}
	if title, err := member(); title != "" || err != denied("books.get", name) {
		t.Errorf("after the membership ended: got %q and %+v", title, err)
	}
}

func TestWatchingWhatEnds(t *testing.T) {
	r := start(t)
	name := fiction + "/books/emma"
	next := r.watch("ben", name)
	if title, err := next(); title != "Emma" {
		t.Fatal(title, err)
	}
	if _, err := pb.NewLibraryServiceClient(r.conn).DeleteBook(r.as("ada"), &pb.DeleteBookRequest{Name: name}); err != nil {
		t.Fatal(err)
	}
	if _, err := next(); err != missing {
		t.Errorf("a deleted book: got %+v", err)
	}
}

// The credential that opened a stream does not outlive its session.
func TestWatchingAsASessionEnds(t *testing.T) {
	t.Parallel()
	r := start(t)
	end := time.Now().Add(2 * time.Second)
	r.provider.SignIn("session-guest", access.Signed{Expiry: end, Session: "1", Person: access.Person{Subject: "ben", Teams: []string{"inspectors"}}})
	name := fiction + "/books/emma"
	overHTTP, _ := r.watchHTTP("guest", name)
	watchers := map[string]watcher{"gRPC": r.watch("guest", name), "HTTP": overHTTP}
	for port, next := range watchers {
		if title, err := next(); title != "Emma" {
			t.Fatal(port, title, err)
		}
	}
	for port, next := range watchers {
		if _, err := next(); err.Code != codes.Unauthenticated {
			t.Errorf("%s: got %+v", port, err)
		}
	}
	if early := time.Until(end.Truncate(time.Second)); early > 0 {
		t.Error("it ended early, by", early)
	}
}

// A refusal comes instead of the headers, so even they tell nothing (§4.3).
func TestWatchingWithoutPermission(t *testing.T) {
	r := start(t)
	want := denied("books.get", fiction+"/books/emma")
	stream, err := pb.NewLibraryServiceClient(r.conn).WatchBook(r.as("dan"), &pb.WatchBookRequest{Name: fiction + "/books/emma"})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := stream.Recv(); failureOf(t, err) != want {
		t.Errorf("gRPC: got %v", err)
	}
	if header, _ := stream.Header(); header.Len() != 0 {
		t.Errorf("gRPC: got the headers %v", header)
	}
	if got := r.http(http.MethodGet, "/v1/"+fiction+"/books/emma:watch", "session-dan", ""); got.failure(t) != want || got.status != http.StatusForbidden {
		t.Errorf("HTTP: got %d %s", got.status, got.body)
	}
}

// A server that has to stop does not wait for the streams.
func TestStoppingWithStreams(t *testing.T) {
	r := start(t)
	overHTTP, _ := r.watchHTTP("ben", fiction+"/books/emma")
	watchers := []watcher{r.watch("ben", fiction+"/books/emma"), overHTTP}
	for _, next := range watchers {
		if title, err := next(); title != "Emma" {
			t.Fatal(title, err)
		}
	}
	began := time.Now()
	r.stop()
	for _, next := range watchers {
		if _, err := next(); err.Code != codes.Unavailable {
			t.Errorf("got %+v", err)
		}
	}
	if took := time.Since(began); took > 5*time.Second {
		t.Error("it took", took)
	}
}

func TestImports(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	send := func(subject string, requests ...*pb.ImportBooksRequest) (int32, failure) {
		t.Helper()
		stream, err := client.ImportBooks(r.as(subject))
		if err != nil {
			t.Fatal(err)
		}
		for _, request := range requests {
			// The server may have refused before it has read them all.
			if err := stream.Send(request); err != nil && !errors.Is(err, io.EOF) {
				t.Fatal(err)
			}
		}
		response, err := stream.CloseAndRecv()
		return response.GetImportedCount(), failureOf(t, err)
	}
	book := func(shelf, id string) *pb.ImportBooksRequest {
		return &pb.ImportBooksRequest{Parent: shelf, BookId: id, Book: &pb.Book{Title: id}}
	}
	if n, err := send("cleo", book(fiction, "one"), book(fiction, "two")); n != 2 || err != (failure{}) || r.title(fiction+"/books/two") != "two" {
		t.Errorf("two books: got %d and %+v", n, err)
	}
	if _, err := send("cleo", book(fiction, "three"), book(rare, "four")); err != denied("books.create", rare) || r.title(fiction+"/books/three") != "" {
		t.Errorf("one of two denied: got %+v", err)
	}
	if n, err := send("cleo"); n != 0 || err != (failure{}) {
		t.Errorf("nothing: got %d and %+v", n, err)
	}
	owned := book(fiction, "five")
	owned.Book.Owner = new(string)
	if _, err := send("cleo", owned); err != denied("books.setOwner", fiction) {
		t.Errorf("a guarded field: got %+v", err)
	}
	if _, err := send("ben", book(fiction, "six")); err != denied("", "") {
		t.Errorf("by a reader: got %+v", err)
	}
	// The policy decides before the client has sent anything.
	stream, err := client.ImportBooks(r.as("ben"))
	if err != nil {
		t.Fatal(err)
	}
	if err := stream.RecvMsg(&pb.ImportBooksResponse{}); failureOf(t, err) != denied("", "") {
		t.Error("before the first book:", err)
	}
}

// watched is an issuer that tells when it was asked about somebody.
type watched struct {
	credentials.Issuer
	asked chan struct{}
}

func (w *watched) Lookup(ctx context.Context, digest string) (access.Facts, error) {
	defer func() { w.asked <- struct{}{} }()
	return w.Issuer.Lookup(ctx, digest)
}

// An import has the rights that its caller has at the end, however long ago it
// was begun.
func TestImportsThatTakeLong(t *testing.T) {
	cleo := func(ends time.Duration, memberships ...access.Membership) access.Signed {
		return access.Signed{Expiry: time.Now().Add(ends), Session: "5", Person: access.Person{
			Subject: "cleo", SecondFactor: true, Teams: []string{"fiction-desk"}, Memberships: memberships,
		}}
	}
	member := access.Membership{Branch: "north", Role: "member", Plan: "full"}
	for about, c := range map[string]struct {
		meanwhile func(r *running)
		want      failure
	}{
		"nothing happens":                  {func(*running) {}, failure{}},
		"signed out":                       {func(r *running) { r.provider.SignOut("session-cleo") }, unauthenticated},
		"the session ends":                 {func(r *running) { r.provider.SignIn("session-cleo", cleo(0, member)) }, unauthenticated},
		"no longer a member":               {func(r *running) { r.provider.SignIn("session-cleo", cleo(time.Hour)) }, denied("", "")},
		"no longer in charge of the shelf": {func(r *running) { r.publish(`{"teams":[]}`) }, denied("", "")},
		"now in charge of another shelf": {
			func(r *running) {
				r.publish(`{"teams":[{"team":"fiction-desk","role":"editor","scope":"` + rare + `"}]}`)
			},
			denied("books.create", fiction),
		},
	} {
		t.Run(about, func(t *testing.T) {
			provider := &watched{asked: make(chan struct{}, 99)}
			r := prepare(t, func(c *Config) { provider.Issuer, c.Provider = c.Provider, provider })
			r.publish(string(readPeople(t).Bindings))
			stream, err := pb.NewLibraryServiceClient(r.conn).ImportBooks(r.as("cleo"))
			if err != nil {
				t.Fatal(err)
			}
			send := func(id string) {
				if err := stream.Send(&pb.ImportBooksRequest{Parent: fiction, BookId: id, Book: &pb.Book{Title: id}}); err != nil && !errors.Is(err, io.EOF) {
					t.Fatal(err)
				}
			}
			send("one")
			<-provider.asked
			c.meanwhile(r)
			send("two")
			_, err = stream.CloseAndRecv()
			if got := failureOf(t, err); got != c.want {
				t.Errorf("got %+v, want %+v", got, c.want)
			}
			_, err = pb.NewLibraryServiceClient(r.conn).GetBook(r.as("ada"), &pb.GetBookRequest{Name: fiction + "/books/one"})
			if kept := err == nil; kept != (c.want == failure{}) {
				t.Errorf("the first book was kept: %t", kept)
			}
		})
	}
}

// A client that does not read holds up its own stream and nobody else's.
func TestSlowWatchers(t *testing.T) {
	r := start(t)
	name := fiction + "/books/emma"
	for range 8 {
		if _, err := pb.NewLibraryServiceClient(r.conn).WatchBook(r.as("ben"), &pb.WatchBookRequest{Name: name}); err != nil {
			t.Fatal(err)
		}
		r.watchHTTP("ben", name)
	}
	next := r.watch("ben", name)
	for i := range 50 {
		title := strings.Repeat(string(rune('a'+i%26)), 40_000)
		if _, err := pb.NewLibraryServiceClient(r.conn).UpdateBook(r.as("ada"), &pb.UpdateBookRequest{Book: &pb.Book{Name: name, Title: title}}); err != nil {
			t.Fatal(err)
		}
		for {
			got, err := next()
			if err != (failure{}) {
				t.Fatal(err)
			}
			if got == title {
				break
			}
		}
	}
}

// What is public is so without a caller, and nothing else is.
func TestPublicServices(t *testing.T) {
	r := start(t)
	for method, want := range map[string]codes.Code{
		"/grpc.health.v1.Health/Check":                                   codes.OK,
		"/grpc.health.v1.Health/Destroy":                                 codes.Unauthenticated,
		"/grpc.health.v1.Healthy/Check":                                  codes.Unauthenticated,
		"/authz.v1.PermissionContextService/Other":                       codes.Unauthenticated,
		"/grpc.reflection.v1.ServerReflection.x/Info":                    codes.Unauthenticated,
		"/library.v1.LibraryService/GetBook":                             codes.Unauthenticated,
		"/google.longrunning.Operations/GetOperation":                    codes.Unauthenticated,
		"/authz.v1.PermissionContextService/QueryPermissionContexts/too": codes.Unauthenticated,
	} {
		var header metadata.MD
		err := r.conn.Invoke(t.Context(), method, &pb.GetBookRequest{}, &pb.WatchBookRequest{}, grpc.Header(&header))
		if got := failureOf(t, err).Code; got != want {
			t.Errorf("%s: got %v, want %v", method, got, want)
		}
	}
}
