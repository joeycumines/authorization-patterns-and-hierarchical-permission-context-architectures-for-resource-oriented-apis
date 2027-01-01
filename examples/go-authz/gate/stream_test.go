package gate_test

import (
	"context"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"os"
	"testing"
	"testing/synctest"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"
	"google.golang.org/protobuf/types/dynamicpb"

	"example.com/authz"
	"example.com/authz/authn"
	"example.com/authz/gate"
)

const api = "library.v1.LibraryService"

// reader is what is known of a caller of the library.
type reader struct {
	Expiry  time.Time `json:"-"`
	Subject string
	// secret is something that the mapping looks at and the context leaves out.
	secret bool
}

// shelf is a gate before the library, which has RPCs with streams either way.
type shelf struct {
	*testing.T
	gate  *gate.Gate[reader]
	files protoreflect.Descriptor
	facts reader
	known bool
	// broken has authentication panic.
	broken bool
	in     *authz.Interpretation
	// sent has what the client sends, and got counts what it is sent.
	sent chan proto.Message
	got  int
}

func (s *shelf) Authenticate(context.Context, authn.Credentials) (reader, bool, error) {
	if s.broken {
		panic("no issuer")
	}
	if !s.known {
		return reader{}, true, authn.ErrRefused
	}
	return s.facts, true, nil
}

func library(t *testing.T) *shelf {
	t.Helper()
	data, err := os.ReadFile("../../../tests/fixtures/library.pb")
	if err != nil {
		t.Fatal(err)
	}
	set := &descriptorpb.FileDescriptorSet{}
	if err := proto.Unmarshal(data, set); err != nil {
		t.Fatal(err)
	}
	in, err := authz.Interpret(set, api, "library.options.v1")
	if err != nil {
		t.Fatal(err)
	}
	files, err := protodesc.NewFiles(set)
	if err != nil {
		t.Fatal(err)
	}
	request, err := files.FindDescriptorByName("library.v1.WatchBookRequest")
	if err != nil {
		t.Fatal(err)
	}
	s := &shelf{
		T: t, in: in, files: request, known: true, sent: make(chan proto.Message, 9),
		facts: reader{Subject: "ada", Expiry: time.Now().Add(time.Hour)}, gate: gate.New[reader](in, slog.New(slog.DiscardHandler)),
	}
	s.deploy(authz.Grant{When: "book_owner", Roles: []string{"reader"}})
	return s
}

// deploy gives everybody one grant. Whoever has any can begin an import.
func (s *shelf) deploy(grants ...authz.Grant) {
	s.Helper()
	never := func(_ context.Context, engine *authz.Engine, _ *authz.Caller, _ string, _ proto.Message) error {
		return engine.Deny("", "")
	}
	engine, err := authz.New(s.in, &authz.Policy{Roles: map[string][]authz.Selector{"reader": {{ResourceType: "*", Class: authz.Read}}}},
		authz.WithPredicates("book_owner"), authz.WithSettling(api+"/WatchBook", api+"/SearchBooks", api+"/LendBooks"),
		authz.WithHandlerPolicy("author_or_editor", never), authz.WithHandlerPolicy("branch_controller", never),
		authz.WithHandlerPolicy("operation_creator", never),
		authz.WithHandlerPolicy("book_importer", func(_ context.Context, engine *authz.Engine, caller *authz.Caller, _ string, _ proto.Message) error {
			if len(caller.Grants) == 0 {
				return engine.Deny("", "")
			}
			return nil
		}))
	if err != nil {
		s.Fatal(err)
	}
	err = s.gate.Deploy(gate.Deployment[reader]{Engine: engine, Caller: func(facts reader) (*authz.Caller, error) {
		return &authz.Caller{Subject: facts.Subject, Expiry: facts.Expiry, Grants: grants}, nil
	}})
	if err != nil {
		s.Fatal(err)
	}
}

// inner is a stream as gRPC has it.
type inner struct {
	grpc.ServerStream
	*shelf
	ctx context.Context
}

func (i *inner) Context() context.Context { return i.ctx }

func (i *inner) SendMsg(any) error {
	i.got++
	return nil
}

func (i *inner) RecvMsg(into any) error {
	message, more := <-i.sent
	if !more {
		return io.EOF
	}
	proto.Merge(into.(proto.Message), message)
	return nil
}

func (s *shelf) message() *dynamicpb.Message {
	return dynamicpb.NewMessage(s.files.(protoreflect.MessageDescriptor))
}

// stream makes a call, and do is what the handler does.
func (s *shelf) stream(rpc string, isOfClient bool, do func(stream grpc.ServerStream) error) error {
	s.Helper()
	ctx, err := authn.Chain[reader]{s}.Attach(s.Context(), authn.Credentials{})
	if err != nil {
		s.Fatal(err)
	}
	info := &grpc.StreamServerInfo{FullMethod: "/" + api + "/" + rpc, IsClientStream: isOfClient, IsServerStream: !isOfClient}
	return s.gate.Stream(nil, &inner{shelf: s, ctx: ctx}, info, func(_ any, stream grpc.ServerStream) error { return do(stream) })
}

// What a client sends has the effect that the caller may have when it is all
// there, and not what it could have had when the stream began.
func TestStreamsOfClients(t *testing.T) {
	read := authz.Grant{Roles: []string{"reader"}}
	for about, c := range map[string]struct {
		// meanwhile happens after the first message. The client then sends another
		// one if goesOn, or ends the stream.
		meanwhile func(s *shelf)
		goesOn    bool
		code      codes.Code
		grants    int
		// received is how many messages the handler gets.
		received int
	}{
		"nothing happens":             {func(*shelf) {}, true, codes.OK, 1, 2},
		"more rights":                 {func(s *shelf) { s.deploy(read, read) }, true, codes.OK, 2, 2},
		"no rights, then the end":     {func(s *shelf) { s.deploy() }, false, codes.PermissionDenied, 0, 1},
		"no rights, then more":        {func(s *shelf) { s.deploy() }, true, codes.PermissionDenied, 0, 1},
		"signed out, then the end":    {func(s *shelf) { s.known = false }, false, codes.Unauthenticated, 0, 1},
		"signed out, then much later": {func(s *shelf) { s.known = false; time.Sleep(61 * time.Second) }, true, codes.Unauthenticated, 0, 1},
		"the session ends":            {func(s *shelf) { time.Sleep(2 * time.Hour) }, true, codes.Unauthenticated, 0, 1},
		"the session is prolonged": {func(s *shelf) {
			s.facts.Expiry = s.facts.Expiry.Add(2 * time.Hour)
			time.Sleep(2 * time.Hour)
		}, true, codes.OK, 1, 2},
	} {
		t.Run(about, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				s := library(t)
				s.deploy(read)
				s.sent <- s.message()
				received := 0
				err := s.stream("ImportBooks", true, func(stream grpc.ServerStream) error {
					for {
						err := stream.RecvMsg(s.message())
						if errors.Is(err, io.EOF) {
							break
						}
						if err != nil {
							return nil // The gate must not rely on the handler.
						}
						received++
						if received == 1 {
							c.meanwhile(s)
							if c.goesOn {
								s.sent <- s.message()
							}
							close(s.sent)
						}
					}
					if got := len(gate.Admitted(stream.Context()).Caller.Grants); got != c.grants {
						t.Errorf("the handler knows a caller with %d grants, want %d", got, c.grants)
					}
					return stream.SendMsg(nil)
				})
				if got := codeOf(err); got != c.code || received != c.received || (s.got == 1) != (c.code == codes.OK) {
					t.Errorf("got %v after %d messages, and %d were sent, want %v after %d", got, received, s.got, c.code, c.received)
				}
			})
		})
	}
}

// A client can send the headers of a call long before the request. What counts
// is what is in force and known of the caller when the request is there.
func TestLateRequests(t *testing.T) {
	read := authz.Grant{Roles: []string{"reader"}}
	for about, c := range map[string]struct {
		meanwhile func(s *shelf)
		code      codes.Code
	}{
		"nothing happens":    {func(*shelf) {}, codes.OK},
		"no rights":          {func(s *shelf) { s.deploy() }, codes.PermissionDenied},
		"signed out":         {func(s *shelf) { s.known = false }, codes.Unauthenticated},
		"somebody else":      {func(s *shelf) { s.facts.Subject = "" }, codes.Internal},
		"the session ends":   {func(*shelf) { time.Sleep(time.Hour) }, codes.Unauthenticated},
		"no service by then": {func(s *shelf) { s.gate.Stop() }, codes.OK},
		"the session is prolonged": {func(s *shelf) {
			s.facts.Expiry = s.facts.Expiry.Add(2 * time.Hour)
			time.Sleep(2 * time.Hour)
		}, codes.OK},
	} {
		// A gateway has the whole request before it makes a call of it, and has
		// looked at its headers long before.
		for _, isUnary := range []bool{false, true} {
			t.Run(fmt.Sprintf("%s/%t", about, isUnary), func(t *testing.T) {
				synctest.Test(t, func(t *testing.T) {
					s := library(t)
					s.deploy(read)
					name := s.message()
					name.Set(name.Descriptor().Fields().ByName("name"), protoreflect.ValueOfString("branches/north/shelves/fiction/books/emma"))
					later := func() {
						time.Sleep(2 * time.Second)
						c.meanwhile(s)
					}
					reached := false
					reach := func(ctx context.Context) error {
						reached = true
						return gate.Admitted(ctx).Call.Settle(ctx, rows{})
					}
					var err error
					if isUnary {
						ctx, refusal := authn.Chain[reader]{s}.Attach(t.Context(), authn.Credentials{})
						if refusal != nil {
							t.Fatal(refusal)
						}
						later()
						_, err = s.gate.Unary(ctx, name, &grpc.UnaryServerInfo{FullMethod: "/" + api + "/WatchBook"},
							func(ctx context.Context, _ any) (any, error) { return name, reach(ctx) })
					} else {
						err = s.stream("WatchBook", false, func(stream grpc.ServerStream) error {
							go func() {
								later()
								s.sent <- name
							}()
							if stream.RecvMsg(s.message()) != nil {
								return nil // The gate must not rely on the handler.
							}
							return reach(stream.Context())
						})
					}
					if got := codeOf(err); got != c.code || reached != (c.code == codes.OK) {
						t.Errorf("got %v, want %v; the handler has the request: %t", err, c.code, reached)
					}
				})
			})
		}
	}
}

// Whatever was settled before counts for what was sent before.
func TestSettlingAgain(t *testing.T) {
	s := library(t)
	name := s.message()
	name.Set(name.Descriptor().Fields().ByName("name"), protoreflect.ValueOfString("branches/north/shelves/fiction/books/emma"))
	s.sent <- name
	changed := make(chan struct{})
	close(changed)
	isOwner := rows{true}
	err := s.stream("WatchBook", false, func(stream grpc.ServerStream) error {
		if err := stream.SendMsg(nil); err == nil {
			t.Error("it sends before it has read the request")
		}
		if err := stream.RecvMsg(s.message()); err != nil {
			return err
		}
		ctx := stream.Context()
		admission := gate.Admitted(ctx)
		if err := stream.SendMsg(nil); err == nil {
			t.Error("it sends before it has settled the call")
		}
		if err := errors.Join(admission.Call.Settle(ctx, isOwner), stream.SendMsg(nil)); err != nil {
			return err
		}
		next, err := admission.Wait(ctx, changed)
		if err != nil {
			return err
		}
		if gate.Admitted(ctx) != next {
			t.Error("the handler can still find what was decided before")
		}
		if err := stream.SendMsg(nil); err == nil {
			t.Error("it goes on before it has settled the call again")
		}
		return nil
	})
	if got := codeOf(err); got != codes.PermissionDenied || s.got != 1 {
		t.Errorf("got %v and %d messages, want one and a refusal", got, s.got)
	}
}

type rows struct{ isOwner bool }

func (r rows) Find(_ context.Context, names []authz.Name, _ []string) ([]authz.Row, error) {
	return []authz.Row{{Name: names[0], Holds: map[string]bool{"book_owner": r.isOwner}}}, nil
}

func (r rows) Match(context.Context, authz.Pattern, []string) ([]authz.Row, error) { return nil, nil }

// slow has each answer wait for the test, and says what it knew when it was
// asked.
type slow struct {
	*shelf
	asked chan chan struct{}
}

func (s *slow) Authenticate(ctx context.Context, credentials authn.Credentials) (reader, bool, error) {
	facts, matched, err := s.shelf.Authenticate(ctx, credentials)
	if s.asked != nil {
		answer := make(chan struct{})
		s.asked <- answer
		<-answer
	}
	return facts, matched, err
}

// A handler can ask from two goroutines. The answer that took longer is not the
// one that counts.
func TestDecidingTwiceAtOnce(t *testing.T) {
	s := library(t)
	s.deploy(authz.Grant{Roles: []string{"reader"}})
	issuer := &slow{shelf: s}
	ctx, err := authn.Chain[reader]{issuer}.Attach(t.Context(), authn.Credentials{})
	if err != nil {
		t.Fatal(err)
	}
	issuer.asked = make(chan chan struct{})
	info := &grpc.StreamServerInfo{FullMethod: "/" + api + "/ImportBooks", IsClientStream: true}
	err = s.gate.Stream(nil, &inner{shelf: s, ctx: ctx}, info, func(_ any, stream grpc.ServerStream) error {
		ctx := stream.Context()
		admission, done := gate.Admitted(ctx), make(chan error, 2)
		ask := func() { _, err := admission.Again(ctx); done <- err }
		go ask()
		first := <-issuer.asked
		s.facts.Subject = "ben"
		go ask()
		select {
		case second := <-issuer.asked:
			close(second)
			<-done
			close(first)
		case <-time.After(50 * time.Millisecond): // It waits for the first one.
			close(first)
			close(<-issuer.asked)
			<-done
		}
		<-done
		if got := gate.Admitted(ctx).Caller.Subject; got != "ben" {
			t.Errorf("it goes on for %q", got)
		}
		return nil
	})
	if err != nil {
		t.Error(err)
	}
}

// A handler may receive, or wait, in a goroutine of its own. Nothing else would
// stop a panic there from ending the process.
func TestPanicsElsewhere(t *testing.T) {
	s := library(t)
	s.deploy(authz.Grant{Roles: []string{"reader"}})
	err := s.stream("ImportBooks", true, func(stream grpc.ServerStream) error {
		s.broken = true
		done := make(chan error)
		go func() {
			_, err := gate.Admitted(stream.Context()).Again(stream.Context())
			done <- err
		}()
		if codeOf(<-done) != codes.Internal {
			t.Error("a panic is no error")
		}
		return nil
	})
	if codeOf(err) != codes.Internal {
		t.Errorf("got %v", err)
	}
}

// A stream sends nothing more once the session has ended, if the handler looks
// again or not.
func TestSendingAfterTheEnd(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		s := library(t)
		s.deploy(authz.Grant{Roles: []string{"reader"}})
		close(s.sent)
		err := s.stream("ImportBooks", true, func(stream grpc.ServerStream) error {
			if err := stream.SendMsg(nil); err != nil {
				t.Error("before the end:", err)
			}
			time.Sleep(time.Hour)
			if err := stream.SendMsg(nil); err == nil {
				t.Error("it sends after the end")
			}
			return nil
		})
		if codeOf(err) != codes.Unauthenticated || s.got != 1 {
			t.Errorf("got %v and %d messages", err, s.got)
		}
	})
}

// The end of a session counts at once, and not only when it is time to look
// again.
func TestSessionsThatEndSoon(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		s := library(t)
		s.facts.Expiry = time.Now().Add(10 * time.Second)
		s.deploy(authz.Grant{Roles: []string{"reader"}})
		s.sent <- s.message()
		err := s.stream("ImportBooks", true, func(stream grpc.ServerStream) error {
			time.Sleep(11 * time.Second)
			if err := stream.RecvMsg(s.message()); err == nil {
				t.Error("a message was received after the end")
			}
			return nil
		})
		if codeOf(err) != codes.Unauthenticated {
			t.Error(err)
		}
	})
}
