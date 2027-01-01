package gate_test

import (
	"context"
	"errors"
	"log/slog"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"google.golang.org/genproto/googleapis/rpc/errdetails"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"

	"example.com/authz"
	"example.com/authz/authn"
	"example.com/authz/authzv1"
	"example.com/authz/gate"
	"example.com/authz/internal/testapi"
)

const look = "/google.longrunning.Operations/GetOperation"

// known returns whatever facts it has at that time.
type known struct{ facts atomic.Pointer[testapi.Facts] }

func (k *known) Authenticate(context.Context, authn.Credentials) (testapi.Facts, bool, error) {
	if facts := k.facts.Load(); facts != nil {
		return *facts, true, nil
	}
	return testapi.Facts{}, true, authn.ErrRefused
}

// scene is a gate with one caller before it.
type scene struct {
	*testing.T
	gate   *gate.Gate[testapi.Facts]
	caller known
	ctx    context.Context
}

func begin(t *testing.T, subject string, lifetime time.Duration) *scene {
	t.Helper()
	s := &scene{T: t, gate: gate.New[testapi.Facts](testapi.Interpretation(t), slog.New(slog.DiscardHandler), "public.v1.Service")}
	s.become(subject, lifetime)
	var err error
	s.ctx, err = authn.Chain[testapi.Facts]{&s.caller}.Attach(t.Context(), authn.Credentials{})
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func (s *scene) become(subject string, lifetime time.Duration) {
	s.caller.facts.Store(&testapi.Facts{Subject: subject, Expiry: time.Now().Add(lifetime)})
}

func (s *scene) deploy(revision uint64, owners ...string) {
	s.Helper()
	deployment := gate.Deployment[testapi.Facts]{Engine: testapi.Engine(s, testapi.Interpretation(s), revision, owners...), Caller: testapi.Caller}
	if err := s.gate.Deploy(deployment); err != nil {
		s.Fatal(err)
	}
}

// call looks at an operation, and do is what the handler does.
func (s *scene) call(ctx context.Context, do func(ctx context.Context) error) error {
	_, err := s.gate.Unary(ctx, &longrunningpb.GetOperationRequest{Name: "operations/1"}, &grpc.UnaryServerInfo{FullMethod: look},
		func(ctx context.Context, _ any) (any, error) { return &longrunningpb.Operation{}, do(ctx) })
	return err
}

// told checks an error as the caller gets it.
func (s *scene) told(about string, err error, code codes.Code, message string) {
	s.Helper()
	st := status.Convert(err)
	if st.Code() != code || st.Message() != message {
		s.Errorf("%s: got %v %q, want %v %q", about, st.Code(), st.Message(), code, message)
	}
	if code == codes.OK {
		return
	}
	for _, detail := range st.Details() {
		if info, ok := detail.(*errdetails.ErrorInfo); ok && info.GetDomain() == testapi.API && info.GetReason() != "" {
			return
		}
	}
	s.Errorf("%s: no ErrorInfo in %v", about, st)
}

const (
	refused = "Permission denied on resource 'operations/1' (or it might not exist)."
	faulty  = "Authorization unavailable."
	ended   = "Not authenticated."
	away    = "Service unavailable."
)

func TestAdmission(t *testing.T) {
	s := begin(t, "ada", time.Hour)
	reached := func(context.Context) error { t.Error("the handler was reached"); return nil }
	s.told("before a deployment", s.call(s.ctx, reached), codes.Unavailable, away)
	if err := s.gate.Deploy(gate.Deployment[testapi.Facts]{}); err == nil {
		t.Error("a deployment of nothing was accepted")
	}
	s.deploy(1, "ada")
	err := s.call(s.ctx, func(ctx context.Context) error {
		admission := gate.Admitted(ctx)
		if admission == nil || admission.Caller.Subject != "ada" || admission.Caller.Context == "" || admission.Call == nil {
			t.Errorf("the handler knows %+v", admission)
		}
		return nil
	})
	s.told("an owner", err, codes.OK, "")
	s.told("without a caller", s.call(t.Context(), reached), codes.Unauthenticated, ended)
	s.deploy(2, "ben")
	s.told("somebody else", s.call(s.ctx, reached), codes.PermissionDenied, refused)
	if gate.Admitted(s.ctx) != nil {
		t.Error("a call is admitted outside of the handler")
	}
}

// What the mapping makes of the facts decides, and an error in it is nothing
// that a caller is told.
func TestMappings(t *testing.T) {
	for about, c := range map[string]struct {
		subject  string
		lifetime time.Duration
		code     codes.Code
		message  string
	}{
		"facts that come to nothing": {"nobody knows", time.Hour, codes.Internal, faulty},
		"credentials that ended":     {"ada", -time.Second, codes.Unauthenticated, ended},
		"no subject":                 {"", time.Hour, codes.Internal, faulty},
		"somebody":                   {"ada", time.Hour, codes.OK, ""},
	} {
		s := begin(t, c.subject, c.lifetime)
		s.deploy(1, "ada", "")
		s.told(about, s.call(s.ctx, func(context.Context) error { return nil }), c.code, c.message)
	}
}

// Of an error that the engine has not made, a caller learns the code at most.
func TestWhatHandlersReturn(t *testing.T) {
	s := begin(t, "ada", time.Hour)
	s.deploy(1, "ada")
	for about, c := range map[string]struct {
		do      func(ctx context.Context) error
		code    codes.Code
		message string
	}{
		"an error of the engine": {func(ctx context.Context) error {
			return errors.Join(errors.New("secret"), gate.Admitted(ctx).Engine.Fail(codes.NotFound))
		}, codes.NotFound, "Resource not found."},
		"a status":                {func(context.Context) error { return status.Error(codes.NotFound, "secret") }, codes.NotFound, "Resource not found."},
		"another error":           {func(context.Context) error { return errors.New("secret") }, codes.Internal, faulty},
		"a panic":                 {func(context.Context) error { panic("secret") }, codes.Internal, faulty},
		"a deadline":              {func(context.Context) error { return context.DeadlineExceeded }, codes.DeadlineExceeded, "The deadline has passed."},
		"a code without a reason": {func(context.Context) error { return status.Error(codes.DataLoss, "secret") }, codes.Internal, faulty},
	} {
		s.told(about, s.call(s.ctx, c.do), c.code, c.message)
	}
}

// A stream goes on for as long as its caller could begin it, and no longer.
func TestWaiting(t *testing.T) {
	for about, c := range map[string]struct {
		lifetime time.Duration
		// meanwhile happens while the stream waits.
		meanwhile func(s *scene, changed chan struct{}, hangUp func())
		code      codes.Code
		message   string
		after     time.Duration
	}{
		"its resource changes":  {time.Hour, func(_ *scene, changed chan struct{}, _ func()) { changed <- struct{}{} }, codes.OK, "", 0},
		"nothing happens":       {time.Hour, nil, codes.OK, "", time.Minute},
		"the credentials end":   {30 * time.Second, nil, codes.Unauthenticated, ended, 30 * time.Second},
		"they are prolonged":    {30 * time.Second, func(s *scene, _ chan struct{}, _ func()) { s.become("ada", time.Hour) }, codes.OK, "", 30 * time.Second},
		"another deployment":    {time.Hour, func(s *scene, _ chan struct{}, _ func()) { s.deploy(2, "ada") }, codes.OK, "", 0},
		"one without the right": {time.Hour, func(s *scene, _ chan struct{}, _ func()) { s.deploy(2, "ben") }, codes.PermissionDenied, refused, 0},
		"the caller is somebody else by now": {time.Hour, func(s *scene, _ chan struct{}, _ func()) { s.become("ben", time.Hour) },
			codes.PermissionDenied, refused, time.Minute},
		"the caller has signed out": {time.Hour, func(s *scene, _ chan struct{}, _ func()) { s.caller.facts.Store(nil) }, codes.Unauthenticated, ended, time.Minute},
		"the server stops":          {time.Hour, func(s *scene, _ chan struct{}, _ func()) { s.gate.Stop(); s.gate.Stop() }, codes.Unavailable, away, 0},
		"the client hangs up":       {time.Hour, func(_ *scene, _ chan struct{}, hangUp func()) { hangUp() }, codes.Canceled, "The call was cancelled.", 0},
	} {
		t.Run(about, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				s := begin(t, "ada", c.lifetime)
				s.deploy(1, "ada")
				ctx, hangUp := context.WithCancel(s.ctx)
				defer hangUp()
				changed := make(chan struct{})
				began := time.Now()
				done := make(chan error, 1)
				go func() {
					done <- s.call(ctx, func(ctx context.Context) error {
						admission, err := gate.Admitted(ctx).Wait(ctx, changed)
						if err == nil && (admission.Call == nil || admission.Caller.Subject != "ada") {
							t.Errorf("it goes on with %+v", admission)
						}
						return err
					})
				}()
				synctest.Wait()
				if c.meanwhile != nil {
					c.meanwhile(s, changed, hangUp)
				}
				s.told("the stream", <-done, c.code, c.message)
				if took := time.Since(began); took != c.after {
					t.Errorf("it took %v, want %v", took, c.after)
				}
			})
		})
	}
}

// What was decided before a deployment is not decided by it, until the handler
// asks again. That counts then, whatever the handler makes of it.
func TestDeploymentsDuringACall(t *testing.T) {
	s := begin(t, "ada", time.Hour)
	s.deploy(1, "ada")
	before := func(ctx context.Context) error {
		admitted := gate.Admitted(ctx).Engine
		s.deploy(2, "ben")
		if gate.Admitted(ctx).Engine != admitted {
			t.Error("the call has another engine than the one that admitted it")
		}
		return nil
	}
	s.told("the call itself", s.call(s.ctx, before), codes.OK, "")
	s.deploy(3, "ada")
	again := func(ctx context.Context) error {
		s.deploy(4, "ben")
		_, err := gate.Admitted(ctx).Again(ctx)
		s.told("decided again", err, codes.PermissionDenied, refused)
		return nil
	}
	s.told("the call after that", s.call(s.ctx, again), codes.PermissionDenied, refused)
	s.deploy(5, "ada")
	twice := func(ctx context.Context) error {
		first := gate.Admitted(ctx)
		s.deploy(6, "ben")
		if _, err := first.Again(ctx); err == nil {
			t.Error("it was decided by what was there before")
		}
		s.deploy(7, "ada")
		if _, err := first.Again(ctx); err == nil {
			t.Error("a call that was refused goes on")
		}
		return nil
	}
	s.told("one that may again", s.call(s.ctx, twice), codes.PermissionDenied, refused)
	s.told("the next call", s.call(s.ctx, func(context.Context) error { return nil }), codes.OK, "")
}

// Two callers with the same facts cannot hold different things, or a client
// would take what one was told for the other (§3.8).
func TestFactsThatTheContextLeavesOut(t *testing.T) {
	s := library(t)
	ask := func() error {
		ctx, err := authn.Chain[reader]{s}.Attach(t.Context(), authn.Credentials{})
		if err != nil {
			t.Fatal(err)
		}
		_, err = s.gate.Unary(ctx, &authzv1.QueryPermissionContextsRequest{}, &grpc.UnaryServerInfo{FullMethod: "/authz.v1.PermissionContextService/QueryPermissionContexts"},
			func(context.Context, any) (any, error) { return nil, nil })
		return err
	}
	engine := testapi.Engine(t, testapi.Interpretation(t), 1)
	err := s.gate.Deploy(gate.Deployment[reader]{Engine: engine, Caller: func(facts reader) (*authz.Caller, error) {
		caller := &authz.Caller{Subject: facts.Subject, Expiry: facts.Expiry}
		if facts.secret {
			caller.Ceiling = authz.AtMost()
		}
		return caller, nil
	}})
	if err != nil {
		t.Fatal(err)
	}
	for i, want := range []codes.Code{codes.OK, codes.OK, codes.Internal} {
		if i == 1 {
			s.facts.Expiry = s.facts.Expiry.Add(time.Hour)
		}
		s.facts.secret = i == 2
		if got := codeOf(ask()); got != want {
			t.Errorf("query %d: got %v, want %v", i, got, want)
		}
	}
}

func codeOf(err error) codes.Code { return status.Code(err) }

func TestPublicServices(t *testing.T) {
	s := begin(t, "ada", time.Hour)
	for method, want := range map[string]bool{
		"/public.v1.Service/Any": true, "public.v1.Service/Any": true, "/public.v1.Services/Any": false, "/public.v1": false, "": false, look: false,
	} {
		if got := s.gate.IsPublic(method); got != want {
			t.Errorf("%q: got %t", method, got)
		}
	}
}
