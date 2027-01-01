// Package gate decides every call of a gRPC service before its handler runs.
// It makes the caller from what authentication has verified, asks the engine,
// and lets nothing of the answer out that the caller must not know.
//
// What is in force is a [Deployment]: the engine and the mapping from facts to
// callers, of one revision. A call keeps the one that admitted it.
package gate

import (
	"context"
	"errors"
	"fmt"
	"log/slog"
	"runtime/debug"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	"example.com/authz"
	"example.com/authz/authn"
	"example.com/authz/authzv1"
)

// Deployment is one revision of all that decides calls. F is the type of the
// facts that the service's authenticators return.
type Deployment[F any] struct {
	Engine *authz.Engine
	// Caller says what verified facts come to. It has whatever the service has
	// stored about its callers at this revision, and looks up nothing: the same
	// facts always make the same caller. Nobody gets anything from a claim that
	// it cannot read, and one that would limit the caller is an error. The call
	// then fails as a fault of the service (§3.8).
	//
	// The gate sets [authz.Caller.Context] to [authz.ContextOf] the facts, so
	// all that the function depends on has to be in their JSON form, or belong
	// to the revision.
	Caller func(facts F) (*authz.Caller, error)
}

// Admission is what a handler learns about its call.
type Admission struct {
	Caller *authz.Caller
	// Engine is the one that admitted the call, even if it has been replaced
	// since.
	Engine *authz.Engine
	// Call is nil for a query of permission contexts.
	Call  *authz.Call
	again func(ctx context.Context) (*Admission, error)
	// since is when it was decided. replaced is closed when something else is in
	// force, and stopping when the server has to stop.
	since              time.Time
	replaced, stopping <-chan struct{}
}

type admissionKey struct{}

// Admitted returns the admission of a call, or nil outside of one. A stream can
// be decided more than once. Then it is the last one, so a handler asks for it
// whenever it is about to do something.
func Admitted(ctx context.Context) *Admission {
	if current, _ := ctx.Value(admissionKey{}).(*atomic.Pointer[Admission]); current != nil {
		return current.Load()
	}
	return nil
}

// Gate admits calls under the current deployment.
type Gate[F any] struct {
	deployed atomic.Pointer[current[F]]
	// stopping ends when the server has to stop.
	stopping context.Context
	halt     context.CancelFunc
	logger   *slog.Logger
	// public are the services that are not part of the API and tell nobody
	// anything about it, such as health checks.
	public map[string]bool
	// api is the domain of every error, and there before any engine is.
	api string
}

// New returns a gate for an API that refuses every call until [Gate.Deploy] was
// called. Anybody can call the public services.
func New[F any](api *authz.Interpretation, logger *slog.Logger, public ...string) *Gate[F] {
	g := &Gate[F]{api: api.API, logger: logger, public: map[string]bool{}}
	g.stopping, g.halt = context.WithCancel(context.Background())
	for _, service := range public {
		g.public[service] = true
	}
	return g
}

// current is the deployment in force, for as long as it is.
type current[F any] struct {
	Deployment[F]
	replaced chan struct{}
	// told has the rights that each context stood for when it was last asked
	// about.
	told    map[string]string
	telling sync.Mutex
}

// maxTold bounds what is remembered of the contexts.
const maxTold = 4096

// isOneContext reports whether the caller holds what its context stood for
// before. If not, the facts leave out something that the mapping looks at, and a
// client would go on with what it was told of somebody else's rights (§3.8).
func (c *current[F]) isOneContext(caller *authz.Caller) bool {
	rights := caller.Rights()
	c.telling.Lock()
	defer c.telling.Unlock()
	if before, known := c.told[caller.Context]; known {
		return before == rights
	}
	if len(c.told) == maxTold {
		clear(c.told)
	}
	c.told[caller.Context] = rights
	return true
}

func (c *current[F]) caller(facts F) (*authz.Caller, error) {
	caller, err := c.Caller(facts)
	if err != nil {
		return nil, err
	}
	if caller == nil || caller.Expiry.IsZero() {
		return nil, errors.New("the mapping makes no caller that ends")
	}
	known := *caller
	known.Context, err = authz.ContextOf(facts)
	return &known, err
}

// Deploy has all later calls decided by this deployment, and every open stream
// decided again.
func (g *Gate[F]) Deploy(deployment Deployment[F]) error {
	if deployment.Engine == nil || deployment.Caller == nil {
		return errors.New("a deployment needs an engine and a mapping")
	}
	if before := g.deployed.Swap(&current[F]{Deployment: deployment, replaced: make(chan struct{}), told: map[string]string{}}); before != nil {
		close(before.replaced)
	}
	return nil
}

// Stop ends every stream that waits and those of the public services, so that a
// server can stop gracefully.
func (g *Gate[F]) Stop() { g.halt() }

// IsPublic reports whether a method is of a service that needs no caller.
func (g *Gate[F]) IsPublic(fullMethod string) bool {
	service, _, _ := strings.Cut(strings.TrimPrefix(fullMethod, "/"), "/")
	return g.public[service]
}

// fail returns the error of a code for a caller of no particular method.
func (g *Gate[F]) fail(code codes.Code) error {
	if g.deployed.Load() == nil {
		code = codes.Unavailable
	}
	return authz.Fail(g.api, code).GRPCStatus().Err()
}

// Unknown returns what a caller is told who asks for something that the API
// does not have.
func (g *Gate[F]) Unknown() error {
	deployed := g.deployed.Load()
	if deployed == nil {
		return g.fail(codes.Unavailable)
	}
	return deployed.Engine.Deny("", "").GRPCStatus().Err()
}

// Attach returns a context that knows the caller by these credentials. The error
// is what the caller is told, also if an authenticator panics: what it reads has
// come from anybody.
func (g *Gate[F]) Attach(ctx context.Context, chain authn.Chain[F], credentials authn.Credentials) (known context.Context, err error) {
	defer g.visit("").recovered(ctx, &err)
	if known, err = chain.Attach(ctx, credentials); err != nil {
		return nil, g.Unauthenticated(ctx, err)
	}
	return known, nil
}

// Unauthenticated returns what a caller is told whom no authenticator knows. If
// that is not the fault of its credentials, they may work a little later.
func (g *Gate[F]) Unauthenticated(ctx context.Context, err error) error {
	if errors.Is(err, authn.ErrRefused) {
		g.logger.InfoContext(ctx, "a caller was refused", "error", err)
		return g.fail(codes.Unauthenticated)
	}
	g.logger.ErrorContext(ctx, "authentication failed", "error", err)
	return g.fail(codes.Internal)
}

// Tell returns what may be said of an error that a transport has found by
// itself.
func (g *Gate[F]) Tell(ctx context.Context, err error) *status.Status {
	if st, ok := status.FromError(err); ok && len(st.Details()) > 0 {
		return st // It has been through here.
	}
	return status.Convert(g.visit("").tell(ctx, err))
}

// visit is one call on its way through the gate.
type visit[F any] struct {
	gate *Gate[F]
	// admission is the last one. If deciding again failed, refusal is why, and
	// the call is over.
	admission atomic.Pointer[Admission]
	refusal   atomic.Pointer[error]
	rpc       string
	// deciding has one decision follow another, so that none that took long
	// replaces a later one.
	deciding sync.Mutex
}

func (g *Gate[F]) visit(fullMethod string) *visit[F] {
	return &visit[F]{gate: g, rpc: strings.TrimPrefix(fullMethod, "/")}
}

const queryContexts = "authz.v1.PermissionContextService/QueryPermissionContexts"

// arrival is how much later than its credentials a request can come without
// having them verified once more. A client may send the headers of a call, and
// the rest when it likes.
const arrival = time.Second

// admit decides a call by its request, which is nil if the client sends a
// stream or something unreadable. It goes by what is known once the request is
// there. The returned context has the admission.
func (v *visit[F]) admit(ctx context.Context, request proto.Message) (context.Context, error) {
	identity := authn.From[F](ctx)
	if identity != nil && time.Since(identity.Since()) > arrival {
		var err error
		if identity, err = identity.Again(ctx); err != nil {
			return ctx, v.gate.Unauthenticated(ctx, err)
		}
	}
	admission, err := v.decide(ctx, identity, request)
	if err != nil {
		return ctx, err
	}
	v.admission.Store(admission)
	return context.WithValue(ctx, admissionKey{}, &v.admission), nil
}

func (v *visit[F]) decide(ctx context.Context, identity *authn.Identity[F], request proto.Message) (*Admission, error) {
	deployed := v.gate.deployed.Load()
	switch {
	case deployed == nil:
		return nil, v.gate.fail(codes.Unavailable)
	case identity == nil:
		return nil, deployed.Engine.Fail(codes.Unauthenticated)
	}
	engine := deployed.Engine
	caller, err := deployed.caller(identity.Facts())
	if err != nil {
		v.gate.logger.ErrorContext(ctx, "nobody can say what a caller may do", "rpc", v.rpc, "error", err)
		return nil, engine.Fail(codes.Internal)
	}
	admission := &Admission{
		Caller: caller, Engine: engine,
		since: time.Now(), replaced: deployed.replaced, stopping: v.gate.stopping.Done(),
	}
	switch {
	case !caller.Expiry.After(admission.since):
		return nil, engine.Fail(codes.Unauthenticated)
	case v.rpc != queryContexts:
		if admission.Call, err = engine.Authorize(ctx, caller, v.rpc, request); err != nil {
			return nil, err
		}
	case request == nil:
		return nil, engine.Fail(codes.InvalidArgument)
	case !deployed.isOneContext(caller):
		v.gate.logger.ErrorContext(ctx, "the same facts came to different rights", "subject", caller.Subject)
		return nil, engine.Fail(codes.Internal)
	}
	admission.again = func(ctx context.Context) (*Admission, error) { return v.again(ctx, identity, request) }
	return admission, nil
}

// again decides anew. It may run in any goroutine that a handler has started,
// so it lets no panic out.
func (v *visit[F]) again(ctx context.Context, identity *authn.Identity[F], request proto.Message) (_ *Admission, err error) {
	v.deciding.Lock()
	defer v.deciding.Unlock()
	if refusal := v.refused(); refusal != nil {
		return nil, refusal
	}
	defer func() {
		if err != nil {
			v.refuse(err)
		}
	}()
	defer v.recovered(ctx, &err)
	identity, err = identity.Again(ctx)
	if err != nil {
		return nil, v.gate.Unauthenticated(ctx, err)
	}
	next, err := v.decide(ctx, identity, request)
	if err != nil {
		return nil, err
	}
	v.admission.Store(next)
	return next, nil
}

// refuse has the call end with this error, whatever the handler makes of it. The
// first one counts.
func (v *visit[F]) refuse(err error) { v.refusal.CompareAndSwap(nil, &err) }

// refused returns why the call is over, or nil.
func (v *visit[F]) refused() error {
	if refusal := v.refusal.Load(); refusal != nil {
		return *refusal
	}
	return nil
}

// conclude turns what a handler returned into what the caller is told.
func (v *visit[F]) conclude(ctx context.Context, err error) error {
	if refusal := v.refused(); refusal != nil {
		return v.tell(ctx, refusal)
	}
	if admission := v.admission.Load(); err == nil && admission != nil && admission.Call != nil && !admission.Call.Settled() {
		v.gate.logger.ErrorContext(ctx, "a handler has not settled its call", "rpc", v.rpc)
		return status.Convert(admission.Call.Refuse()).Err()
	}
	return v.tell(ctx, err)
}

// tell makes an error of what the caller may know. Only the errors that the
// engine made pass through. Of any other the caller learns the code at most.
func (v *visit[F]) tell(ctx context.Context, err error) error {
	var known *authz.Error
	switch {
	case err == nil:
		return nil
	case errors.As(err, &known):
		// What it was wrapped in is not for the caller.
		return known.GRPCStatus().Err()
	}
	code := status.Code(err)
	if code == codes.Unknown {
		code = status.FromContextError(err).Code()
	}
	told := v.gate.fail(code)
	if status.Code(told) == codes.Internal {
		v.gate.logger.ErrorContext(ctx, "a call failed", "rpc", v.rpc, "error", err)
	}
	return told
}

// recovered makes an error of a panic, so that one call cannot stop the others.
func (v *visit[F]) recovered(ctx context.Context, err *error) {
	if cause := recover(); cause != nil {
		*err = v.tell(ctx, fmt.Errorf("panic: %v\n%s", cause, debug.Stack()))
	}
}

// Unary is the interceptor for calls with one request and one response. The
// context has to know the caller, so an interceptor that authenticates comes
// before it. [Gate.Native] has both.
func (g *Gate[F]) Unary(ctx context.Context, request any, info *grpc.UnaryServerInfo, handler grpc.UnaryHandler) (response any, err error) {
	v := g.visit(info.FullMethod)
	defer v.recovered(ctx, &err)
	admitted, err := v.admit(ctx, readable(ctx, request))
	if err != nil {
		return nil, v.tell(ctx, err)
	}
	response, err = handler(admitted, request)
	if err = v.conclude(ctx, err); err != nil {
		return nil, err
	}
	return response, nil
}

// unknown answers every RPC that is not served.
func (g *Gate[F]) unknown(_ any, stream grpc.ServerStream) error {
	if authn.From[F](stream.Context()) == nil {
		return g.fail(codes.Unauthenticated)
	}
	return g.Unknown()
}

// PermissionContexts answers each caller about itself, with the deployment that
// has admitted it. Every service registers it beside its own.
func PermissionContexts() authzv1.PermissionContextServiceServer { return permissionContexts{} }

type permissionContexts struct {
	authzv1.UnimplementedPermissionContextServiceServer
}

// QueryPermissionContexts implements [authzv1.PermissionContextServiceServer].
func (permissionContexts) QueryPermissionContexts(ctx context.Context, request *authzv1.QueryPermissionContextsRequest) (*authzv1.QueryPermissionContextsResponse, error) {
	admission := Admitted(ctx)
	if admission == nil {
		return nil, status.Error(codes.Internal, "No gate has admitted the call.")
	}
	return admission.Engine.Query(ctx, admission.Caller, request)
}
