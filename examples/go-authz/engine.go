package authz

import (
	"context"
	"crypto/rand"
	"errors"
	"fmt"
	"log/slog"
	"slices"

	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/proto"
)

// HandlerPolicy decides the calls of a method that declares it by name. The
// request is nil for a method that receives a stream. A refusal is an error
// from [Engine.Deny]. Any other error is a fault that the caller is not told.
type HandlerPolicy func(ctx context.Context, engine *Engine, caller *Caller, rpc string, request proto.Message) error

// Engine authorizes calls to one API.
type Engine struct {
	in       *Interpretation
	policy   *Policy
	policies map[string]HandlerPolicy
	logger   *slog.Logger
	// predicates are the conditions that the rows can answer.
	predicates []string
	// settling are the RPCs whose handlers call [Call.Settle].
	settling []string
	proofs   proofs
	revision Revision
}

// EngineOption configures an [Engine].
type EngineOption interface {
	applyEngineOption(*Engine) error
}

// HandlerPolicyOption is returned by [WithHandlerPolicy].
type HandlerPolicyOption struct {
	policy HandlerPolicy
	name   string
}

// PredicatesOption is returned by [WithPredicates].
type PredicatesOption struct{ names []string }

// SettlingOption is returned by [WithSettling].
type SettlingOption struct{ rpcs []string }

// LoggerOption is returned by [WithLogger].
type LoggerOption struct{ logger *slog.Logger }

// RevisionOption is returned by [WithRevision].
type RevisionOption struct{ revision Revision }

var (
	_ EngineOption = (*HandlerPolicyOption)(nil)
	_ EngineOption = (*PredicatesOption)(nil)
	_ EngineOption = (*SettlingOption)(nil)
	_ EngineOption = (*LoggerOption)(nil)
	_ EngineOption = (*RevisionOption)(nil)
)

// WithHandlerPolicy registers the policy that handler_policy declarations name.
func WithHandlerPolicy(name string, policy HandlerPolicy) *HandlerPolicyOption {
	return &HandlerPolicyOption{policy, name}
}

// WithPredicates names the conditions that the [Rows] of every handler answer.
func WithPredicates(names ...string) *PredicatesOption { return &PredicatesOption{names} }

// WithSettling names the RPCs whose handlers call [Call.Settle] and use what
// it leaves to them: the items of a Search, the resource that a wildcard Get
// found, and the failed items of a partial batch. A call of any other RPC is
// refused if it depends on a row, and its handler finds out what is missing.
func WithSettling(rpcs ...string) *SettlingOption { return &SettlingOption{rpcs} }

// WithLogger sets where faults of the policy and of the storage are reported.
func WithLogger(logger *slog.Logger) *LoggerOption { return &LoggerOption{logger} }

// WithRevision says which stored state the policy is. Without it every engine
// is a state of its own, which orders nothing.
func WithRevision(revision Revision) *RevisionOption { return &RevisionOption{revision} }

func (o *HandlerPolicyOption) applyEngineOption(e *Engine) error {
	if o.name == "" || o.policy == nil || e.policies[o.name] != nil {
		return fmt.Errorf("handler policy %q: a policy has a name of its own and a function", o.name)
	}
	e.policies[o.name] = o.policy
	return nil
}

func (o *PredicatesOption) applyEngineOption(e *Engine) error {
	if slices.Contains(o.names, "") {
		return errors.New("a predicate needs a name")
	}
	e.predicates = append(e.predicates, o.names...)
	return nil
}

func (o *SettlingOption) applyEngineOption(e *Engine) error {
	for _, rpc := range o.rpcs {
		if m := e.in.Method(rpc); m == nil || m.Disposition != ByRequirements {
			return fmt.Errorf("%s declares nothing to settle", rpc)
		}
	}
	e.settling = append(e.settling, o.rpcs...)
	return nil
}

func (o *LoggerOption) applyEngineOption(e *Engine) error {
	if o.logger == nil {
		return errors.New("the logger is nil")
	}
	e.logger = o.logger
	return nil
}

func (o *RevisionOption) applyEngineOption(e *Engine) error {
	e.revision = o.revision
	return o.revision.validate()
}

// New returns an engine, or every reason why this service must not be served
// with these descriptors, this policy and these handlers.
func New(in *Interpretation, policy *Policy, opts ...EngineOption) (*Engine, error) {
	if in == nil || policy == nil {
		return nil, errors.New("an engine needs an interpretation and a policy")
	}
	e := &Engine{
		in: in, policy: policy, policies: map[string]HandlerPolicy{},
		revision: Revision{Authority: rand.Text(), Epoch: 1}, logger: slog.New(slog.DiscardHandler),
	}
	var errs []error
	for _, opt := range opts {
		if opt == nil {
			return nil, errors.New("an engine option is nil")
		}
		errs = append(errs, opt.applyEngineOption(e))
	}
	for _, m := range in.Methods {
		errs = append(errs, e.checkHandler(m))
	}
	errs = append(errs, e.validate())
	if err := errors.Join(errs...); err != nil {
		return nil, err
	}
	return e, nil
}

// checkHandler reports whether what a method leaves to its handler is taken.
func (e *Engine) checkHandler(m *Method) error {
	switch {
	case m.Disposition == ByHandlerPolicy && e.policies[m.Policy] == nil:
		return fmt.Errorf("%s: no handler policy %q is registered", m.RPC, m.Policy)
	case m.Disposition == Undeclared:
		return fmt.Errorf("%s: nothing declares who may call it", m.RPC)
	case m.leavesResidue() && !slices.Contains(e.settling, m.RPC):
		return fmt.Errorf("%s: its handler has to be registered with WithSettling", m.RPC)
	}
	return nil
}

// leavesResidue reports whether some calls need the handler to filter, to
// find a resource or to fail items.
func (m *Method) leavesResidue() bool {
	return m.ItemFilter != nil || m.Batch != nil && m.Batch.PartialSuccess != Never ||
		slices.ContainsFunc(m.Requirements, func(r Requirement) bool {
			return r.Binding.Target.Kind == OnResource && len(r.Binding.Wildcards) > 0
		})
}

// Interpretation returns what the descriptors of the API declare.
func (e *Engine) Interpretation() *Interpretation { return e.in }

// Authorize decides a call as far as the request and the policy can (§4.3).
// The error is what the caller is told. The handler settles the rest of the
// call on the stored rows.
//
// The request is nil if the client sends a stream, or if what it sent cannot be
// read. The latter names nothing that a permission could be for, so the caller
// is denied.
func (e *Engine) Authorize(ctx context.Context, caller *Caller, rpc string, request proto.Message) (*Call, error) {
	authority, err := e.authority(ctx, caller)
	if err != nil {
		return nil, e.fault(ctx, err)
	}
	m := e.in.Method(rpc)
	if m == nil {
		return nil, e.Deny("", "")
	}
	switch m.Disposition {
	case Unimplemented:
		return nil, e.Fail(codes.Unimplemented)
	case ByHandlerPolicy:
		if request == nil && !m.ClientStreaming {
			return nil, e.Deny("", "")
		}
		if err := e.askHandler(ctx, caller, m, request); err != nil {
			return nil, err
		}
		return &Call{engine: e, method: m, settled: true}, nil
	case ByRequirements:
	default:
		return nil, e.Deny("", "")
	}
	if request == nil {
		return nil, e.Deny(m.primary(), "")
	}
	c := &Call{engine: e, method: m, authority: authority, plan: e.in.bind(m, request.ProtoReflect())}
	if denial := c.screen(); denial != nil {
		return nil, denial
	}
	if !slices.Contains(e.settling, rpc) {
		if c.needsRows() {
			return nil, c.primaryDenial()
		}
		if err := c.conclude(ctx, &evidence{}); err != nil {
			return nil, err
		}
	}
	return c, nil
}

func (e *Engine) askHandler(ctx context.Context, caller *Caller, m *Method, request proto.Message) error {
	if err := e.policies[m.Policy](ctx, e, caller, m.RPC, request); err != nil {
		return e.fault(ctx, err)
	}
	return nil
}

// fault reports what is wrong to the operator, and only that something is to
// the caller. An error that is made for the caller stays as it is.
func (e *Engine) fault(ctx context.Context, err error) *Error {
	if known := (*Error)(nil); errors.As(err, &known) {
		return known
	}
	e.logger.ErrorContext(ctx, "authorization failed", "error", err)
	return e.Fail(codes.Internal)
}
