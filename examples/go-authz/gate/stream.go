package gate

import (
	"context"
	"errors"
	"io"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/metadata"
)

// errUnsettled is what a handler gets if it answers before it can know whether
// the caller may have the answer.
var errUnsettled = errors.New("the handler sends before it has read the request and settled the call")

// Stream is the interceptor for every other call. If only the server sends a
// stream, the one request decides, as soon as the handler receives it (§4.3), by
// what is in force and known of the caller then.
//
// If the client does, a named policy decides at once. A client can hold such a
// call open for long and send later. So it is decided again at the end of what
// the client sends, and before that with each message that comes after another
// deployment or a while. The handler takes [Admitted] after it has received
// what it acts on, and not when it begins.
//
// The context has to know the caller, as for [Gate.Unary].
func (g *Gate[F]) Stream(server any, inner grpc.ServerStream, info *grpc.StreamServerInfo, handler grpc.StreamHandler) (err error) {
	v := g.visit(info.FullMethod)
	ctx := inner.Context()
	defer v.recovered(ctx, &err)
	s := &stream[F]{ServerStream: inner, visit: v, ctx: ctx, isOfClient: info.IsClientStream}
	if info.IsClientStream {
		if s.ctx, err = v.admit(ctx, nil); err != nil {
			return v.tell(ctx, err)
		}
	}
	err = handler(server, s)
	if err == nil && v.refused() == nil && v.admission.Load() == nil {
		return g.Unknown()
	}
	return v.conclude(ctx, err)
}

type stream[F any] struct {
	grpc.ServerStream
	*visit[F]
	ctx context.Context
	// isOfClient says that the client sends a stream, and hasEnded that it has
	// sent all of it.
	isOfClient, hasEnded bool
}

func (s *stream[F]) Context() context.Context { return s.ctx }

func (s *stream[F]) RecvMsg(message any) error {
	if refusal := s.refused(); refusal != nil {
		return refusal
	}
	err := s.ServerStream.RecvMsg(message)
	if s.isOfClient && !s.hasEnded && (err == nil || errors.Is(err, io.EOF)) {
		s.hasEnded = err != nil
		if admission := s.admission.Load(); s.hasEnded || admission.isStale() {
			if _, refusal := admission.Again(s.ctx); refusal != nil {
				return refusal
			}
		}
	}
	if err != nil {
		return err
	}
	request := readable(s.ctx, message)
	switch {
	case s.admission.Load() == nil:
		if s.ctx, err = s.admit(s.ctx, request); err != nil {
			s.refuse(err)
		}
		return err
	case request == nil:
		return s.gate.fail(codes.InvalidArgument)
	}
	return nil
}

// mayAnswer reports why nothing may be sent yet. Headers count, because they
// tell the caller that the call was admitted.
func (s *stream[F]) mayAnswer() error {
	admission, refusal := s.admission.Load(), s.refused()
	switch {
	case refusal != nil:
		return refusal
	case admission == nil, admission.Call != nil && !admission.Call.Settled():
		return errUnsettled
	case !admission.Caller.Expiry.After(time.Now()):
		refusal = admission.Engine.Fail(codes.Unauthenticated)
		s.refuse(refusal)
		return refusal
	}
	return nil
}

func (s *stream[F]) SendMsg(message any) error {
	if err := s.mayAnswer(); err != nil {
		return err
	}
	return s.ServerStream.SendMsg(message)
}

func (s *stream[F]) SendHeader(header metadata.MD) error {
	if err := s.mayAnswer(); err != nil {
		return err
	}
	return s.ServerStream.SendHeader(header)
}

func (s *stream[F]) SetHeader(header metadata.MD) error {
	if err := s.mayAnswer(); err != nil {
		return err
	}
	return s.ServerStream.SetHeader(header)
}
