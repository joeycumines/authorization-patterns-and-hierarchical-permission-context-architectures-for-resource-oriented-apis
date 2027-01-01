package server

import (
	"context"

	"github.com/joeycumines/go-eventloop"
	"github.com/joeycumines/go-inprocgrpc"
	"google.golang.org/grpc"

	"example.com/authz/authn"
	"example.com/authz/gate"
)

// newChannel returns the channel that the HTTP port calls the services through.
// Nothing is serialized on it. It takes the caller from the context of the
// HTTP request, which no header can influence.
func newChannel[F any](g *gate.Gate[F], loop *eventloop.Loop) *inprocgrpc.Channel {
	return inprocgrpc.NewChannel(
		inprocgrpc.WithLoop(loop),
		inprocgrpc.WithServerUnaryInterceptor(func(ctx context.Context, request any, info *grpc.UnaryServerInfo, handler grpc.UnaryHandler) (any, error) {
			return g.Unary(carry(ctx), request, info, handler)
		}),
		inprocgrpc.WithServerStreamInterceptor(func(server any, inner grpc.ServerStream, info *grpc.StreamServerInfo, handler grpc.StreamHandler) error {
			return g.Stream(server, &carried{inner, carry(inner.Context())}, info, handler)
		}),
	)
}

func carry(ctx context.Context) context.Context {
	if client := inprocgrpc.ClientContext(ctx); client != nil {
		return authn.Carry(ctx, client)
	}
	return ctx
}

type carried struct {
	grpc.ServerStream
	ctx context.Context
}

func (c *carried) Context() context.Context { return c.ctx }
