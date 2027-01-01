package gate

import (
	"context"

	"google.golang.org/grpc"
	"google.golang.org/grpc/encoding"
	"google.golang.org/grpc/mem"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	"example.com/authz/authn"
)

// frame is a message as it arrived.
type frame []byte

// codec lets a message be received without being decoded. gRPC would refuse a
// malformed one by itself, and tell anyone what is wrong with it.
type codec struct{ encoding.CodecV2 }

func (c codec) Unmarshal(data mem.BufferSlice, message any) error {
	if raw, ok := message.(*frame); ok {
		*raw = data.Materialize()
		return nil
	}
	return c.CodecV2.Unmarshal(data, message)
}

// reception remembers whether the last message could be decoded.
type reception struct{ malformed bool }

type receptionKey struct{}

// readable returns the message that was just received, or nil if it was
// malformed.
func readable(ctx context.Context, message any) proto.Message {
	if r, _ := ctx.Value(receptionKey{}).(*reception); r != nil && r.malformed {
		return nil
	}
	read, _ := message.(proto.Message)
	return read
}

// receive reads a message without failing if it is malformed.
func (r *reception) receive(message any, from func(any) error) error {
	var raw frame
	if err := from(&raw); err != nil {
		return err
	}
	into, ok := message.(proto.Message)
	r.malformed = !ok || proto.Unmarshal(raw, into) != nil
	return nil
}

// Native returns the options of a gRPC server on a port of its own, for callers
// that this chain knows. Its services are registered through [Gate.Registrar].
func (g *Gate[F]) Native(chain authn.Chain[F]) []grpc.ServerOption {
	return []grpc.ServerOption{
		grpc.ForceServerCodecV2(codec{encoding.GetCodecV2("proto")}),
		grpc.UnaryInterceptor(func(ctx context.Context, request any, info *grpc.UnaryServerInfo, handler grpc.UnaryHandler) (_ any, err error) {
			if g.IsPublic(info.FullMethod) {
				defer g.visit(info.FullMethod).recovered(ctx, &err)
				return handler(ctx, request)
			}
			ctx, err = g.authenticate(ctx, chain)
			if err != nil {
				return nil, err
			}
			return g.Unary(ctx, request, info, handler)
		}),
		grpc.StreamInterceptor(func(server any, inner grpc.ServerStream, info *grpc.StreamServerInfo, handler grpc.StreamHandler) (err error) {
			if g.IsPublic(info.FullMethod) {
				defer g.visit(info.FullMethod).recovered(inner.Context(), &err)
				ctx, cancel := context.WithCancel(inner.Context())
				defer cancel()
				defer context.AfterFunc(g.stopping, cancel)()
				return handler(server, &public{inner, ctx})
			}
			ctx, err := g.authenticate(inner.Context(), chain)
			if err != nil {
				return err
			}
			r := &reception{}
			return g.Stream(server, &tolerant{inner, r, context.WithValue(ctx, receptionKey{}, r)}, info, handler)
		}),
		// It passes the interceptor above first, and there no engine knows it.
		grpc.UnknownServiceHandler(g.unknown),
	}
}

func (g *Gate[F]) authenticate(ctx context.Context, chain authn.Chain[F]) (context.Context, error) {
	credentials, err := authn.Bearer(metadata.ValueFromIncomingContext(ctx, "authorization"))
	if err != nil {
		return nil, g.Unauthenticated(ctx, err)
	}
	return g.Attach(ctx, chain, credentials)
}

// public is a stream of a public service. Anybody can open one and leave it
// open, so it ends as soon as the server has to stop.
type public struct {
	grpc.ServerStream
	ctx context.Context
}

func (p *public) Context() context.Context { return p.ctx }

func (p *public) RecvMsg(message any) error {
	received := make(chan error, 1)
	go func() { received <- p.ServerStream.RecvMsg(message) }()
	select {
	case err := <-received:
		return err
	case <-p.ctx.Done():
		return status.FromContextError(p.ctx.Err()).Err()
	}
}

// tolerant is a stream whose messages may be malformed.
type tolerant struct {
	grpc.ServerStream
	reception *reception
	ctx       context.Context
}

func (t *tolerant) Context() context.Context { return t.ctx }

func (t *tolerant) RecvMsg(message any) error {
	return t.reception.receive(message, t.ServerStream.RecvMsg)
}

// registrar registers services whose requests may be malformed.
type registrar struct{ to grpc.ServiceRegistrar }

// Registrar returns where the services of the API are registered for the
// native port.
func (g *Gate[F]) Registrar(to grpc.ServiceRegistrar) grpc.ServiceRegistrar { return registrar{to} }

func (r registrar) RegisterService(desc *grpc.ServiceDesc, server any) {
	tolerated := *desc
	tolerated.Methods = make([]grpc.MethodDesc, len(desc.Methods))
	for i, method := range desc.Methods {
		handle := method.Handler
		method.Handler = func(server any, ctx context.Context, decode func(any) error, interceptor grpc.UnaryServerInterceptor) (any, error) {
			received := &reception{}
			receive := func(message any) error { return received.receive(message, decode) }
			return handle(server, context.WithValue(ctx, receptionKey{}, received), receive, interceptor)
		}
		tolerated.Methods[i] = method
	}
	r.to.RegisterService(&tolerated, server)
}
