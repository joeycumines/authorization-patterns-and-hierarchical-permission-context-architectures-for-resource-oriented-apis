package server

import (
	"context"
	"net/http"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"google.golang.org/grpc"
	"google.golang.org/protobuf/proto"
)

const operations = "google.longrunning.Operations"

// RegisterOperations registers the long-running operations of an API (AIP-151).
// The published code can only do so on a [grpc.Server].
func RegisterOperations(to grpc.ServiceRegistrar, server longrunningpb.OperationsServer) {
	to.RegisterService(&grpc.ServiceDesc{
		ServiceName: operations,
		HandlerType: (*longrunningpb.OperationsServer)(nil),
		Methods: []grpc.MethodDesc{
			unary("ListOperations", longrunningpb.OperationsServer.ListOperations),
			unary("GetOperation", longrunningpb.OperationsServer.GetOperation),
			unary("DeleteOperation", longrunningpb.OperationsServer.DeleteOperation),
			unary("CancelOperation", longrunningpb.OperationsServer.CancelOperation),
			unary("WaitOperation", longrunningpb.OperationsServer.WaitOperation),
		},
		Metadata: "google/longrunning/operations.proto",
	}, server)
}

func unary[Request, Response any](name string, method func(longrunningpb.OperationsServer, context.Context, *Request) (Response, error)) grpc.MethodDesc {
	return grpc.MethodDesc{MethodName: name, Handler: func(server any, ctx context.Context, decode func(any) error, interceptor grpc.UnaryServerInterceptor) (any, error) {
		request := new(Request)
		if err := decode(request); err != nil {
			return nil, err
		}
		handle := func(ctx context.Context, request any) (any, error) {
			return method(server.(longrunningpb.OperationsServer), ctx, request.(*Request))
		}
		if interceptor == nil {
			return handle(ctx, request)
		}
		info := &grpc.UnaryServerInfo{Server: server, FullMethod: "/" + operations + "/" + name}
		return interceptor(ctx, request, info, handle)
	}}
}

// RouteOperations routes GetOperation and CancelOperation for operations at the
// top of an API, such as operations/123. Nothing generates a router for them.
// The prefix is that of the other paths, such as /v1.
func RouteOperations(mux *runtime.ServeMux, conn grpc.ClientConnInterface, prefix string) error {
	client := longrunningpb.NewOperationsClient(conn)
	for _, route := range []struct {
		verb, suffix string
		call         func(ctx context.Context, name string) (proto.Message, error)
	}{
		{http.MethodGet, "", func(ctx context.Context, name string) (proto.Message, error) {
			return client.GetOperation(ctx, &longrunningpb.GetOperationRequest{Name: name})
		}},
		{http.MethodPost, ":cancel", func(ctx context.Context, name string) (proto.Message, error) {
			return client.CancelOperation(ctx, &longrunningpb.CancelOperationRequest{Name: name})
		}},
	} {
		err := mux.HandlePath(route.verb, prefix+"/{name=operations/*}"+route.suffix, func(w http.ResponseWriter, r *http.Request, captured map[string]string) {
			_, out := runtime.MarshalerForRequest(mux, r)
			ctx := runtime.NewServerMetadataContext(r.Context(), runtime.ServerMetadata{})
			response, err := route.call(ctx, captured["name"])
			if err != nil {
				runtime.HTTPError(ctx, mux, out, w, r, err)
				return
			}
			runtime.ForwardResponseMessage(ctx, mux, out, w, r, response)
		})
		if err != nil {
			return err
		}
	}
	return nil
}
