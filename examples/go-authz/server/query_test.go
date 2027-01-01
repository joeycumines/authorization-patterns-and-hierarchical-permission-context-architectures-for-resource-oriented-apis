package server

import (
	"net/http"
	"net/http/httptest"
	"testing"

	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"
)

// A rule is found by the pattern that the router reports, however the rule
// writes its variables.
func TestRules(t *testing.T) {
	for template, path := range map[string]string{
		"/v1/shelves/{name}":                 "/v1/shelves/1",
		"/v1/{name=shelves/*}":               "/v1/shelves/1",
		"/v1/{name=shelves/*}:clear":         "/v1/shelves/1:clear",
		"/v1/{parent=shelves/*}/books/{id}":  "/v1/shelves/1/books/2",
		"/v1/shelves/{shelf.name}/books/{b}": "/v1/shelves/1/books/2",
		"/v1/{name=files/**}":                "/v1/files/1/2",
	} {
		options := &descriptorpb.MethodOptions{}
		proto.SetExtension(options, annotations.E_Http, &annotations.HttpRule{
			Pattern:            &annotations.HttpRule_Post{Post: "/other"},
			AdditionalBindings: []*annotations.HttpRule{{Pattern: &annotations.HttpRule_Get{Get: template}}},
		})
		file, err := protodesc.NewFile(&descriptorpb.FileDescriptorProto{
			Name: proto.String("test.proto"), Syntax: proto.String("proto3"), MessageType: []*descriptorpb.DescriptorProto{{Name: proto.String("M")}},
			Service: []*descriptorpb.ServiceDescriptorProto{{Name: proto.String("S"), Method: []*descriptorpb.MethodDescriptorProto{
				{Name: proto.String("Do"), InputType: proto.String(".M"), OutputType: proto.String(".M"), Options: options},
			}}},
		}, nil)
		if err != nil {
			t.Fatal(err)
		}
		known := routes([]protoreflect.ServiceDescriptor{file.Services().Get(0)})
		found := false
		mux := runtime.NewServeMux(runtime.WithMiddlewares(func(runtime.HandlerFunc) runtime.HandlerFunc {
			return func(_ http.ResponseWriter, r *http.Request, _ map[string]string) {
				pattern, _ := runtime.HTTPPattern(r.Context())
				_, found = known[r.Method+" "+pattern.String()]
			}
		}))
		if err := mux.HandlePath(http.MethodGet, template, func(http.ResponseWriter, *http.Request, map[string]string) {}); err != nil {
			t.Fatal(err)
		}
		mux.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest(http.MethodGet, path, nil))
		if !found {
			t.Errorf("%s: no rule for %s", template, path)
		}
	}
}
