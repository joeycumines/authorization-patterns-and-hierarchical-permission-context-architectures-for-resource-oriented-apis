package app

import (
	"encoding/json"
	"net/http"
	"os"
	"strings"
	"testing"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/reflect/protoregistry"

	pb "example.com/library/internal/gen/library/v1"
)

const (
	fiction = "branches/north/shelves/fiction"
	rare    = "branches/north/shelves/rare"
	south   = "branches/south/shelves/fiction"
	service = "library.v1.LibraryService/"
)

// call is one call as each port gets it, and what has to come of it for the
// callers that the examples share. Not every method has an HTTP route.
type call struct {
	About   string
	RPC     string
	Caller  string // nobody if it is empty
	Request json.RawMessage
	HTTP    *struct{ Method, Path, Body string }
	Reply   json.RawMessage
	Error   *struct {
		Code                 codes.Code
		Permission, Resource string
	}
}

// want returns the error that the call has to fail with, if any.
func (c *call) want(t *testing.T) failure {
	t.Helper()
	if c.Error == nil {
		return failure{}
	}
	if c.Error.Code == codes.PermissionDenied {
		return denied(c.Error.Permission, c.Error.Resource)
	}
	for _, known := range []failure{invalid, missing, exists, unimplemented, unauthenticated} {
		if known.Code == c.Error.Code {
			return known
		}
	}
	t.Fatalf("nothing is known about %v", c.Error.Code)
	return failure{}
}

func readCalls(t *testing.T) []call {
	t.Helper()
	data, err := os.ReadFile("../../../../tests/fixtures/library.calls.json")
	if err != nil {
		t.Fatal(err)
	}
	var fixture struct{ Calls []call }
	if err := json.Unmarshal(data, &fixture); err != nil {
		t.Fatal(err)
	}
	if len(fixture.Calls) == 0 {
		t.Fatal("no calls")
	}
	return fixture.Calls
}

// messages returns an empty request and an empty response of an RPC.
func messages(t *testing.T, rpc string) (request, response proto.Message) {
	t.Helper()
	_ = longrunningpb.File_google_longrunning_operations_proto
	found, err := protoregistry.GlobalFiles.FindDescriptorByName(protoreflect.FullName(strings.ReplaceAll(rpc, "/", ".")))
	if err != nil {
		return &pb.GetBookRequest{}, &pb.Book{}
	}
	method := found.(protoreflect.MethodDescriptor)
	message := func(descriptor protoreflect.MessageDescriptor) proto.Message {
		known, err := protoregistry.GlobalTypes.FindMessageByName(descriptor.FullName())
		if err != nil {
			t.Fatal(err)
		}
		return known.New().Interface()
	}
	return message(method.Input()), message(method.Output())
}

func TestBothPortsAnswerAlike(t *testing.T) {
	r := start(t)
	for _, c := range readCalls(t) {
		t.Run(c.About, func(t *testing.T) {
			want := c.want(t)
			request, response := messages(t, c.RPC)
			if err := protojson.Unmarshal(c.Request, request); err != nil {
				t.Fatal(err)
			}
			ctx := t.Context()
			token := ""
			if c.Caller != "" {
				ctx, token = r.as(c.Caller), "session-"+c.Caller
			}
			err := r.conn.Invoke(ctx, "/"+c.RPC, request, response)
			if got := failureOf(t, err); got != want {
				t.Errorf("gRPC:\ngot  %+v\nwant %+v", got, want)
			} else if err == nil {
				sameMessage(t, "gRPC", response, c.Reply)
			}
			if c.HTTP == nil {
				return
			}
			got := r.http(c.HTTP.Method, c.HTTP.Path, token, c.HTTP.Body)
			if failed := got.failure(t); failed != want {
				t.Errorf("HTTP:\ngot  %+v\nwant %+v", failed, want)
			} else if got.status == http.StatusOK {
				_, response := messages(t, c.RPC)
				if err := protojson.Unmarshal([]byte(got.body), response); err != nil {
					t.Fatalf("%s: %v", got.body, err)
				}
				sameMessage(t, "HTTP", response, c.Reply)
			}
		})
	}
}

func sameMessage(t *testing.T, about string, got proto.Message, want []byte) {
	t.Helper()
	wanted := got.ProtoReflect().New().Interface()
	if err := protojson.Unmarshal(want, wanted); err != nil {
		t.Fatalf("%s: %v", want, err)
	}
	if !proto.Equal(got, wanted) {
		t.Errorf("%s:\ngot  %v\nwant %v", about, got, wanted)
	}
}
