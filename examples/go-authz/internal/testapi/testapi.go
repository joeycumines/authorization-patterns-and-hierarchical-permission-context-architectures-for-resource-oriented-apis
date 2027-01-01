// Package testapi has the smallest API that the gate and the servers can be
// tested with. All it has are long-running operations, which Google publishes
// with their messages and their client.
package testapi

import (
	"context"
	"testing"
	"time"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"

	"example.com/authz"
	"example.com/authz/authzv1"
)

// API is the name of the API, and so the domain of its errors.
const API = "operations.example"

// Interpretation returns what the descriptors of the API declare. Operations
// can be looked at and cancelled.
func Interpretation(t testing.TB) *authz.Interpretation {
	t.Helper()
	set := authz.Compiled(longrunningpb.File_google_longrunning_operations_proto)
	known := map[string]bool{}
	for _, file := range set.File {
		known[file.GetName()] = true
	}
	for _, file := range authz.Compiled(authzv1.File_authz_v1_annotations_proto).File {
		if !known[file.GetName()] {
			set.File = append(set.File, file)
		}
	}
	decided := &authzv1.MethodAuthz{Form: &authzv1.MethodAuthz_HandlerPolicy{HandlerPolicy: "owner"}}
	options := &descriptorpb.ServiceOptions{}
	proto.SetExtension(options, authzv1.E_Service, &authzv1.ServiceAuthz{
		ApiService: API, Required: true,
		ImportedMethods: []*authzv1.ImportedMethod{
			{Method: "google.longrunning.Operations/ListOperations", Unimplemented: true},
			{Method: "google.longrunning.Operations/GetOperation", Authz: decided, NoSideEffects: true},
			{Method: "google.longrunning.Operations/DeleteOperation", Unimplemented: true},
			{Method: "google.longrunning.Operations/CancelOperation", Authz: decided},
			{Method: "google.longrunning.Operations/WaitOperation", Unimplemented: true},
		},
	})
	set.File = append(set.File, &descriptorpb.FileDescriptorProto{
		Name: proto.String("test.proto"), Package: proto.String("test.v1"), Syntax: proto.String("proto3"),
		Dependency: []string{"authz/v1/annotations.proto", "google/longrunning/operations.proto"},
		Service:    []*descriptorpb.ServiceDescriptorProto{{Name: proto.String("TestService"), Options: options}},
	})
	api, err := authz.Interpret(set, "test.v1.TestService", "authz.v1")
	if err != nil {
		t.Fatal(err)
	}
	return api
}

// Engine returns an engine that lets these subjects use every operation.
func Engine(t testing.TB, api *authz.Interpretation, revision uint64, owners ...string) *authz.Engine {
	t.Helper()
	engine, err := authz.New(api, &authz.Policy{},
		authz.WithRevision(authz.Revision{Authority: "test", Epoch: 1, Number: revision}),
		authz.WithHandlerPolicy("owner", func(_ context.Context, engine *authz.Engine, caller *authz.Caller, _ string, request proto.Message) error {
			for _, owner := range owners {
				if caller.Subject == owner {
					return nil
				}
			}
			named, _ := request.(interface{ GetName() string })
			if named == nil {
				return engine.Deny("", "")
			}
			return engine.Deny("", named.GetName())
		}),
	)
	if err != nil {
		t.Fatal(err)
	}
	return engine
}

// Facts are all that is known of a caller here.
type Facts struct {
	Expiry  time.Time `json:"-"`
	Subject string
}

// Caller makes a caller without any rights of its own. It fails for "nobody
// knows".
func Caller(facts Facts) (*authz.Caller, error) {
	if facts.Subject == "nobody knows" {
		return nil, &authz.Error{Code: codes.PermissionDenied, Message: "a secret"}
	}
	return &authz.Caller{Subject: facts.Subject, Expiry: facts.Expiry}, nil
}

// Operations returns an operation of any name. It fails for some of them.
type Operations struct {
	longrunningpb.UnimplementedOperationsServer
	// Serve does what a test wants while an operation is looked at.
	Serve func(ctx context.Context) error
}

// GetOperation implements [longrunningpb.OperationsServer].
func (o *Operations) GetOperation(ctx context.Context, request *longrunningpb.GetOperationRequest) (*longrunningpb.Operation, error) {
	if o.Serve != nil {
		if err := o.Serve(ctx); err != nil {
			return nil, err
		}
	}
	return &longrunningpb.Operation{Name: request.GetName()}, nil
}
