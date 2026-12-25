package main

import (
	"errors"
	"fmt"
	"strings"

	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/reflect/protoregistry"
	"google.golang.org/protobuf/types/descriptorpb"
	"google.golang.org/protobuf/types/dynamicpb"
	// The files that newSchema looks up.
	_ "google.golang.org/protobuf/types/known/anypb"
	_ "google.golang.org/protobuf/types/known/durationpb"
	_ "google.golang.org/protobuf/types/known/emptypb"
	_ "google.golang.org/protobuf/types/known/fieldmaskpb"
	_ "google.golang.org/protobuf/types/known/structpb"
	_ "google.golang.org/protobuf/types/known/timestamppb"
	_ "google.golang.org/protobuf/types/known/wrapperspb"
)

// schema is a descriptor set, with the readers that the libraries build of it.
type schema struct {
	files *protoregistry.Files
	types *dynamicpb.Types
}

func newSchema(set []byte) (*schema, error) {
	message := &descriptorpb.FileDescriptorSet{}
	if err := proto.Unmarshal(set, message); err != nil {
		return nil, err
	}
	for at, file := range message.File {
		// The library reads its well-known types by the fields they really have.
		if known, err := protoregistry.GlobalFiles.FindFileByPath(file.GetName()); err == nil && known.Package() == "google.protobuf" {
			message.File[at] = protodesc.ToFileDescriptorProto(known)
			continue
		}
		for _, service := range file.Service {
			// Each trace states the route it uses, so drop the declared ones.
			for _, method := range service.Method {
				method.Options = nil
			}
		}
	}
	files, err := protodesc.NewFiles(message)
	if err != nil {
		return nil, err
	}
	return &schema{files: files, types: dynamicpb.NewTypes(files)}, nil
}

// message returns an empty message of the named type.
func (s *schema) message(name protoreflect.FullName) (*dynamicpb.Message, error) {
	found, err := s.files.FindDescriptorByName(name)
	if err != nil {
		return nil, err
	}
	desc, isMessage := found.(protoreflect.MessageDescriptor)
	if !isMessage {
		return nil, fmt.Errorf("%s is not a message", name)
	}
	return dynamicpb.NewMessage(desc), nil
}

// method finds an RPC by the last two parts of its path, or returns nil.
func (s *schema) method(rpc string) protoreflect.MethodDescriptor {
	name, member, found := strings.Cut(rpc, "/")
	if !found {
		return nil
	}
	desc, err := s.files.FindDescriptorByName(protoreflect.FullName(name))
	if err != nil {
		return nil
	}
	service, isService := desc.(protoreflect.ServiceDescriptor)
	if !isService {
		return nil
	}
	return service.Methods().ByName(protoreflect.Name(member))
}

const (
	formBinary = "Protobuf"
	formJSON   = "ProtoJson"
)

// errPanic is a fault of the library. In protobuf-go 1.36.12 a map entry that
// has its key once in the right encoding and once more in a wrong one is such.
var errPanic = errors.New("the library panics")

// read decodes a body into an empty message. Fields that the message does not
// declare are left out of a binary one. In JSON they are an error, unless
// lenient.
func (s *schema) read(form string, body []byte, into *dynamicpb.Message, lenient bool) (err error) {
	defer func() {
		if fault := recover(); fault != nil {
			err = fmt.Errorf("%w: %v", errPanic, fault)
		}
	}()
	switch form {
	case formBinary:
		return proto.UnmarshalOptions{Resolver: s.types, DiscardUnknown: true}.Unmarshal(body, into)
	case formJSON:
		return protojson.UnmarshalOptions{Resolver: s.types, DiscardUnknown: lenient}.Unmarshal(body, into)
	}
	return fmt.Errorf("unknown encoding %q", form)
}

// shown is a message as this peer reads it, to print beside a difference.
func shown(message proto.Message) value {
	return text(message.ProtoReflect().Interface().(fmt.Stringer).String())
}
