package main

import (
	"bytes"
	"errors"
	"regexp"
	"slices"
	"strings"

	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/dynamicpb"
)

// wildcardMask is the library's refusal of a mask with the `*` that AIP-134 has
// for a whole resource, and AIP-161 for each part of a collection.
var wildcardMask = regexp.MustCompile(`google.protobuf.FieldMask.paths contains invalid path: "([^"]*\.)?\*(\.[^"]*)?"$`)

// inAny reports a body with an Any. The crate does not read what one holds.
func inAny(body []byte) bool { return bytes.Contains(body, []byte(`"@type"`)) }

// body checks that a request the crate has a plan for is one that the library
// reads, and that both see the same fields in what it writes.
func (s *schema) body(call, said value) value {
	if call.is("request::EncodedCall::as_call") {
		call = call.arg(0)
	}
	method := s.method(string(call.arg(0).text))
	plans := said.find("Plan")
	if method == nil || len(plans) == 0 {
		return unstated
	}
	request := dynamicpb.NewMessage(method.Input())
	if err := s.read(call.arg(1).name, call.arg(2).text, request, false); err != nil {
		if inAny(call.arg(2).text) || errors.Is(err, errPanic) || lenient.MatchString(err.Error()) || wildcardMask.MatchString(err.Error()) {
			return unstated
		}
		return refused(said, err.Error())
	}
	if undeclared(request) {
		return unstated
	}
	for _, write := range plans[0].find("WriteSelection") {
		if listed := write.arg(2); listed.is("some") {
			want := populated(written(request, write))
			got := each(listed.arg(0), func(path value) string { return string(path.text) })
			slices.Sort(got)
			if !slices.Equal(want, got) {
				paths := value{kind: kindList}
				for _, path := range want {
					paths.args = append(paths.args, text(path))
				}
				return ok(con("populated", write.arg(1), paths))
			}
		}
	}
	return ok(unstated)
}

// undeclared reports a closed enum with a number that it does not declare. Such
// a field is unset, but the library takes every enum for an open one
// (protobuf.dev/programming-guides/enum).
func undeclared(message protoreflect.Message) bool {
	found := false
	message.Range(func(field protoreflect.FieldDescriptor, part protoreflect.Value) bool {
		one := func(field protoreflect.FieldDescriptor, part protoreflect.Value) {
			if enum := field.Enum(); enum != nil {
				found = found || enum.IsClosed() && enum.Values().ByNumber(part.Enum()) == nil
			} else if field.Message() != nil {
				found = found || undeclared(part.Message())
			}
		}
		switch {
		case field.IsMap():
			part.Map().Range(func(_ protoreflect.MapKey, part protoreflect.Value) bool {
				one(field.MapValue(), part)
				return !found
			})
		case field.IsList():
			for i := range part.List().Len() {
				one(field, part.List().Get(i))
			}
		default:
			one(field, part)
		}
		return !found
	})
	return found
}

// written is the resource that a write carries, or nil if there is none. Its
// body is a path to it, such as `requests[].widget`, where a batch has one for
// each item.
func written(request protoreflect.Message, write value) protoreflect.Message {
	for part := range strings.SplitSeq(string(write.arg(1).text), ".") {
		name, repeated := strings.CutSuffix(part, "[]")
		field := request.Descriptor().Fields().ByName(protoreflect.Name(name))
		if field == nil || !request.Has(field) {
			return nil
		}
		if !repeated {
			request = request.Get(field).Message()
			continue
		}
		items, at := request.Get(field).List(), number[int64](write.arg(0).arg(0), 64)
		if at >= int64(items.Len()) {
			return nil
		}
		request = items.Get(int(at)).Message()
	}
	return request
}

// populated lists the fields that a write sets, in order (§4.5): a message by
// the fields within it, and a collection as a whole. An empty message sets
// nothing, unless it is the member of a oneof.
func populated(message protoreflect.Message) []string {
	var paths []string
	if message == nil {
		return paths
	}
	named := nameField(message.Descriptor())
	message.Range(func(field protoreflect.FieldDescriptor, part protoreflect.Value) bool {
		name := string(field.Name())
		if name == named || ignored(field) {
			return true
		}
		if field.Message() == nil || field.IsList() || field.IsMap() {
			paths = append(paths, name)
			return true
		}
		empty := true
		part.Message().Range(func(protoreflect.FieldDescriptor, protoreflect.Value) bool {
			empty = false
			return false
		})
		if oneof := field.ContainingOneof(); empty && oneof != nil && !oneof.IsSynthetic() {
			paths = append(paths, name)
		}
		for _, inner := range populated(part.Message()) {
			paths = append(paths, name+"."+inner)
		}
		return true
	})
	slices.Sort(paths)
	return paths
}

// nameField is the field that holds the name of a resource (AIP-123).
func nameField(message protoreflect.MessageDescriptor) string {
	resource, _ := proto.GetExtension(message.Options(), annotations.E_Resource).(*annotations.ResourceDescriptor)
	switch {
	case resource == nil:
		return ""
	case resource.NameField != "":
		return resource.NameField
	}
	return "name"
}

// ignored reports a field that no caller writes (AIP-203).
func ignored(field protoreflect.FieldDescriptor) bool {
	behavior, _ := proto.GetExtension(field.Options(), annotations.E_FieldBehavior).([]annotations.FieldBehavior)
	return slices.Contains(behavior, annotations.FieldBehavior_OUTPUT_ONLY) || slices.Contains(behavior, annotations.FieldBehavior_IDENTIFIER)
}
