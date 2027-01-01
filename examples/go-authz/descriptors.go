package authz

import (
	"errors"
	"fmt"
	"iter"
	"slices"
	"strings"

	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/reflect/protoregistry"
	"google.golang.org/protobuf/types/descriptorpb"

	"example.com/authz/authzv1"
)

// declarations reads options and types from a descriptor set.
type declarations struct {
	files    *protoregistry.Files
	services []protoreflect.ServiceDescriptor
	messages []protoreflect.MessageDescriptor
	// defined are the resources that whole files declare, for other packages.
	defined []*Resource
	invalid []error
	method  protowire.Number
	service protowire.Number
	field   protowire.Number
}

// readDescriptors finds the options of the package, which can be an
// organization's own copy of authz.v1 with numbers of its own.
func readDescriptors(set *descriptorpb.FileDescriptorSet, options string) (*declarations, error) {
	files, err := protodesc.NewFiles(set)
	if err != nil {
		return nil, err
	}
	d := &declarations{files: files}
	number := func(name string, extendee protoreflect.FullName) protowire.Number {
		found, err := files.FindDescriptorByName(protoreflect.FullName(options + "." + name))
		if err != nil {
			return 0
		}
		extension, ok := found.(protoreflect.ExtensionDescriptor)
		if !ok || !extension.IsExtension() || extension.ContainingMessage().FullName() != extendee {
			return 0
		}
		return extension.Number()
	}
	d.method = number("method", "google.protobuf.MethodOptions")
	d.service = number("service", "google.protobuf.ServiceOptions")
	d.field = number("field", "google.protobuf.FieldOptions")
	if d.method == 0 || d.service == 0 {
		return nil, fmt.Errorf("package %s has no authorization options", options)
	}
	for _, file := range set.GetFile() {
		// These describe descriptors. An API never sends one.
		if file.GetName() == "google/protobuf/descriptor.proto" {
			continue
		}
		read, err := files.FindFileByPath(file.GetName())
		if err != nil {
			return nil, err
		}
		for service := range descriptors(read.Services()) {
			d.services = append(d.services, service)
		}
		// From the outside in.
		queue := slices.Collect(descriptors(read.Messages()))
		for i := 0; i < len(queue); i++ {
			queue = slices.AppendSeq(queue, descriptors(queue[i].Messages()))
		}
		d.messages = append(d.messages, queue...)
		for _, option := range proto.GetExtension(read.Options(), annotations.E_ResourceDefinition).([]*annotations.ResourceDescriptor) {
			if resource := d.resource(option, ""); resource != nil {
				d.defined = append(d.defined, resource)
			}
		}
	}
	return d, nil
}

// resource returns nil for one that no API can declare a permission on.
func (d *declarations) resource(option *annotations.ResourceDescriptor, message protoreflect.FullName) *Resource {
	if !isType(option.GetType()) || len(option.GetPattern()) == 0 {
		return nil
	}
	r := &Resource{Type: option.GetType(), Plural: option.GetPlural(), NameField: option.GetNameField(), Message: message}
	if r.NameField == "" {
		r.NameField = "name"
	}
	for _, text := range option.GetPattern() {
		pattern, err := ParsePattern(text)
		if err != nil {
			return nil
		}
		r.Patterns = append(r.Patterns, pattern)
	}
	return r
}

func (d *declarations) resourceOf(message protoreflect.MessageDescriptor) *Resource {
	if !proto.HasExtension(message.Options(), annotations.E_Resource) {
		return nil
	}
	option := proto.GetExtension(message.Options(), annotations.E_Resource).(*annotations.ResourceDescriptor)
	return d.resource(option, message.FullName())
}

// resourcesOf returns the resources that a package declares as messages.
func (d *declarations) resourcesOf(owner protoreflect.FullName) []*Resource {
	var found []*Resource
	for _, message := range d.messages {
		if message.ParentFile().Package() == owner {
			if resource := d.resourceOf(message); resource != nil {
				found = append(found, resource)
			}
		}
	}
	return found
}

func (d *declarations) serviceNamed(name string) protoreflect.ServiceDescriptor {
	for _, service := range d.services {
		if string(service.FullName()) == name {
			return service
		}
	}
	return nil
}

// errUnknownField is about an option that a newer version could have filled,
// for example with one more requirement. Nothing can be said about it.
var errUnknownField = errors.New("the option has a field that is not known")

// option reads the option with this number, by its encoding, so that it does
// not matter which types the organization generated for it.
func option[T proto.Message](from proto.Message, number protowire.Number, into T) (T, bool, error) {
	var none T
	if number == 0 || !from.ProtoReflect().IsValid() {
		return none, false, nil
	}
	encoded, err := proto.Marshal(from)
	if err != nil {
		return none, false, err
	}
	found := false
	for len(encoded) > 0 {
		field, wire, n := protowire.ConsumeTag(encoded)
		if n < 0 {
			return none, false, protowire.ParseError(n)
		}
		size := protowire.ConsumeFieldValue(field, wire, encoded[n:])
		if size < 0 {
			return none, false, protowire.ParseError(size)
		}
		if field == number {
			value, m := protowire.ConsumeBytes(encoded[n:])
			if found || wire != protowire.BytesType || m < 0 {
				return none, true, errors.New("the option is not one message")
			}
			found = true
			if err := proto.Unmarshal(value, into); err != nil {
				return none, true, err
			}
		}
		encoded = encoded[n+size:]
	}
	if found && hasUnknown(into.ProtoReflect()) {
		return none, true, errUnknownField
	}
	return into, found, nil
}

func hasUnknown(message protoreflect.Message) bool {
	if len(message.GetUnknown()) > 0 {
		return true
	}
	unknown := false
	message.Range(func(field protoreflect.FieldDescriptor, value protoreflect.Value) bool {
		switch {
		case field.Message() == nil:
		case field.IsList():
			for i := range value.List().Len() {
				unknown = unknown || hasUnknown(value.List().Get(i).Message())
			}
		default:
			unknown = unknown || hasUnknown(value.Message())
		}
		return !unknown
	})
	return unknown
}

// serviceAuthz returns nil for a service without the option.
func (d *declarations) serviceAuthz(service protoreflect.ServiceDescriptor) *authzv1.ServiceAuthz {
	authz, found, err := option(service.Options(), d.service, &authzv1.ServiceAuthz{})
	if err != nil {
		d.invalid = append(d.invalid, fmt.Errorf("%s: %w", service.FullName(), err))
	}
	if !found || err != nil {
		return nil
	}
	return authz
}

// apiOf returns the logical service, as stated or by the types of its
// resources.
func (d *declarations) apiOf(service protoreflect.ServiceDescriptor) string {
	if stated := d.serviceAuthz(service).GetApiService(); stated != "" {
		return stated
	}
	return d.derivedAPI(service)
}

func (d *declarations) derivedAPI(service protoreflect.ServiceDescriptor) string {
	name := ""
	for _, resource := range d.resourcesOf(service.ParentFile().Package()) {
		prefix, _, _ := strings.Cut(resource.Type, "/")
		if name != "" && prefix != name {
			return ""
		}
		name = prefix
	}
	return name
}

// reference is what an annotation says that a field names.
type reference struct {
	resource string
	isParent bool
}

func (d *declarations) referenceOf(field protoreflect.FieldDescriptor) reference {
	if field == nil || !proto.HasExtension(field.Options(), annotations.E_ResourceReference) {
		return reference{}
	}
	stated := proto.GetExtension(field.Options(), annotations.E_ResourceReference).(*annotations.ResourceReference)
	if stated.GetType() != "" && stated.GetChildType() != "" {
		d.invalid = append(d.invalid, fmt.Errorf("%s: it names a resource and a parent", field.FullName()))
	}
	if stated.GetType() != "" {
		return reference{resource: stated.GetType()}
	}
	return reference{resource: stated.GetChildType(), isParent: true}
}

func behaves(field protoreflect.FieldDescriptor, behaviors ...annotations.FieldBehavior) bool {
	stated := proto.GetExtension(field.Options(), annotations.E_FieldBehavior).([]annotations.FieldBehavior)
	return slices.ContainsFunc(stated, func(b annotations.FieldBehavior) bool { return slices.Contains(behaviors, b) })
}

func isText(field protoreflect.FieldDescriptor) bool {
	return field != nil && field.Kind() == protoreflect.StringKind && !field.IsList()
}

func isFlag(field protoreflect.FieldDescriptor) bool {
	return field != nil && field.Kind() == protoreflect.BoolKind && !field.IsList()
}

func isMessage(field protoreflect.FieldDescriptor) bool {
	return field != nil && field.Message() != nil && !field.IsList() && !field.IsMap()
}

func isMessageList(field protoreflect.FieldDescriptor) bool {
	return field != nil && field.Message() != nil && field.IsList()
}

func fieldOf(message protoreflect.MessageDescriptor, name string) protoreflect.FieldDescriptor {
	return message.Fields().ByName(protoreflect.Name(name))
}

// realOneof returns the oneof of a field. The one that protobuf adds to an
// optional field does not count.
func realOneof(field protoreflect.FieldDescriptor) string {
	oneof := field.ContainingOneof()
	if oneof == nil || oneof.IsSynthetic() {
		return ""
	}
	return string(oneof.Name())
}

// descriptors iterates over a list of descriptors in the order of the file.
func descriptors[D any](list interface {
	Len() int
	Get(int) D
}) iter.Seq[D] {
	return func(yield func(D) bool) {
		for i := range list.Len() {
			if !yield(list.Get(i)) {
				return
			}
		}
	}
}

// Compiled returns the descriptors of a file and, before each, of all that it
// imports. A program that interprets its own cannot serve any other version.
func Compiled(file protoreflect.FileDescriptor) *descriptorpb.FileDescriptorSet {
	set := &descriptorpb.FileDescriptorSet{}
	seen := map[string]bool{}
	var add func(protoreflect.FileDescriptor)
	add = func(file protoreflect.FileDescriptor) {
		if seen[file.Path()] {
			return
		}
		seen[file.Path()] = true
		for i := range file.Imports().Len() {
			add(file.Imports().Get(i))
		}
		set.File = append(set.File, protodesc.ToFileDescriptorProto(file))
	}
	add(file)
	return set
}
