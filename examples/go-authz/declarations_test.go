package authz_test

import (
	"strings"
	"testing"

	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"

	"example.com/authz"
	"example.com/authz/authzv1"
)

// optionPackage is where the library has its own copy of the options.
const optionPackage = "library.options.v1"

// draft is the library's descriptors, for a test to spoil.
type draft struct {
	*testing.T
	set *descriptorpb.FileDescriptorSet
}

func (d draft) service() *descriptorpb.ServiceDescriptorProto {
	for _, file := range d.set.File {
		for _, service := range file.Service {
			if service.GetName() == "LibraryService" {
				return service
			}
		}
	}
	d.Fatal("no such service")
	return nil
}

func (d draft) method(name string) *descriptorpb.MethodDescriptorProto {
	d.Helper()
	for _, method := range d.service().Method {
		if method.GetName() == name {
			return method
		}
	}
	d.Fatal("no method ", name)
	return nil
}

func (d draft) message(name string) *descriptorpb.DescriptorProto {
	d.Helper()
	for _, file := range d.set.File {
		for _, message := range file.MessageType {
			if file.GetPackage() == "library.v1" && message.GetName() == name {
				return message
			}
		}
	}
	d.Fatal("no message ", name)
	return nil
}

func (d draft) field(message, name string) *descriptorpb.FieldDescriptorProto {
	d.Helper()
	for _, field := range d.message(message).Field {
		if field.GetName() == name {
			return field
		}
	}
	d.Fatal("no field ", name)
	return nil
}

func (d draft) resource(message string) *annotations.ResourceDescriptor {
	d.Helper()
	return proto.GetExtension(d.message(message).Options, annotations.E_Resource).(*annotations.ResourceDescriptor)
}

// number returns that of an option in the library's own copy of authz.v1.
func (d draft) number(name string) protowire.Number {
	d.Helper()
	for _, file := range d.set.File {
		for _, extension := range file.Extension {
			if file.GetPackage() == optionPackage && extension.GetName() == name {
				return protowire.Number(extension.GetNumber())
			}
		}
	}
	d.Fatal("no option ", name)
	return 0
}

// option reads an option of which no type is linked here, so that it is among
// the unknown fields.
func (d draft) option(name string, from, into proto.Message) {
	d.Helper()
	d.fields(name, from, func(value []byte) {
		if err := proto.Unmarshal(value, into); err != nil {
			d.Fatal(err)
		}
	})
}

// setOption replaces an option, or removes it if the value is nil.
func (d draft) setOption(name string, of, value proto.Message) {
	d.Helper()
	rest := d.fields(name, of, func([]byte) {})
	if value != nil {
		encoded, err := proto.Marshal(value)
		if err != nil {
			d.Fatal(err)
		}
		rest = protowire.AppendBytes(protowire.AppendTag(rest, d.number(name), protowire.BytesType), encoded)
	}
	of.ProtoReflect().SetUnknown(rest)
}

// fields returns the unknown fields of some options without one of them.
func (d draft) fields(name string, of proto.Message, found func(value []byte)) (rest []byte) {
	d.Helper()
	number, unknown := d.number(name), of.ProtoReflect().GetUnknown()
	for len(unknown) > 0 {
		field, _, n := protowire.ConsumeField(unknown)
		if n < 0 {
			d.Fatal(protowire.ParseError(n))
		}
		if field == number {
			_, _, tag := protowire.ConsumeTag(unknown)
			value, _ := protowire.ConsumeBytes(unknown[tag:])
			found(value)
		} else {
			rest = append(rest, unknown[:n]...)
		}
		unknown = unknown[n:]
	}
	return rest
}

// declaration returns what a method declares now.
func (d draft) declaration(method string) *authzv1.MethodAuthz {
	d.Helper()
	declaration := &authzv1.MethodAuthz{}
	d.option("method", d.method(method).Options, declaration)
	return declaration
}

func (d draft) declare(method string, declaration *authzv1.MethodAuthz) {
	d.Helper()
	d.setOption("method", d.method(method).Options, declaration)
}

func (d draft) changeService(change func(*authzv1.ServiceAuthz)) {
	d.Helper()
	declaration := &authzv1.ServiceAuthz{}
	d.option("service", d.service().Options, declaration)
	change(declaration)
	d.setOption("service", d.service().Options, declaration)
}

func (d draft) guard(message, field string, guard *authzv1.FieldAuthz) {
	d.Helper()
	d.setOption("field", d.field(message, field).Options, guard)
}

// requires is a declaration with one requirement.
func requires(class authzv1.Requirement_AccessClass, operation, field string) *authzv1.MethodAuthz {
	return &authzv1.MethodAuthz{Requirements: []*authzv1.Requirement{{
		AccessClass: class, Operation: operation, Target: &authzv1.Requirement_TargetField{TargetField: field},
	}}}
}

// Each change breaks one rule of §4.2, and the interpreter names it.
func TestRefusedDeclarations(t *testing.T) {
	const get, read = "GetBook", authzv1.Requirement_READ
	for about, spoiled := range map[string]struct {
		spoil func(draft)
		want  string
	}{
		"a method of a required service without a declaration": {
			func(d draft) { d.setOption("method", d.method(get).Options, nil) },
			"LibraryService/GetBook: a required service must declare it",
		},
		"an RPC of an imported service that is not listed": {
			func(d draft) {
				d.changeService(func(s *authzv1.ServiceAuthz) { s.ImportedMethods = s.ImportedMethods[1:] })
			},
			"the API implements the service and does not declare this RPC",
		},
		"an import of an RPC that does not exist": {
			func(d draft) {
				d.changeService(func(s *authzv1.ServiceAuthz) { s.ImportedMethods[0].Method = "google.longrunning.Operations/Zap" })
			},
			"google.longrunning.Operations/Zap: there is no such RPC to import",
		},
		"the same import twice": {
			func(d draft) {
				d.changeService(func(s *authzv1.ServiceAuthz) { s.ImportedMethods = append(s.ImportedMethods, s.ImportedMethods[0]) })
			},
			"imports it twice",
		},
		"a standard form with a requirement": {
			func(d draft) {
				declaration := requires(read, "get", "name")
				declaration.Form = &authzv1.MethodAuthz_Standard{Standard: &authzv1.Standard{}}
				d.declare(get, declaration)
			},
			"a standard method declares nothing else",
		},
		"a handler policy with a requirement": {
			func(d draft) {
				declaration := requires(read, "get", "name")
				declaration.Form = &authzv1.MethodAuthz_HandlerPolicy{HandlerPolicy: "p"}
				d.declare(get, declaration)
			},
			"a handler policy stands alone",
		},
		"a standard form on another method": {
			func(d draft) {
				d.declare("MoveBook", &authzv1.MethodAuthz{Form: &authzv1.MethodAuthz_Standard{Standard: &authzv1.Standard{}}})
			},
			"MoveBook: it is not a standard method",
		},
		"no requirement": {
			func(d draft) { d.declare(get, &authzv1.MethodAuthz{}) },
			"it needs a requirement or a policy",
		},
		"only requirements with a condition": {
			func(d draft) {
				declaration := requires(authzv1.Requirement_UPDATE, "update", "book.name")
				declaration.Requirements[0].Condition = "validate_only"
				d.declare("UpdateBook", declaration)
			},
			"need something whatever it holds",
		},
		"a condition that is no flag": {
			func(d draft) {
				declaration := d.declaration("MoveBook")
				declaration.Requirements[1].Condition = "name"
				d.declare("MoveBook", declaration)
			},
			"name is not a boolean field of the request",
		},
		"a requirement without a class": {
			func(d draft) { d.declare(get, requires(0, "get", "name")) },
			"a permission needs an operation and an access class",
		},
		"one permission with two classes": {
			func(d draft) { d.declare(get, requires(authzv1.Requirement_UPDATE, "get", "name")) },
			"books.get: two declarations of the permission differ",
		},
		"a target that is no field": {
			func(d draft) { d.declare(get, requires(read, "get", "title")) },
			`"title" is not a field with a name`,
		},
		"a target of another type": {
			func(d draft) {
				declaration := requires(read, "get", "name")
				declaration.Requirements[0].ResourceType = "library.example/Author"
				d.declare(get, declaration)
			},
			`"name" names no resource of the type "library.example/Author"`,
		},
		"a resource without a plural": {
			func(d draft) { d.resource("Author").Plural = "" },
			`library.example/Author: "" is not a plural`,
		},
		"a wildcard for a write": {
			func(d draft) {
				declaration := requires(authzv1.Requirement_DELETE, "delete", "name")
				declaration.Requirements[0].WildcardVariables = []string{"shelf"}
				d.declare("DeleteBook", declaration)
			},
			"only the one target of a read can be a wildcard",
		},
		"a wildcard that is no variable of a parent": {
			func(d draft) {
				d.declare("ListBooks", &authzv1.MethodAuthz{Form: &authzv1.MethodAuthz_Standard{
					Standard: &authzv1.Standard{WildcardVariables: []string{"book"}},
				}})
			},
			`"book" is not a variable of a parent`,
		},
		"a write that says it has no effect": {
			func(d draft) {
				d.method("DeleteBook").Options.IdempotencyLevel = descriptorpb.MethodOptions_NO_SIDE_EFFECTS.Enum()
			},
			"it changes something, so it has side effects",
		},
		"an item filter that nothing declares": {
			func(d draft) {
				declaration := d.declaration("SearchBooks")
				declaration.ItemFilter = "peek"
				d.declare("SearchBooks", declaration)
			},
			`"peek" is not a permission to read an item`,
		},
		"a guard without an operation": {
			func(d draft) {
				d.guard("Book", "owner", &authzv1.FieldAuthz{AccessClass: authzv1.FieldAuthz_ADMIN})
			},
			"library.v1.Book.owner: a guard needs an operation and an access class",
		},
		"a guard on a field that only the server writes": {
			func(d draft) {
				d.guard("Book", "create_time", &authzv1.FieldAuthz{AccessClass: authzv1.FieldAuthz_ADMIN, Operation: "setTime"})
			},
			"library.v1.Book.create_time: ",
		},
		"another name of the API": {
			func(d draft) { d.changeService(func(s *authzv1.ServiceAuthz) { s.ApiService = "museum.example" }) },
			"it states the API museum.example, and its resources are of library.example",
		},
		"a pattern that is not valid": {
			func(d draft) { d.resource("Book").Pattern[0] = "branches/{branch}/books/fixed" },
			"library.v1.Book: its type or a pattern of it is not valid",
		},
		"two patterns that share a name": {
			func(d draft) {
				r := d.resource("Book")
				r.Pattern = append(r.Pattern, "branches/{b}/shelves/{s}/books/{x}")
			},
			"and another pattern share a name",
		},
		"a plural that is not one": {
			func(d draft) { d.resource("Book").Plural = "Many books" },
			`library.example/Book: "Many books" is not a plural`,
		},
	} {
		t.Run(about, func(t *testing.T) {
			set := descriptorSet(t)
			spoiled.spoil(draft{t, set})
			_, err := authz.Interpret(set, "library.v1.LibraryService", optionPackage)
			if err == nil || !strings.Contains(err.Error(), spoiled.want) {
				t.Errorf("got %v, want %s", err, spoiled.want)
			}
		})
	}
}

func TestDescriptorsWithoutTheAPI(t *testing.T) {
	for _, names := range [][2]string{
		{"library.v1.Other", "library.options.v1"},
		{"library.v1.LibraryService", "other.v1"},
	} {
		if _, err := authz.Interpret(descriptorSet(t), names[0], names[1]); err == nil {
			t.Errorf("%v: got no error", names)
		}
	}
}
