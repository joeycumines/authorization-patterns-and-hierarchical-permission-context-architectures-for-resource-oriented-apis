package authz_test

import (
	"context"
	"fmt"
	"slices"
	"strings"
	"testing"

	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"
	"google.golang.org/protobuf/types/dynamicpb"

	"example.com/authz"
	"example.com/authz/authzv1"
)

const (
	fiction = "branches/north/shelves/fiction"
	emma    = fiction + "/books/emma"
	dracula = fiction + "/books/dracula"
	heir    = fiction + "/books/heir"
)

// deleting returns descriptors of a library where a delete can name a successor,
// some books can be deleted at once, and there is a permission for shelves, which
// makes them resources of the API.
func deleting(t *testing.T) *descriptorpb.FileDescriptorSet {
	t.Helper()
	d := draft{t, descriptorSet(t)}
	field := func(like *descriptorpb.FieldDescriptorProto, name string, number int32) *descriptorpb.FieldDescriptorProto {
		made := proto.CloneOf(like)
		made.Name, made.JsonName, made.Number = new(name), nil, new(number)
		return made
	}
	single, flag := d.message("DeleteBookRequest"), d.field("DeleteBookRequest", "allow_missing")
	single.Field = append(single.Field, field(d.field("DeleteBookRequest", "name"), "successor", 3))
	batch := proto.CloneOf(d.message("BatchUpdateBooksRequest"))
	batch.Name = new("BatchDeleteBooksRequest")
	batch.Field = []*descriptorpb.FieldDescriptorProto{
		d.field("BatchUpdateBooksRequest", "parent"),
		proto.CloneOf(d.field("BatchUpdateBooksRequest", "requests")),
		field(flag, "allow_missing", 3),
		field(flag, "return_partial_success", 4),
	}
	batch.Field[1].TypeName = new(".library.v1.DeleteBookRequest")
	inspected := proto.CloneOf(d.message("GetBookRequest"))
	inspected.Name = new("InspectShelfRequest")
	proto.SetExtension(inspected.Field[0].Options, annotations.E_ResourceReference, &annotations.ResourceReference{Type: "library.example/Shelf"})
	for _, file := range d.set.File {
		if slices.Contains(file.MessageType, single) {
			file.MessageType = append(file.MessageType, batch, inspected)
		}
	}
	for name, like := range map[string]string{"BatchDeleteBooks": "LendBooks", "InspectShelf": "WatchBook"} {
		method := proto.CloneOf(d.method(like))
		method.Name, method.InputType = new(name), new(".library.v1."+name+"Request")
		d.service().Method = append(d.service().Method, method)
	}
	d.declare("InspectShelf", requires(authzv1.Requirement_READ, "inspect", "name"))
	for name, prefix := range map[string]string{"DeleteBook": "", "BatchDeleteBooks": "requests[]."} {
		declaration := requires(authzv1.Requirement_DELETE, "delete", prefix+"name")
		link := requires(authzv1.Requirement_EXECUTE, "link", prefix+"successor")
		declaration.Requirements = append(declaration.Requirements, link.Requirements...)
		d.declare(name, declaration)
	}
	return d.set
}

// shelf has every book and shelf that it is asked for, but for some.
type shelf struct{ gone []authz.Name }

func (s shelf) Find(_ context.Context, names []authz.Name, _ []string) (rows []authz.Row, _ error) {
	for _, name := range names {
		if !slices.Contains(s.gone, name) {
			rows = append(rows, authz.Row{Name: name})
		}
	}
	return rows, nil
}

func (s shelf) Match(context.Context, authz.Pattern, []string) ([]authz.Row, error) { return nil, nil }

// A resource that is missing comes before whatever else is wrong with a request,
// or with an item of a partial batch (§4.3). If nothing else is, the engine tells
// only of what the method acts on, and the handler finds the rest.
func TestMissingBeforeInvalid(t *testing.T) {
	set := deleting(t)
	in, err := authz.Interpret(set, "library.v1.LibraryService", optionPackage)
	if err != nil {
		t.Fatal(err)
	}
	files, err := protodesc.NewFiles(set)
	if err != nil {
		t.Fatal(err)
	}
	engine := newEngine(t, in, &authz.Policy{})
	everything := authz.Grant{Selectors: slices.Concat(class(authz.Create), class(authz.Delete), class(authz.Execute))}
	all := holding(everything)
	most := holding(everything, authz.Grant{Scope: dracula, Selectors: class(authz.Delete), Forbid: true})
	one := func(name, more string) string {
		return fmt.Sprintf(`{"name": %q, "successor": %q%s}`, name, heir, more)
	}
	some := func(more string, items ...string) string {
		return fmt.Sprintf(`{"parent": %q, "requests": [%s]%s}`, fiction, strings.Join(items, ","), more)
	}
	create := func(id string) string { return fmt.Sprintf(`{"parent": %q, "book": {}, "bookId": %q}`, fiction, id) }
	const may, partial = `, "allowMissing": true`, `, "returnPartialSuccess": true`
	twice := some("", one(emma, ""), one(emma, ""))
	for about, c := range map[string]struct {
		caller  *authz.Caller
		rpc     string
		request string
		gone    authz.Name
		want    string
	}{
		"a valid ID":                        {all, "CreateBook", create("new"), fiction, "OK"},
		"an ID that is none":                {all, "CreateBook", create("a/b"), "", "InvalidArgument"},
		"such an ID on no shelf":            {all, "CreateBook", create("a/b"), fiction, "NotFound"},
		"no book":                           {all, "DeleteBook", one(emma, ""), emma, "NotFound"},
		"no book, which is fine":            {all, "DeleteBook", one(emma, may), emma, "OK"},
		"no successor":                      {all, "DeleteBook", one(emma, ""), heir, "OK"},
		"a batch without a book":            {all, "BatchDeleteBooks", some("", one(emma, ""), one(dracula, "")), dracula, "NotFound"},
		"fine for the item":                 {all, "BatchDeleteBooks", some("", one(emma, ""), one(dracula, may)), dracula, "OK"},
		"fine for another item":             {all, "BatchDeleteBooks", some("", one(emma, may), one(dracula, "")), dracula, "NotFound"},
		"fine for the batch":                {all, "BatchDeleteBooks", some(may, one(emma, ""), one(dracula, "")), dracula, "OK"},
		"a batch without a successor":       {all, "BatchDeleteBooks", some("", one(emma, "")), heir, "OK"},
		"a book twice":                      {all, "BatchDeleteBooks", twice, "", "InvalidArgument"},
		"twice, and it is missing":          {all, "BatchDeleteBooks", twice, emma, "NotFound"},
		"twice, and that is fine":           {all, "BatchDeleteBooks", some(may, one(emma, ""), one(emma, "")), emma, "InvalidArgument"},
		"twice, without a successor":        {all, "BatchDeleteBooks", twice, heir, "NotFound"},
		"twice, and no shelf":               {all, "BatchDeleteBooks", twice, fiction, "NotFound"},
		"twice, and a shelf not to know of": {most, "BatchDeleteBooks", twice, fiction, "InvalidArgument"},
		"nothing":                           {all, "BatchDeleteBooks", some(""), "", "InvalidArgument"},
		"nothing, and no shelf":             {all, "BatchDeleteBooks", some(""), fiction, "NotFound"},
		"a partial batch": {
			all, "BatchDeleteBooks", some(partial, one(emma, ""), one(emma, ""), one(dracula, "")), "", "InvalidArgument InvalidArgument OK",
		},
		"a partial batch without a successor": {
			all, "BatchDeleteBooks", some(partial, one(emma, ""), one(emma, ""), one(dracula, "")), heir, "NotFound NotFound OK",
		},
		"a partial batch without a book": {
			all, "BatchDeleteBooks", some(partial, one(emma, ""), one(dracula, "")), emma, "NotFound OK",
		},
		"a partial batch without a book, which is fine": {
			all, "BatchDeleteBooks", some(partial, one(emma, may), one(dracula, "")), emma, "OK OK",
		},
	} {
		t.Run(about, func(t *testing.T) {
			descriptor, err := files.FindDescriptorByName(protoreflect.FullName("library.v1." + c.rpc + "Request"))
			if err != nil {
				t.Fatal(err)
			}
			request := dynamicpb.NewMessage(descriptor.(protoreflect.MessageDescriptor))
			if err := protojson.Unmarshal([]byte(c.request), request); err != nil {
				t.Fatal(err)
			}
			call, err := engine.Authorize(t.Context(), c.caller, "library.v1.LibraryService/"+c.rpc, request)
			if err == nil {
				err = call.Settle(t.Context(), shelf{[]authz.Name{c.gone}})
			}
			got := codeOf(err).String()
			if strings.Contains(c.request, partial) {
				var items []string
				for i := range strings.Count(c.request, `"name"`) {
					items = append(items, codeOf(asError(call.Failed()[i])).String())
				}
				got = strings.Join(items, " ")
			}
			if got != c.want {
				t.Errorf("got %s, want %s", got, c.want)
			}
		})
	}
}

// A handler that looks for its resource by itself need not settle a call that
// depends on nothing stored.
func TestHandlersThatDoNotSettle(t *testing.T) {
	in, _ := library(t)
	opts := []authz.EngineOption{
		authz.WithPredicates("book_owner"),
		authz.WithSettling("library.v1.LibraryService/SearchBooks", "library.v1.LibraryService/LendBooks", "library.v1.LibraryService/BatchGetBooks"),
	}
	for _, name := range []string{"operation_creator", "book_importer", "author_or_editor", "branch_controller"} {
		opts = append(opts, authz.WithHandlerPolicy(name, denyAll))
	}
	engine, err := authz.New(in, &authz.Policy{}, opts...)
	if err != nil {
		t.Fatal(err)
	}
	callers := map[string]*authz.Caller{
		"all":       holding(authz.Grant{Selectors: slices.Concat(class(authz.Read), class(authz.Create), class(authz.Update))}),
		"her books": holding(authz.Grant{Selectors: class(authz.Update), When: "book_owner"}),
		"nobody":    holding(),
	}
	update := message(t, "library.v1.UpdateBookRequest", fmt.Sprintf(`{"book": {"name": %q}, "updateMask": "title"}`, emma))
	create := func(id string) proto.Message {
		return message(t, "library.v1.CreateBookRequest", fmt.Sprintf(`{"parent": %q, "book": {}, "bookId": %q}`, fiction, id))
	}
	for _, c := range []struct {
		caller  string
		rpc     string
		request proto.Message
		want    codes.Code
	}{
		{"all", "GetBook", message(t, "library.v1.GetBookRequest", fmt.Sprintf(`{"name": %q}`, emma)), codes.OK},
		{"all", "UpdateBook", update, codes.OK},
		{"all", "CreateBook", create("new"), codes.OK},
		{"all", "CreateBook", create("a/b"), codes.InvalidArgument},
		{"her books", "UpdateBook", update, codes.PermissionDenied},
		{"nobody", "UpdateBook", update, codes.PermissionDenied},
	} {
		call, err := engine.Authorize(t.Context(), callers[c.caller], "library.v1.LibraryService/"+c.rpc, c.request)
		if got := codeOf(err); got != c.want || err == nil && !call.Settled() {
			t.Errorf("%s, %s: got %v, want %v and settled", c.caller, c.rpc, err, c.want)
		}
	}
}

func codeOf(err error) codes.Code {
	if err == nil {
		return codes.OK
	}
	return err.(*authz.Error).Code
}

func asError(err *authz.Error) error {
	if err == nil {
		return nil
	}
	return err
}
