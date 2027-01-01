package authz_test

import (
	"context"
	"fmt"
	"log"
	"os"
	"time"

	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"

	"example.com/authz"
)

// member is what an identity provider says of somebody, in its own words.
type member struct {
	Name       string
	Branch     string
	Title      string
	HasKeycard bool
}

// titles is the part of the mapping that says what each word comes to.
var titles = map[string]string{"head": "librarian", "helper": "reader"}

// callerOf is the whole mapping of this example. It looks up nothing. A title
// that it does not know permits nothing, and whatever it cannot understand that
// would limit somebody has to be an error.
func callerOf(m member) (*authz.Caller, error) {
	branch, err := authz.ParseName("branches/" + m.Branch)
	if err != nil {
		return nil, err
	}
	known, err := authz.ContextOf(m)
	if err != nil {
		return nil, err
	}
	caller := &authz.Caller{Subject: m.Name, Context: known, Expiry: time.Now().Add(time.Hour)}
	if role, ok := titles[m.Title]; ok {
		caller.Grants = []authz.Grant{{Scope: branch, Roles: []string{role}}}
	}
	if !m.HasKeycard {
		caller.Ceiling = authz.AtMost(authz.Limit{ResourceType: "*", Class: authz.Read})
	}
	return caller, nil
}

// An engine knows what the descriptors of an API declare. Who may do what comes
// with each caller, from whatever the service knows about it at that moment.
func Example() {
	data, err := os.ReadFile("../../tests/fixtures/library.pb")
	if err != nil {
		log.Fatal(err)
	}
	set := &descriptorpb.FileDescriptorSet{}
	if err := proto.Unmarshal(data, set); err != nil {
		log.Fatal(err)
	}
	api, err := authz.Interpret(set, "library.v1.LibraryService", "library.options.v1")
	if err != nil {
		log.Fatal(err)
	}
	every := func(classes ...authz.AccessClass) (selectors []authz.Selector) {
		for _, class := range classes {
			selectors = append(selectors, authz.Selector{ResourceType: "library.example/Book", Class: class})
		}
		return selectors
	}
	decided := func(context.Context, *authz.Engine, *authz.Caller, string, proto.Message) error { return nil }
	engine, err := authz.New(api, &authz.Policy{Roles: map[string][]authz.Selector{
		"reader": every(authz.Read), "librarian": every(authz.Read, authz.Create, authz.Update, authz.Delete),
	}},
		authz.WithHandlerPolicy("operation_creator", decided), authz.WithHandlerPolicy("book_importer", decided),
		authz.WithHandlerPolicy("author_or_editor", decided), authz.WithHandlerPolicy("branch_controller", decided),
		// The handlers of these look at each book by themselves.
		authz.WithSettling("library.v1.LibraryService/SearchBooks", "library.v1.LibraryService/LendBooks"),
	)
	if err != nil {
		log.Fatal(err)
	}
	emma := authz.Row{Name: "branches/north/shelves/fiction/books/emma"}
	for _, m := range []member{
		{Name: "ada", Branch: "north", Title: "head", HasKeycard: true},
		{Name: "ada", Branch: "north", Title: "head"},
		{Name: "ada", Branch: "north", Title: "emperor", HasKeycard: true},
	} {
		caller, err := callerOf(m)
		if err != nil {
			log.Fatal(err)
		}
		fmt.Println(engine.Allows(context.Background(), caller, "books.delete", emma))
	}
	// Output:
	// <nil>
	// Permission 'books.delete' denied on resource 'branches/north/shelves/fiction/books/emma' (or it might not exist).
	// Permission 'books.delete' denied on resource 'branches/north/shelves/fiction/books/emma' (or it might not exist).
}
