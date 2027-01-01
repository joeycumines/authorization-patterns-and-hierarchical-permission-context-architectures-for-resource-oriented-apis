package authz_test

import (
	"log/slog"
	"slices"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc/codes"

	"example.com/authz"
	"example.com/authz/authzv1"
)

const (
	book = "library.example/Book"
	get  = "library.v1.LibraryService/GetBook"
	rare = "branches/north/shelves/rare"
)

func class(c authz.AccessClass) []authz.Selector {
	return []authz.Selector{{ResourceType: book, Class: c}}
}

// holding returns a caller that holds these grants and nothing else.
func holding(grants ...authz.Grant) *authz.Caller {
	return &authz.Caller{Subject: "ada", Context: "1", Expiry: never, Grants: grants}
}

// decide returns the code of a call that reads or deletes a book.
func decide(t *testing.T, engine *authz.Engine, caller *authz.Caller, key, name string) codes.Code {
	t.Helper()
	if err := engine.Allows(t.Context(), caller, key, authz.Row{Name: authz.Name(name)}); err != nil {
		return err.(*authz.Error).Code
	}
	return codes.OK
}

func TestCallersWithTheirOwnGrants(t *testing.T) {
	in, _ := library(t)
	engine := newEngine(t, in, policy(t))
	emma, folio := "branches/north/shelves/fiction/books/emma", rare+"/books/folio"
	reader := authz.Grant{Scope: "branches/north", Roles: []string{"reader"}}
	for about, c := range map[string]struct {
		caller      *authz.Caller
		get, remove codes.Code
	}{
		"nothing": {holding(), codes.PermissionDenied, codes.PermissionDenied},
		// The policy makes ada a librarian, which only counts if the service asks
		// for it.
		"the stored ones": {stored("ada"), codes.OK, codes.PermissionDenied},
		"a role":          {holding(reader), codes.OK, codes.PermissionDenied},
		"a role that takes effect somewhere else": {
			holding(authz.Grant{Scope: "branches/south", Roles: []string{"librarian"}}), codes.PermissionDenied, codes.PermissionDenied,
		},
		"a class": {holding(authz.Grant{Selectors: class(authz.Delete)}), codes.PermissionDenied, codes.OK},
		"a role with a limit of its own": {
			holding(reader, authz.Grant{Roles: []string{"librarian"}, Ceiling: authz.AtMost(authz.Limit{ResourceType: "*", Class: authz.Delete})}),
			codes.OK, codes.OK,
		},
		"a role that is limited to nothing": {
			holding(authz.Grant{Roles: []string{"librarian"}, Ceiling: authz.AtMost()}), codes.PermissionDenied, codes.PermissionDenied,
		},
		"a role and what it must not do": {
			holding(reader, authz.Grant{Scope: rare, Selectors: class(authz.Read), Forbid: true}), codes.PermissionDenied, codes.PermissionDenied,
		},
		"an operation that has been retired": {
			holding(reader, authz.Grant{Selectors: []authz.Selector{{ResourceType: book, Operation: "archive"}}}), codes.OK, codes.PermissionDenied,
		},
		"a role that is not defined": {holding(reader, authz.Grant{Roles: []string{"owner"}}), codes.Internal, codes.Internal},
		"a scope that is none":       {holding(reader, authz.Grant{Scope: "shelves/rare", Roles: []string{"reader"}}), codes.Internal, codes.Internal},
		"a grant of nothing":         {holding(reader, authz.Grant{}), codes.Internal, codes.Internal},
		"a class that is none":       {holding(reader, authz.Grant{Selectors: class("LOOK")}), codes.Internal, codes.Internal},
		"a limit that is none":       {holding(reader, authz.Grant{Roles: []string{"reader"}, Ceiling: authz.AtMost(authz.Limit{})}), codes.Internal, codes.Internal},
		"a private one where the policy admits none": {
			holding(reader, authz.Grant{Scope: rare, Selectors: class(authz.Delete), Forbid: true, Private: true}), codes.Internal, codes.Internal,
		},
		"a condition that nobody knows": {
			holding(reader, authz.Grant{Roles: []string{"librarian"}, When: "is_monday"}), codes.OK, codes.PermissionDenied,
		},
		"a forbid with such a condition": {
			holding(reader, authz.Grant{Roles: []string{"reader"}, When: "is_monday", Forbid: true}), codes.PermissionDenied, codes.PermissionDenied,
		},
		"no context": {&authz.Caller{Subject: "ada", Expiry: never, Stored: true}, codes.Internal, codes.Internal},
		"has ended": {
			&authz.Caller{Subject: "ada", Context: "1", Expiry: time.Now(), Stored: true}, codes.Unauthenticated, codes.Unauthenticated,
		},
		"no subject":   {&authz.Caller{Context: "1", Expiry: never, Stored: true}, codes.Internal, codes.Internal},
		"no end":       {&authz.Caller{Subject: "ada", Context: "1", Stored: true}, codes.Internal, codes.Internal},
		"not a caller": {nil, codes.Internal, codes.Internal},
	} {
		if got := decide(t, engine, c.caller, "books.get", folio); got != c.get {
			t.Errorf("%s: get: got %v, want %v", about, got, c.get)
		}
		if got := decide(t, engine, c.caller, "books.delete", folio); got != c.remove {
			t.Errorf("%s: delete: got %v, want %v", about, got, c.remove)
		}
	}
	if got := decide(t, engine, stored("ada"), "books.delete", emma); got != codes.OK {
		t.Errorf("a stored librarian: got %v", got)
	}
}

// A rule about a caller at a place that it cannot see must take effect without
// an answer that shows it (§3.6).
func TestRulesThatACallerIsNotTold(t *testing.T) {
	in, _ := library(t)
	caller := holding(
		authz.Grant{Scope: "branches/north", Roles: []string{"librarian"}},
		authz.Grant{Scope: rare, Selectors: class(authz.Delete), Forbid: true},
	)
	hasDelete := func(reply *authzv1.QueryPermissionContextsResponse, scope string) (kinds []authzv1.Claim_Kind) {
		for _, context := range reply.Contexts {
			for _, claim := range context.Claims {
				for _, set := range reply.KeySets {
					if set.Id == claim.KeySet && strings.Contains(strings.Join(set.Keys, " "), "books.delete") && claim.Scope.GetResource() == scope {
						kinds = append(kinds, claim.Kind)
					}
				}
			}
		}
		return kinds
	}
	level, err := authz.ParsePattern("branches/{branch}/shelves/{shelf}")
	if err != nil {
		t.Fatal(err)
	}
	for about, c := range map[string]struct {
		change func(*authz.Policy)
		// What the contexts of the branch, of a shelf and of the rare one say
		// about deletion there.
		branch, shelf, rare []authzv1.Claim_Kind
		alarms              bool
	}{
		"nothing is known of the place": {
			func(*authz.Policy) {},
			nil, []authzv1.Claim_Kind{authzv1.Claim_ALLOW}, []authzv1.Claim_Kind{authzv1.Claim_DENY}, true,
		},
		"the place is known": {
			func(p *authz.Policy) { p.VisibleParents = []authz.VisibleParent{{Subject: "ada", Scope: rare}} },
			[]authzv1.Claim_Kind{authzv1.Claim_ALLOW}, []authzv1.Claim_Kind{authzv1.Claim_ALLOW}, []authzv1.Claim_Kind{authzv1.Claim_DENY}, false,
		},
		"there can be such rules": {
			func(p *authz.Policy) { p.PrivacyLevels = []authz.PrivacyLevel{{Key: "books.delete", Level: level}} },
			nil, []authzv1.Claim_Kind{authzv1.Claim_ALLOW}, []authzv1.Claim_Kind{authzv1.Claim_DENY}, false,
		},
	} {
		t.Run(about, func(t *testing.T) {
			p := policy(t)
			p.Assignments, p.VisibleParents = nil, nil
			c.change(p)
			logged := &strings.Builder{}
			engine, err := tryEngine(in, p, authz.WithLogger(slog.New(slog.NewTextHandler(logged, nil))))
			if err != nil {
				t.Fatal(err)
			}
			if got := decide(t, engine, caller, "books.delete", rare+"/books/folio"); got != codes.PermissionDenied {
				t.Errorf("it has no effect: got %v", got)
			}
			if alarmed := strings.Contains(logged.String(), "not told"); alarmed != c.alarms {
				t.Errorf("the operator reads %q", logged)
			}
			for anchor, want := range map[string][]authzv1.Claim_Kind{"branches/north": c.branch, "branches/north/shelves/fiction": c.shelf, rare: c.rare} {
				reply, err := engine.Query(t.Context(), caller, &authzv1.QueryPermissionContextsRequest{
					Service: in.API, MaxProfile: authzv1.Profile_PROFILE_SCOPED_CLAIMS,
					Anchors: []*authzv1.Anchor{{Target: &authzv1.Anchor_Resource{Resource: anchor}}},
				})
				if err != nil {
					t.Fatal(err)
				}
				if got := hasDelete(reply, anchor); !slices.Equal(got, want) {
					t.Errorf("%s: got %v, want %v", anchor, got, want)
				}
			}
		})
	}
}

// The first check that fails is what a denial names. One that hangs on a
// condition that nobody can answer has failed, whatever the later ones say.
func TestDenialsByAConditionThatNobodyKnows(t *testing.T) {
	in, _ := library(t)
	caller := holding(
		authz.Grant{Roles: []string{"librarian"}},
		authz.Grant{Selectors: class(authz.Update), When: "is_monday", Forbid: true},
		authz.Grant{Selectors: class(authz.Create), Forbid: true},
	)
	name := "branches/north/shelves/fiction/books/emma"
	request := message(t, "library.v1.MoveBookRequest", `{"name": "`+name+`", "destinationParent": "branches/north/shelves/rare"}`)
	_, err := newEngine(t, in, policy(t)).Authorize(t.Context(), caller, "library.v1.LibraryService/MoveBook", request)
	denial, _ := err.(*authz.Error)
	if denial == nil || denial.Permission != "books.move" || denial.Resource != name {
		t.Errorf("got %+v", denial)
	}
}

// A client keeps what it was told for as long as the context is the same.
func TestContexts(t *testing.T) {
	type facts struct {
		Limit *authz.Ceiling
		Name  string
		Ends  time.Time `json:"-"`
	}
	read := authz.Limit{ResourceType: "*", Class: authz.Read}
	seen := map[string]any{}
	for _, known := range []any{
		facts{Name: "ada"}, facts{Name: "ben"}, facts{Name: "ada", Limit: authz.AtMost()}, facts{Name: "ada", Limit: authz.AtMost(read)}, "ada", nil,
	} {
		context, err := authz.ContextOf(known)
		if err != nil || context == "" {
			t.Fatal(err)
		}
		if before, again := seen[context]; again {
			t.Errorf("%+v and %+v have the same context", before, known)
		}
		seen[context] = known
	}
	first, _ := authz.ContextOf(facts{Name: "ada"})
	if later, _ := authz.ContextOf(facts{Name: "ada", Ends: never}); later != first {
		t.Error("the context is another when the credentials last longer")
	}
	// Two names that no text can have would otherwise look the same.
	if _, err := authz.ContextOf(facts{Name: "ada\xff"}); err == nil {
		t.Error("a name that is no text was accepted")
	}
	type limits struct{ Scopes []string }
	unlimited, _ := authz.ContextOf(limits{})
	if nothing, _ := authz.ContextOf(limits{Scopes: []string{}}); nothing == unlimited {
		t.Error("no list and an empty one are the same context")
	}
	if _, err := authz.ContextOf(func() {}); err == nil {
		t.Error("something that has no JSON form has a context")
	}
}

func TestRights(t *testing.T) {
	north, south := authz.Grant{Scope: "branches/north", Roles: []string{"reader", "editor"}}, authz.Grant{Roles: []string{"reader"}}
	read, create := authz.Limit{ResourceType: "*", Class: authz.Read}, authz.Limit{ResourceType: "*", Class: authz.Create}
	caller := holding(north, south)
	caller.Ceiling = authz.AtMost(read, create)
	same := holding(south, authz.Grant{Scope: "branches/north", Roles: []string{"editor", "reader"}})
	same.Ceiling, same.Context = authz.AtMost(create, read), "2"
	if caller.Rights() != same.Rights() {
		t.Error("the order makes a difference")
	}
	for about, change := range map[string]func(*authz.Caller){
		"no limit":         func(c *authz.Caller) { c.Ceiling = nil },
		"a limit to none":  func(c *authz.Caller) { c.Ceiling = authz.AtMost() },
		"a narrower limit": func(c *authz.Caller) { c.Ceiling = authz.AtMost(read) },
		"another subject":  func(c *authz.Caller) { c.Subject = "ben" },
		"one grant":        func(c *authz.Caller) { c.Grants = c.Grants[:1] },
		"a forbid":         func(c *authz.Caller) { c.Grants = []authz.Grant{north, {Roles: south.Roles, Forbid: true}} },
		"the stored ones":  func(c *authz.Caller) { c.Stored = true },
		"a limited grant":  func(c *authz.Caller) { c.Grants = []authz.Grant{north, {Roles: south.Roles, Ceiling: authz.AtMost()}} },
		"a limit somewhere": func(c *authz.Caller) {
			c.ScopedCeilings = []authz.ScopedCeiling{{Scope: "branches/north", Ceiling: authz.AtMost()}}
		},
	} {
		other := *caller
		change(&other)
		if other.Rights() == caller.Rights() {
			t.Errorf("%s: the rights are the same", about)
		}
	}
}

// Nothing in a policy may be passed over, because it could be what forbids.
func TestPoliciesWithTwoReadings(t *testing.T) {
	for about, document := range map[string]string{
		"an unknown field":            `{"grants":[{"subject":"a","forbids":true}]}`,
		"a field twice":               `{"ceilings":[{"scope":"","ceiling":[]}],"ceilings":[]}`,
		"a field in another case":     `{"grants":[{"subject":"a","forbid":true,"Forbid":false}]}`,
		"a field of a limit twice":    `{"ceilings":[{"scope":"","ceiling":[{"resourceType":"a.example/A","resourceType":"*","accessClass":"READ"}]}]}`,
		"more after a closing brace":  `{"roles":{}}}, "ceilings":[{"scope":"","ceiling":[]}]}`,
		"another document":            `{} {"ceilings":[{"scope":"","ceiling":[]}]}`,
		"a ceiling that is not there": `{"ceilings":[{"scope":"","ceiling":{}}]}`,
		"nothing at all":              ``,
		"null":                        ` null`,
		"a grant that is null":        `{"grants":[null]}`,
		"a grant without a scope":     `{"grants":[{"subject":"a","roles":["reader"]}]}`,
		"a ceiling without a scope":   `{"ceilings":[{"ceiling":[]}]}`,
		"a parent without a scope":    `{"visibleParents":[{"subject":"a"}]}`,
	} {
		if p, err := authz.ParsePolicy([]byte(document)); err == nil {
			t.Errorf("%s: got %+v", about, p)
		}
	}
	if p, err := authz.ParsePolicy([]byte(" {\"ceilings\":[{\"scope\":\"\",\"ceiling\":[]}]}\n")); err != nil || len(p.Ceilings) != 1 {
		t.Errorf("a policy: got %+v and %v", p, err)
	}
}
