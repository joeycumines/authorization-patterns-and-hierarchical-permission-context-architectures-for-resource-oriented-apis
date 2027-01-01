package access

import (
	"errors"
	"fmt"
	"slices"

	"example.com/authz"
)

const book = "library.example/Book"

// rare is the shelf in each branch that nobody deletes from.
const rare = "rare"

// bookOwner is the predicate that the handlers answer for a book.
const bookOwner = "book_owner"

// Policy is what this release decides with, whoever calls. Nobody is assigned
// anything in it, because every caller comes with its own grants.
func Policy() *authz.Policy {
	// No manager can see the rule about the rare books in an answer, as nobody
	// can tell from the outside whether there is such a shelf.
	shelf, err := authz.ParsePattern("branches/{branch}/shelves/{shelf}")
	if err != nil {
		panic(err)
	}
	return &authz.Policy{
		Roles: map[string][]authz.Selector{
			"reader":    onBooks(authz.Read),
			"editor":    onBooks(authz.Read, authz.Create, authz.Update),
			"librarian": onBooks(everyClass...),
		},
		PrivacyLevels: []authz.PrivacyLevel{{Key: "books.delete", Level: shelf}},
	}
}

func onBooks(classes ...authz.AccessClass) []authz.Selector {
	var selectors []authz.Selector
	for _, class := range classes {
		selectors = append(selectors, authz.Selector{ResourceType: book, Class: class})
	}
	return selectors
}

var everyClass = []authz.AccessClass{authz.Read, authz.Create, authz.Update, authz.Delete, authz.Admin, authz.Execute}

// memberships has what each role of the identity provider comes to in a branch.
var memberships = map[string]func(branch authz.Name) []authz.Grant{
	"manager": func(branch authz.Name) []authz.Grant {
		return []authz.Grant{
			{Scope: branch, Roles: []string{"librarian"}},
			// A house rule. It is no ceiling, because a ceiling below the role
			// cannot narrow it (§3.3).
			{Scope: branch + "/shelves/" + rare, Selectors: onBooks(authz.Delete), Forbid: true},
		}
	},
	"member": func(branch authz.Name) []authz.Grant {
		return []authz.Grant{{Scope: branch, Roles: []string{"reader"}}}
	},
	"volunteer": func(branch authz.Name) []authz.Grant {
		return []authz.Grant{
			{Scope: branch, Roles: []string{"reader"}},
			{Scope: branch, Roles: []string{"editor"}, When: bookOwner},
		}
	},
}

// plans has what each plan leaves out, for everybody in the branch.
var plans = map[string][]authz.AccessClass{
	"full":  nil,
	"basic": {authz.Execute}, // no lending
}

// needSecondFactor cannot be done after a sign-in with a password alone.
var needSecondFactor = []authz.AccessClass{authz.Delete, authz.Admin}

// scopes has what an agent may do for each scope that a person agrees to.
var scopes = map[string][]authz.AccessClass{
	"books.read":  {authz.Read},
	"books.write": {authz.Create, authz.Update, authz.Delete, authz.Admin, authz.Execute},
}

// allBut returns a ceiling that leaves some classes out, for every resource.
func allBut(classes []authz.AccessClass) *authz.Ceiling {
	return only(slices.DeleteFunc(slices.Clone(everyClass), func(c authz.AccessClass) bool { return slices.Contains(classes, c) }))
}

func only(classes []authz.AccessClass) *authz.Ceiling {
	var limits []authz.Limit
	for _, class := range classes {
		limits = append(limits, authz.Limit{ResourceType: "*", Class: class})
	}
	return authz.AtMost(limits...)
}

// Check reports what in the tables of this release does not fit the API or its
// handlers. A server does not start with such a mistake.
func Check(engine *authz.Engine) error {
	var errs []error
	for role, grants := range memberships {
		for _, grant := range grants("branches/any") {
			if err := engine.CheckGrant(grant); err != nil {
				errs = append(errs, fmt.Errorf("the role %s of a branch: %w", role, err))
			}
		}
	}
	return errors.Join(errs...)
}
