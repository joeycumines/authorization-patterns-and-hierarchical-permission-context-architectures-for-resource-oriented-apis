package authz_test

import (
	"fmt"
	"testing"

	"example.com/authz"
	"example.com/authz/authzv1"
)

// belonging returns a caller that belongs to this many branches, with a limit
// in each.
func belonging(branches int) *authz.Caller {
	caller := holding()
	for i := range branches {
		scope := authz.Name(fmt.Sprintf("branches/b%d", i))
		caller.Grants = append(caller.Grants, authz.Grant{Scope: scope, Roles: []string{"librarian"}})
		caller.ScopedCeilings = append(caller.ScopedCeilings, authz.ScopedCeiling{
			Scope: scope, Ceiling: authz.AtMost(authz.Limit{ResourceType: "*", Class: authz.Read}, authz.Limit{ResourceType: "*", Class: authz.Update}),
		})
	}
	return caller
}

func BenchmarkAuthorize(b *testing.B) {
	in, _ := library(b)
	engine := newEngine(b, in, policy(b))
	request := message(b, "library.v1.GetBookRequest", `{"name": "branches/b0/shelves/fiction/books/emma"}`)
	for _, branches := range []int{1, 10, 100} {
		caller := belonging(branches)
		b.Run(fmt.Sprint(branches, " branches"), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := engine.Authorize(b.Context(), caller, get, request); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkQuery(b *testing.B) {
	in, _ := library(b)
	engine := newEngine(b, in, policy(b))
	request := &authzv1.QueryPermissionContextsRequest{
		Service: in.API, MaxProfile: authzv1.Profile_PROFILE_SCOPED_CLAIMS,
		Anchors: []*authzv1.Anchor{{Target: &authzv1.Anchor_ServiceRoot{ServiceRoot: &authzv1.ServiceRoot{}}}},
	}
	for _, branches := range []int{1, 10, 100} {
		caller := belonging(branches)
		b.Run(fmt.Sprint(branches, " branches"), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := engine.Query(b.Context(), caller, request); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
