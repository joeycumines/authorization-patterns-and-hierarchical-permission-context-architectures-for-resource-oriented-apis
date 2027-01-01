package access

import (
	"errors"
	"fmt"
	"slices"
	"strings"

	"example.com/authz"
)

// Caller says what the facts about a caller come to. The calls themselves and
// the permission contexts that clients ask for both use it, with the same
// bindings, so a client cannot be told anything else than what is enforced.
//
// Whatever would only permit something and makes no sense here permits nothing,
// and is in ignored for the operator. Whatever limits the caller has to be
// understood, or there is an error and the call fails: nobody can then say what
// the caller must not do.
func (b *Bindings) Caller(facts Facts) (caller *authz.Caller, ignored []string, err error) {
	id := ""
	switch f := facts.(type) {
	case Signed:
		if caller, ignored, err = b.person(f.Person); err != nil {
			return nil, nil, err
		}
		id, caller.Expiry = f.Session, f.Expiry
		if !f.SecondFactor {
			caller.Ceiling = allBut(needSecondFactor)
		}
	case Delegated:
		if caller, ignored, err = b.person(f.Person); err != nil {
			return nil, nil, err
		}
		if f.Agent == "" {
			return nil, nil, errors.New("somebody acts for a person and is not named")
		}
		id, caller.Expiry, caller.Agent = f.Consent, f.Expiry, f.Agent
		agreed, unknown := agreedTo(f)
		ignored = append(ignored, unknown...)
		// It is a limit even if nothing is left.
		caller.Ceiling = only(agreed)
	case Machine:
		branch, err := branchNamed(f.Branch)
		if err != nil {
			return nil, nil, err
		}
		// It has what it needs for its own work, and nothing of whoever uses it.
		id, caller = f.Key, &authz.Caller{
			Subject: "machines/" + f.Branch, Expiry: f.Expiry,
			Grants: []authz.Grant{{Scope: branch, Roles: []string{"reader"}}},
		}
	case Former:
		// The names of the two systems say nothing about each other.
		id, caller = f.Session, &authz.Caller{
			Subject: "former/" + f.Name, Expiry: f.Expiry, Ceiling: allBut(needSecondFactor),
		}
		role := "reader"
		if f.IsStaff {
			// The plan of the branch is not known, so the role has nothing that a
			// plan could leave out.
			role = "editor"
		}
		if branch, err := branchNamed(f.Branch); err != nil {
			ignored = append(ignored, err.Error())
		} else {
			caller.Grants = []authz.Grant{{Scope: branch, Roles: []string{role}}}
		}
	case Local:
		id, caller = "local", &authz.Caller{
			Subject: "local/operator", Expiry: f.Expiry, Grants: []authz.Grant{{Roles: []string{"librarian"}}},
		}
	default:
		return nil, nil, fmt.Errorf("nothing says what %T come to", facts)
	}
	if id == "" {
		// What one is told could not be told from what the other is.
		return nil, nil, fmt.Errorf("%T cannot be told from another sign-in of the same subject", facts)
	}
	return caller, ignored, nil
}

// agreedTo returns what a person has let an agent do, as far as they could do
// it themselves at that sign-in.
func agreedTo(f Delegated) (agreed []authz.AccessClass, ignored []string) {
	for _, scope := range f.Scopes {
		if scopes[scope] == nil {
			ignored = append(ignored, fmt.Sprintf("the scope %q of a consent", scope))
		}
		agreed = append(agreed, scopes[scope]...)
	}
	if !f.SecondFactor {
		agreed = slices.DeleteFunc(agreed, func(c authz.AccessClass) bool { return slices.Contains(needSecondFactor, c) })
	}
	return agreed, ignored
}

// person has what somebody holds, whoever acts for them.
func (b *Bindings) person(p Person) (caller *authz.Caller, ignored []string, err error) {
	if p.Subject == "" || strings.Contains(p.Subject, "/") {
		return nil, nil, fmt.Errorf("%q is not the name of a person", p.Subject)
	}
	caller = &authz.Caller{Subject: p.Subject}
	branches := map[authz.Name]bool{}
	for _, m := range p.Memberships {
		without, known := plans[m.Plan]
		if !known {
			return nil, nil, fmt.Errorf("the plan %q of the branch %q is not known", m.Plan, m.Branch)
		}
		branch, err := branchNamed(m.Branch)
		if err != nil {
			ignored = append(ignored, err.Error())
			continue
		}
		branches[branch] = true
		if len(without) > 0 {
			caller.ScopedCeilings = append(caller.ScopedCeilings, authz.ScopedCeiling{Scope: branch, Ceiling: allBut(without)})
		}
		grants := memberships[m.Role]
		if grants == nil {
			ignored = append(ignored, fmt.Sprintf("the role %q in the branch %q", m.Role, m.Branch))
			continue
		}
		caller.Grants = append(caller.Grants, grants(branch)...)
	}
	for _, binding := range b.Teams {
		// What a branch has paid for is known through a membership in it.
		if slices.Contains(p.Teams, binding.Team) && (binding.Scope == authz.Root || branches[branchOf(binding.Scope)]) {
			caller.Grants = append(caller.Grants, binding.grant())
		}
	}
	return caller, ignored, nil
}

func branchNamed(id string) (authz.Name, error) {
	name, err := authz.ParseName("branches/" + id)
	if err != nil || len(name.Segments()) != 2 {
		return "", fmt.Errorf("%q is not a branch", id)
	}
	return name, nil
}

// branchOf returns the branch that a scope below the root is in.
func branchOf(scope authz.Name) authz.Name {
	return authz.Name(strings.Join(scope.Segments()[:2], "/"))
}
