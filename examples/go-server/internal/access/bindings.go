package access

import (
	"encoding/json/v2"
	"errors"
	"fmt"
	"slices"

	"example.com/authz"
)

// Bindings is what the library itself decides about its callers. It is stored
// as a document, and each change of it is a new revision.
type Bindings struct {
	Teams []TeamBinding `json:"teams"`
}

// TeamBinding gives a role to everybody in a team of the identity provider.
type TeamBinding struct {
	Team string `json:"team"`
	// Role is one of the policy.
	Role string `json:"role"`
	// Scope is a branch, a shelf or a book, or "" for the whole library.
	Scope authz.Name `json:"scope"`
}

// UnmarshalJSON implements [json.Unmarshaler]. A binding without a scope is an
// error, because it would be one of the whole library.
func (b *TeamBinding) UnmarshalJSON(data []byte) error {
	type plain TeamBinding
	var scope struct {
		Given *authz.Name `json:"scope"`
	}
	if err := errors.Join(authz.ParseStrict(data, (*plain)(b)), json.Unmarshal(data, &scope)); err != nil {
		return err
	}
	if scope.Given == nil {
		return errors.New(`a binding has a scope, which is "" for the whole library`)
	}
	return nil
}

// ParseBindings reads the document.
func ParseBindings(document []byte) (*Bindings, error) {
	bindings := &Bindings{}
	if err := authz.ParseStrict(document, bindings); err != nil {
		return nil, fmt.Errorf("bindings: %w", err)
	}
	return bindings, nil
}

// Check reports every binding that could not be applied. Such a document is not
// published, and the one before stays in force.
func (b *Bindings) Check(engine *authz.Engine) error {
	var errs []error
	for _, binding := range b.Teams {
		err := engine.CheckGrant(binding.grant())
		switch {
		case err != nil:
		case binding.Team == "":
			err = errors.New("it names no team")
		case binding.Scope == authz.Root && plansLimit(binding.Role):
			// A plan is a ceiling on one branch. Under a role for all branches
			// it could not be enforced, and would fail every call (§3.3).
			err = fmt.Errorf("a plan can limit %s, so it is bound at a branch or below", binding.Role)
		}
		if err != nil {
			errs = append(errs, fmt.Errorf("the binding of %q to %q at %q: %w", binding.Team, binding.Role, binding.Scope, err))
		}
	}
	return errors.Join(errs...)
}

func (b TeamBinding) grant() authz.Grant {
	return authz.Grant{Scope: b.Scope, Roles: []string{b.Role}}
}

// plansLimit reports whether some plan leaves out a part of a role.
func plansLimit(role string) bool {
	return slices.ContainsFunc(Policy().Roles[role], func(s authz.Selector) bool {
		for _, without := range plans {
			if slices.Contains(without, s.Class) {
				return true
			}
		}
		return false
	})
}
