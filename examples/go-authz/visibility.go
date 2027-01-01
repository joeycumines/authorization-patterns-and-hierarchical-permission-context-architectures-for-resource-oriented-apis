package authz

import (
	"errors"
	"fmt"
	"iter"
	"slices"
	"strings"
)

// checkPrivacy refuses an assignment that its subject cannot name, unless the
// privacy levels admit it (§3.6).
func (e *Engine) checkPrivacy(a *Assignment, keys []string) error {
	subjects := e.policy.Groups[a.Group]
	if a.Group == "" {
		subjects = []string{a.Subject}
	}
	seen := !slices.ContainsFunc(subjects, func(s string) bool { return !e.viewer(s, true).canName(a.Scope) })
	if a.Private && !a.Forbid && a.Group == "" && !seen {
		return errUnseen
	}
	if !a.Private && (seen || a.isPermitOf(a.Subject) && a.Group == "") {
		return nil
	}
	return e.checkPrivate(&a.Grant, keys)
}

var errUnseen = errors.New("a private permit needs a scope that its subject can name")

// checkPrivate reports whether a rule can be one that its subject is not told
// of: its level is declared for each of its keys, and it needs no row.
func (e *Engine) checkPrivate(g *Grant, keys []string) error {
	for _, key := range keys {
		if g.When != "" || !e.mayBePrivate(key, g.Scope) {
			return fmt.Errorf("%s at %q is a private rule, which the privacy levels do not admit", key, g.Scope)
		}
	}
	return nil
}

// mayBePrivate reports whether a private rule for the key may be at a scope.
func (e *Engine) mayBePrivate(key string, scope Name) bool {
	return slices.ContainsFunc(e.policy.PrivacyLevels, func(l PrivacyLevel) bool {
		return l.Key == key && l.Level.Reaches(scope)
	})
}

// mayHide reports whether the deployment admits private rules for the key
// below part of what p describes. No answer over all of p can then be given.
// This never depends on the rules, so to withhold it says nothing about them.
func (e *Engine) mayHide(key string, p Pattern) bool {
	return slices.ContainsFunc(e.policy.PrivacyLevels, func(l PrivacyLevel) bool {
		return l.Key == key && len(l.Level.atoms) > p.fixed() && l.Level.touches(p)
	})
}

// viewer is a subject as far as the policy says what it can name. Nothing that
// a caller brings counts, because that can change from call to call (§3.6).
type viewer struct {
	*Engine
	subject string
	// stored reports whether the assignments of the policy count.
	stored bool
}

func (e *Engine) viewer(subject string, stored bool) viewer { return viewer{e, subject, stored} }

// hides reports whether the subject must not learn of a grant. A permit of its
// own shows its scope.
func (v viewer) hides(g *Grant, isItsOwn bool) bool {
	return g.Private || (g.Forbid || !isItsOwn) && !v.canName(g.Scope)
}

// canName reports whether the subject may know that a scope exists.
func (v viewer) canName(scope Name) bool {
	visible := []Name{Root}
	segments := scope.Segments()
	for i := range segments {
		prefix := Name(strings.Join(segments[:i+1], "/"))
		if v.seesNext(prefix, visible) {
			visible = append(visible, prefix)
		}
	}
	return slices.Contains(visible, scope)
}

// seesNext decides canName for a scope when it is known for all above it.
func (v viewer) seesNext(scope Name, above []Name) bool {
	for a := range v.assignments() {
		if a.Scope == scope && a.isPermitOf(v.subject) && !a.Private {
			if keys, err := v.keys(&a.Grant, nil, v.policy.Ceilings); err == nil && len(keys) > 0 {
				return true
			}
		}
	}
	if slices.Contains(v.policy.VisibleParents, VisibleParent{v.subject, scope}) {
		return true
	}
	if !v.in.isResource(scope) {
		return v.in.isCollection(scope) && slices.Contains(above, scope.Parent())
	}
	return slices.ContainsFunc(v.reads(scope), func(m *Method) bool { return v.canRead(scope, m, above) })
}

// assignments iterates over those that are for the subject.
func (v viewer) assignments() iter.Seq[*Assignment] {
	return func(yield func(*Assignment) bool) {
		if !v.stored {
			return
		}
		for i := range v.policy.Assignments {
			if a := &v.policy.Assignments[i]; a.appliesTo(v.policy, v.subject) && !yield(a) {
				return
			}
		}
	}
}

// reads returns the served Get and List methods that return this resource.
func (e *Engine) reads(name Name) []*Method {
	var reads []*Method
	for _, m := range e.in.Methods {
		if m.returnsOne(name) {
			reads = append(reads, m)
		}
	}
	return reads
}

func (m *Method) returnsOne(name Name) bool {
	return m.Disposition == ByRequirements && m.Shape != nil &&
		(m.Shape.Operation == OpGet || m.Shape.Operation == OpList) && anyMatches(m.Shape.Resource.Patterns, name)
}

// hasRead reports whether the API declares a Get or List of this resource,
// even if it does not say who may call it.
func (e *Engine) hasRead(name Name) bool {
	return slices.ContainsFunc(e.in.Methods, func(m *Method) bool {
		return m.Shape != nil && (m.Shape.Operation == OpGet || m.Shape.Operation == OpList) &&
			anyMatches(m.Shape.Resource.Patterns, name)
	})
}

// site returns where a read of this resource checks a requirement.
func (r *Requirement) site(name Name) (Name, bool) {
	site := name
	switch r.Binding.Target.Kind {
	case OnRoot:
		return Root, true
	case OnParent, OnParentOf:
		site = name.Parent()
	}
	return site, anyMatches(r.Binding.domain(), site)
}

// canRead reports whether a stored permit always lets the subject make a
// read. That of a group counts only above the resource, where it is known.
func (v viewer) canRead(name Name, read *Method, above []Name) bool {
	proved := false
	for i := range read.Requirements {
		r := &read.Requirements[i]
		if r.Condition != "" {
			continue
		}
		site, ok := r.site(name)
		if !ok || !v.holds(name, site, r.Permission, above) {
			return false
		}
		proved = true
	}
	return proved
}

func (v viewer) holds(name, site Name, p *Permission, above []Name) bool {
	permitted := false
	for a := range v.assignments() {
		if !a.Scope.Covers(site) || !a.selects(v.policy, p) {
			continue
		}
		if a.Forbid {
			return false
		}
		if a.Private || a.When != "" || a.Group != "" && (a.Scope == name || !slices.Contains(above, a.Scope)) {
			continue
		}
		if keys, err := v.keys(&a.Grant, nil, v.policy.Ceilings); err == nil && slices.Contains(keys, p.Key) {
			permitted = true
		}
	}
	return permitted
}
