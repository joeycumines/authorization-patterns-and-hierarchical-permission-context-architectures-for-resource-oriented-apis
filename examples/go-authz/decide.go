package authz

import (
	"context"
	"fmt"
	"slices"
	"time"

	"google.golang.org/grpc/codes"
)

// Row is a stored resource, as far as a decision can depend on it.
type Row struct {
	// Holds has the result of every predicate that was asked for. One without
	// a result counts against the caller.
	Holds map[string]bool
	Name  Name
}

// authority is what the grants of one caller come to for one request (§3.3).
type authority struct {
	engine *Engine
	caller *Caller
	rules  []rule
}

// rule is one grant with the keys that it gives or takes here.
type rule struct {
	scope  Name
	when   string
	keys   []string
	forbid bool
	hidden bool
}

func (r *rule) selects(key string) bool { return slices.Contains(r.keys, key) }

// authority fails if anything is wrong with what the caller brings. Nobody can
// then say what it may do, whatever it asks for.
func (e *Engine) authority(ctx context.Context, caller *Caller) (*authority, error) {
	if err := caller.validate(); err != nil {
		return nil, err
	}
	// Whoever kept the caller from before gets nothing for it any more.
	if !caller.Expiry.After(time.Now()) {
		return nil, e.Fail(codes.Unauthenticated)
	}
	if err := e.checkCeilings(caller.ScopedCeilings); err != nil {
		return nil, err
	}
	ceilings := slices.Concat(e.policy.Ceilings, caller.ScopedCeilings)
	a, v := &authority{engine: e, caller: caller}, e.viewer(caller.Subject, caller.Stored)
	add := func(g *Grant, isItsOwn bool) ([]string, error) {
		keys, err := e.keys(g, caller.Ceiling, ceilings)
		a.rules = append(a.rules, rule{
			keys: keys, scope: g.Scope, when: g.When, forbid: g.Forbid, hidden: v.hides(g, isItsOwn),
		})
		return keys, err
	}
	for assigned := range v.assignments() {
		if _, err := add(&assigned.Grant, assigned.Subject == caller.Subject); err != nil {
			return nil, err
		}
	}
	for i := range caller.Grants {
		g := &caller.Grants[i]
		if err := e.checkGrant(g, true); err != nil {
			return nil, fmt.Errorf("grant %d of the caller: %w", i, err)
		}
		keys, err := add(g, true)
		if err != nil {
			return nil, fmt.Errorf("grant %d of the caller: %w", i, err)
		}
		if err := e.checkOwnPrivacy(ctx, v, g, keys); err != nil {
			return nil, fmt.Errorf("grant %d of the caller: %w", i, err)
		}
	}
	return a, nil
}

// checkOwnPrivacy refuses a grant that is declared private where the privacy
// levels admit none. One that only turns out to be hidden is enforced. Claims
// about its keys are then withheld, which is for the operator to mend.
func (e *Engine) checkOwnPrivacy(ctx context.Context, v viewer, g *Grant, keys []string) error {
	err := e.checkPrivate(g, keys)
	switch {
	case g.Private && !g.Forbid && !v.canName(g.Scope):
		return errUnseen
	case g.Private:
		return err
	case err != nil && v.hides(g, true):
		e.logger.WarnContext(ctx, "a caller is not told of a rule about it", "subject", v.subject, "error", err)
	}
	return nil
}

// view is what the rules alone say about a permission.
type view uint8

const (
	refused view = iota
	// pending: it depends on the resource.
	pending
	allowed
)

// at says how a key on a name is decided before a row is read. No row answers a
// condition that no handler knows, which only a grant of the caller's own can
// have, so nothing comes of it.
func (a *authority) at(key string, name Name) view {
	known := a.standing(key, name)
	if known == pending && slices.ContainsFunc(a.rules, func(r rule) bool {
		return r.when != "" && r.scope.Covers(name) && r.selects(key) && !slices.Contains(a.engine.predicates, r.when)
	}) {
		return refused
	}
	return known
}

// standing says what the rules make of a key on a name, for whoever can answer
// their conditions.
func (a *authority) standing(key string, name Name) view {
	possible, certain, contested := false, false, false
	for i := range a.rules {
		r := &a.rules[i]
		switch {
		case !r.scope.Covers(name) || !r.selects(key):
		case r.forbid && r.when == "":
			return refused
		case r.forbid:
			contested = true
		default:
			possible = true
			certain = certain || r.when == ""
		}
	}
	switch {
	case !possible:
		return refused
	case certain && !contested:
		return allowed
	default:
		return pending
	}
}

// allows decides a key on a row.
func (a *authority) allows(key string, row Row) bool {
	if known := a.at(key, row.Name); known != pending {
		return known == allowed
	}
	permitted := false
	for i := range a.rules {
		r := &a.rules[i]
		if !r.scope.Covers(row.Name) || !r.selects(key) {
			continue
		}
		holds, known := row.Holds[r.when]
		if r.when == "" {
			holds, known = true, true
		}
		switch {
		case r.forbid && (holds || !known):
			return false
		case !r.forbid && holds && known:
			permitted = true
		}
	}
	return permitted
}

// throughout reports whether the rules allow a key on every name of p. Where
// a private rule may be, the caller of this must not tell.
func (a *authority) throughout(key string, p Pattern) bool {
	permitted := false
	for i := range a.rules {
		r := &a.rules[i]
		if !r.selects(key) || !p.Reaches(r.scope) {
			continue
		}
		if r.forbid {
			return false
		}
		permitted = permitted || r.when == "" && p.under(r.scope)
	}
	return permitted
}

// provable is throughout for an answer that no private rule could change.
func (a *authority) provable(key string, p Pattern) bool {
	return a.throughout(key, p) && !a.engine.mayHide(key, p)
}

// barred reports whether the caller may be told that a forbid takes a key
// away on every name of p.
func (a *authority) barred(key string, p Pattern) bool {
	return slices.ContainsFunc(a.rules, func(r rule) bool { return !r.hidden && r.takes(key, p) })
}

// takes reports whether a rule forbids a key on every name of p.
func (r *rule) takes(key string, p Pattern) bool {
	return r.forbid && r.when == "" && r.selects(key) && p.under(r.scope)
}

// nowhere reports whether the caller may be told that a key is denied on every
// name of p.
func (a *authority) nowhere(key string, p Pattern) bool {
	if a.barred(key, p) {
		return true
	}
	if a.engine.mayHide(key, p) {
		return false
	}
	return slices.ContainsFunc(a.rules, func(r rule) bool { return r.takes(key, p) }) ||
		!slices.ContainsFunc(a.rules, func(r rule) bool {
			return !r.forbid && r.selects(key) && p.Reaches(r.scope)
		})
}

// below reports whether a key is provably allowed on a place and on all that
// is below it.
func (a *authority) below(key string, p Pattern) bool {
	return a.provable(key, p) && !slices.ContainsFunc(a.rules, func(r rule) bool {
		return r.forbid && r.selects(key) && p.touches(exactly(r.scope))
	})
}

// canList reports whether the caller can list the collection that this name
// would be in, and so may learn that there is no such resource (§4.3).
func (a *authority) canList(name Name) bool {
	return slices.ContainsFunc(a.engine.reads(name), func(m *Method) bool {
		return m.Shape.Operation == OpList && a.canRead(m, Row{Name: name}, false)
	})
}

// canRead reports whether the caller can call a Get or List that returns the
// row. Without its facts, only what no row can change counts.
func (a *authority) canRead(read *Method, row Row, withFacts bool) bool {
	proved := false
	for i := range read.Requirements {
		r := &read.Requirements[i]
		if r.Condition != "" {
			continue
		}
		site, ok := r.site(row.Name)
		if !ok || a.at(r.Permission.Key, site) != allowed &&
			!(withFacts && site == row.Name && a.allows(r.Permission.Key, row)) {
			return false
		}
		proved = true
	}
	return proved
}

// sees reports whether the caller can get the row or list it.
func (a *authority) sees(row Row) bool {
	return slices.ContainsFunc(a.engine.reads(row.Name), func(m *Method) bool { return a.canRead(m, row, true) })
}

// canObserve reports whether some Get or List shows the caller every name of
// p, so that it learns nothing new if there is none (§4.3).
func (a *authority) canObserve(p Pattern) bool {
	return slices.ContainsFunc(a.engine.in.Methods, func(m *Method) bool {
		if m.Disposition != ByRequirements || m.Shape == nil || !anyOverlaps(m.Shape.Resource.Patterns, p) ||
			m.Shape.Operation != OpGet && m.Shape.Operation != OpList {
			return false
		}
		proved := false
		for i := range m.Requirements {
			r := &m.Requirements[i]
			if r.Condition != "" {
				continue
			}
			site := p
			switch r.Binding.Target.Kind {
			case OnRoot:
				site = Pattern{}
			case OnParent, OnParentOf:
				site = p.parent()
			}
			if r.Binding.Target.Kind != OnRoot && !anyOverlaps(r.Binding.domain(), site) ||
				!a.provable(r.Permission.Key, site) {
				return false
			}
			proved = true
		}
		return proved
	})
}

// mayMiss reports whether the caller may learn that no name of p has a
// resource, when a key was needed on one.
func (a *authority) mayMiss(key string, p Pattern) bool {
	return !a.nowhere(key, p) && (a.provable(key, p) || a.canObserve(p))
}

// predicates returns those that a decision about a key at a name, or on some
// name of a pattern, depends on.
func (a *authority) predicates(key string, touches func(scope Name) bool) []string {
	var needed []string
	for i := range a.rules {
		r := &a.rules[i]
		if r.when != "" && r.selects(key) && touches(r.scope) && !slices.Contains(needed, r.when) {
			needed = append(needed, r.when)
		}
	}
	return needed
}
