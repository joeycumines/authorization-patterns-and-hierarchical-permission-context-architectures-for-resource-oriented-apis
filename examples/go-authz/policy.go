package authz

import (
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"slices"
)

// Policy is what a service decides with, whoever calls. [New] checks it
// against the descriptors. Its JSON form has the names in the field tags.
//
// A service that gets everybody's rights from elsewhere, such as from the
// claims of an identity provider, has roles and privacy levels here and no
// assignments. What each caller holds is then in [Caller.Grants].
type Policy struct {
	Roles map[string][]Selector `json:"roles"`
	// Groups and Assignments count only for a caller with [Caller.Stored].
	Groups      map[string][]string `json:"groups"`
	Assignments []Assignment        `json:"grants"`
	// Ceilings limit every permit at or below a scope, whoever holds it.
	Ceilings []ScopedCeiling `json:"ceilings"`
	// VisibleParents says who can name a resource that has no Get and no List.
	VisibleParents []VisibleParent `json:"visibleParents"`
	// PrivacyLevels says where a rule may be that its subject cannot name.
	PrivacyLevels []PrivacyLevel `json:"privacyLevels"`
}

// ParsePolicy reads the JSON form of a policy with [ParseStrict]. Each scope has
// to be there. A missing one would be everything.
func ParsePolicy(data []byte) (*Policy, error) {
	policy := &Policy{}
	if err := ParseStrict(data, policy); err != nil {
		return nil, fmt.Errorf("policy: %w", err)
	}
	type scoped struct {
		Scope *Name `json:"scope"`
	}
	var lists struct {
		Grants         []scoped `json:"grants"`
		Ceilings       []scoped `json:"ceilings"`
		VisibleParents []scoped `json:"visibleParents"`
	}
	if err := json.Unmarshal(data, &lists); err != nil {
		return nil, fmt.Errorf("policy: %w", err)
	}
	for _, one := range slices.Concat(lists.Grants, lists.Ceilings, lists.VisibleParents) {
		if one.Scope == nil {
			return nil, errors.New(`policy: something has no scope, which is "" for everything`)
		}
	}
	return policy, nil
}

// ParseStrict reads a JSON document that says what callers may do. Whatever it
// has that nobody would read is an error, because that could be meant to forbid
// something: an unknown field, a second one of the same name, a name in another
// case, and text after the end. Nor is null a document, because it would change
// nothing of what is there, or leave everything out.
func ParseStrict(data []byte, into any) error {
	if jsontext.Value(data).Kind() == jsontext.KindNull {
		return errors.New("null is not a document")
	}
	return json.Unmarshal(data, into, json.RejectUnknownMembers(true))
}

// Selector picks permissions of a resource type, or of any for "*", by their
// class or by one operation.
type Selector struct {
	ResourceType string      `json:"resourceType"`
	Class        AccessClass `json:"accessClass"`
	Operation    string      `json:"operation"`
}

// Grant permits or forbids something at a scope and all that is below it. It
// has either roles or selectors.
type Grant struct {
	// Ceiling is the most that this permit can give, or nil. A forbid ignores it.
	Ceiling *Ceiling `json:"ceiling"`
	Scope   Name     `json:"scope"`
	// When names the predicate that has to hold for the resource in question.
	When      string     `json:"when"`
	Roles     []string   `json:"roles"`
	Selectors []Selector `json:"selectors"`
	// Forbid takes away what other grants permit.
	Forbid bool `json:"forbid"`
	// Private hides the grant from its subject (§3.6).
	Private bool `json:"private"`
}

// Assignment gives a grant to a subject or to a group of the policy.
type Assignment struct {
	Subject string `json:"subject"`
	Group   string `json:"group"`
	Grant
}

// VisibleParent lets a subject name a resource without reading it.
type VisibleParent struct {
	Subject string `json:"subject"`
	Scope   Name   `json:"scope"`
}

// PrivacyLevel admits private rules for a key at names that this pattern
// matches, and above them.
type PrivacyLevel struct {
	Key   string  `json:"key"`
	Level Pattern `json:"level"`
}

// UnmarshalText implements [encoding.TextUnmarshaler].
func (p *Pattern) UnmarshalText(text []byte) error {
	parsed, err := ParsePattern(string(text))
	*p = parsed
	return err
}

// Limit is a class of operations on a resource type, or on any for "*".
type Limit struct {
	ResourceType string      `json:"resourceType"`
	Class        AccessClass `json:"accessClass"`
}

// Ceiling is the most that a credential, a grant or a tenant can be allowed.
// The zero ceiling allows nothing. A nil ceiling is no limit, so whoever makes
// one from a claim has to tell an empty claim from a missing one.
type Ceiling struct {
	limits []Limit
}

// AtMost returns a ceiling that allows these classes and nothing else.
func AtMost(limits ...Limit) *Ceiling { return &Ceiling{slices.Clone(limits)} }

// UnmarshalJSON reads a ceiling from the list of its limits with [ParseStrict].
func (c *Ceiling) UnmarshalJSON(data []byte) error {
	return ParseStrict(data, &c.limits)
}

// MarshalJSON writes the list of the limits.
func (c *Ceiling) MarshalJSON() ([]byte, error) {
	if len(c.limits) == 0 {
		// Not null, which would be no limit at all.
		return []byte("[]"), nil
	}
	return json.Marshal(c.limits)
}

func (c *Ceiling) permits(p *Permission) bool {
	return c == nil || slices.ContainsFunc(c.limits, func(l Limit) bool {
		return l.Class == p.Class && (l.ResourceType == "*" || l.ResourceType == p.ResourceType)
	})
}

func (c *Ceiling) validate() error {
	if c == nil {
		return nil
	}
	for _, limit := range c.limits {
		if limit.ResourceType != "*" && !isType(limit.ResourceType) || !limit.Class.known() {
			return fmt.Errorf("ceiling: %v is not a limit", limit)
		}
	}
	return nil
}

// ScopedCeiling is a ceiling on everything at or below a scope.
type ScopedCeiling struct {
	Ceiling *Ceiling `json:"ceiling"`
	Scope   Name     `json:"scope"`
}

func (c AccessClass) known() bool {
	return slices.Contains([]AccessClass{Read, Create, Update, Delete, Admin, Execute}, c)
}

// selects reports whether a selector picks a permission. An operation that
// is marked explicit_grant_only is permitted by its own name alone (§3.7).
func (s Selector) selects(p *Permission, forbid bool) bool {
	switch {
	case s.ResourceType != "*" && s.ResourceType != p.ResourceType:
		return false
	case s.Operation != "":
		return s.Operation == p.Operation
	default:
		return s.Class == p.Class && (forbid || !p.ExplicitGrantOnly)
	}
}

func (g *Grant) selects(policy *Policy, p *Permission) bool {
	picks := func(s Selector) bool { return s.selects(p, g.Forbid) }
	return slices.ContainsFunc(g.Selectors, picks) || slices.ContainsFunc(g.Roles, func(role string) bool {
		return slices.ContainsFunc(policy.Roles[role], picks)
	})
}

// isPermitOf reports whether the subject itself holds this permit. It can
// then name the scope.
func (a *Assignment) isPermitOf(subject string) bool { return !a.Forbid && a.Subject == subject }

// appliesTo reports whether the assignment is for this subject.
func (a *Assignment) appliesTo(policy *Policy, subject string) bool {
	return a.Subject == subject || a.Group != "" && slices.Contains(policy.Groups[a.Group], subject)
}

// errCrossed is returned for a permit above a ceiling that takes away one of
// its keys. The ceiling cannot narrow it there (§3.3).
var errCrossed = errors.New("the permit reaches below a ceiling that excludes it")

// keys returns the permissions that a grant gives or takes at or below its
// scope, under these ceilings.
func (e *Engine) keys(g *Grant, credential *Ceiling, ceilings []ScopedCeiling) ([]string, error) {
	// Each ceiling at or above the grant narrows it. One below it cannot.
	var above, below []ScopedCeiling
	for _, c := range ceilings {
		if c.Scope.Covers(g.Scope) {
			above = append(above, c)
		} else if g.Scope.Covers(c.Scope) {
			below = append(below, c)
		}
	}
	var keys []string
	for _, p := range e.in.Permissions {
		if !anyReaches(p.patterns, g.Scope) || !g.selects(e.policy, p) {
			continue
		}
		if g.Forbid {
			keys = append(keys, p.Key)
			continue
		}
		takes := func(c ScopedCeiling) bool { return !c.Ceiling.permits(p) }
		if !credential.permits(p) || !g.Ceiling.permits(p) || slices.ContainsFunc(above, takes) {
			continue
		}
		for _, c := range below {
			if takes(c) && anyReaches(p.patterns, c.Scope) {
				return nil, fmt.Errorf("%s at %q: %w at %q", p.Key, g.Scope, errCrossed, c.Scope)
			}
		}
		keys = append(keys, p.Key)
	}
	return keys, nil
}

// validate checks a whole policy, so that what a caller can name and what is
// hidden from it follow from the policy as it is stored (§3.6).
func (e *Engine) validate() error {
	var errs []error
	fail := func(format string, args ...any) { errs = append(errs, fmt.Errorf(format, args...)) }
	for name, selectors := range e.policy.Roles {
		if name == "" || len(selectors) == 0 {
			fail("role %q: a role has a name and selectors", name)
		}
		for _, s := range selectors {
			if err := e.checkSelector(s, false); err != nil {
				fail("role %q: %w", name, err)
			}
		}
	}
	for name, subjects := range e.policy.Groups {
		if name == "" || slices.Contains(subjects, "") {
			fail("group %q: a group and its subjects have names", name)
		}
	}
	if err := e.checkCeilings(e.policy.Ceilings); err != nil {
		fail("%w", err)
	}
	for _, level := range e.policy.PrivacyLevels {
		p := e.in.Permission(level.Key)
		if p == nil || level.Level.isRoot() || !slices.ContainsFunc(p.patterns, func(q Pattern) bool {
			return len(level.Level.atoms) <= len(q.atoms) && level.Level.touches(q)
		}) {
			fail("privacy level %s for %q: the key has no such level", level.Level, level.Key)
		}
	}
	for _, v := range e.policy.VisibleParents {
		if v.Subject == "" || e.checkScope(v.Scope) != nil || !e.in.isResource(v.Scope) || e.hasRead(v.Scope) {
			fail("visible parent %q: only a resource without a Get and a List can be declared", v.Scope)
		}
	}
	if len(errs) == 0 {
		for i := range e.policy.Assignments {
			if err := e.checkAssignment(&e.policy.Assignments[i]); err != nil {
				fail("grant %d: %w", i, err)
			}
		}
	}
	return errors.Join(errs...)
}

// checkSelector checks what somebody writes now. An older release may have
// written it before an operation was retired, and then it picks nothing.
func (e *Engine) checkSelector(s Selector, mayBeRetired bool) error {
	if (s.Operation == "") == (s.Class == "") {
		return fmt.Errorf("%v names either a class or an operation", s)
	}
	if s.Class != "" && !s.Class.known() {
		return fmt.Errorf("access class %q is not known", s.Class)
	}
	if s.ResourceType != "*" && s.ResourceType != e.in.API+"/service" && e.in.resource(s.ResourceType) == nil {
		return fmt.Errorf("resource type %q is not declared", s.ResourceType)
	}
	if s.Operation != "" && (!operationGrammar.MatchString(s.Operation) ||
		!mayBeRetired && !slices.ContainsFunc(e.in.Permissions, func(p *Permission) bool { return s.selects(p, true) })) {
		return fmt.Errorf("operation %q is not declared", s.Operation)
	}
	return nil
}

func (e *Engine) checkScope(scope Name) error {
	if scope != Root {
		if _, err := ParseName(string(scope)); err != nil || !e.in.isResource(scope) {
			return fmt.Errorf("scope %q is not a resource of this API", scope)
		}
	}
	return nil
}

func (e *Engine) checkCeilings(ceilings []ScopedCeiling) error {
	for _, c := range ceilings {
		if c.Ceiling == nil {
			return fmt.Errorf("the ceiling at %q is missing", c.Scope)
		}
		if err := errors.Join(e.checkScope(c.Scope), c.Ceiling.validate()); err != nil {
			return err
		}
	}
	return nil
}

// CheckGrant reports what is wrong with a grant that somebody is about to
// store, for a service that keeps grants or bindings in a form of its own and
// turns them into [Caller.Grants]. What it accepts can still be refused for a
// caller whose ceilings it cannot be narrowed to.
func (e *Engine) CheckGrant(g Grant) error {
	if err := e.checkGrant(&g, false); err != nil {
		return err
	}
	if g.When != "" && !slices.Contains(e.predicates, g.When) {
		return fmt.Errorf("predicate %q is not registered", g.When)
	}
	_, err := e.keys(&g, nil, e.policy.Ceilings)
	return err
}

func (e *Engine) checkAssignment(a *Assignment) error {
	if (a.Subject == "") == (a.Group == "") {
		return errors.New("a grant is for either a subject or a group")
	}
	if err := e.CheckGrant(a.Grant); err != nil {
		return err
	}
	keys, err := e.keys(&a.Grant, nil, e.policy.Ceilings)
	if err != nil {
		return err
	}
	return e.checkPrivacy(a, keys)
}

// checkGrant checks a grant by itself, without any ceiling.
func (e *Engine) checkGrant(g *Grant, mayBeRetired bool) error {
	if err := errors.Join(e.checkScope(g.Scope), g.Ceiling.validate()); err != nil {
		return err
	}
	if (len(g.Roles) == 0) == (len(g.Selectors) == 0) {
		return errors.New("a grant has either roles or selectors")
	}
	for _, role := range g.Roles {
		if e.policy.Roles[role] == nil {
			return fmt.Errorf("role %q is not defined", role)
		}
	}
	for _, s := range g.Selectors {
		if err := e.checkSelector(s, mayBeRetired); err != nil {
			return err
		}
	}
	return nil
}
