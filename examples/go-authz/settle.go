package authz

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"

	"google.golang.org/grpc/codes"
)

// screen returns the refusal that no row can change, if there is one.
func (c *Call) screen() *Error {
	p, shape := c.plan, c.method.Shape
	c.wrong = p.invalid || p.blank != nil || shape != nil && !shape.Binding.PerItem && p.place.kind == unbound
	if !c.isBatch() && len(p.checks) == 0 {
		return c.engine.Deny(c.method.primary(), "")
	}
	for i := range p.checks {
		if c.denies(&p.checks[i]) {
			return c.engine.deny(&p.checks[i])
		}
	}
	if !c.isBatch() {
		return nil
	}
	c.refused = p.blank != nil && !c.mayReport(p.blank)
	for _, it := range p.items {
		err := c.screenItem(it)
		c.screened = append(c.screened, err)
		c.refused = c.refused || !p.partial && isDenial(err)
		c.wrong = c.wrong || !p.partial && isInvalid(err)
	}
	if c.refused && !slices.ContainsFunc(p.checks, c.isOpen) {
		return c.batchDenial()
	}
	return nil
}

func isDenial(err *Error) bool { return err != nil && err.Code == codes.PermissionDenied }

func isInvalid(err *Error) bool { return err != nil && err.Code == codes.InvalidArgument }

// denies reports whether the request and the policy settle a check against
// the caller.
func (c *Call) denies(k *check) bool {
	key := k.permission.Key
	switch {
	case !c.authority.caller.Ceiling.permits(k.permission) || k.place.kind == unbound:
		return true
	case k.place.kind == single:
		return c.authority.at(key, k.place.name) == refused
	case c.isSearch(k):
		return c.authority.barred(key, k.place.pattern)
	case k.target.Kind == OnResource:
		return c.authority.nowhere(key, k.place.pattern)
	default:
		return !c.authority.provable(key, k.place.pattern)
	}
}

// isSearch reports whether a check is that of a Search on many parents. It
// does not refuse the call, but leaves parents out.
func (c *Call) isSearch(k *check) bool {
	if c.method.ItemFilter == nil || k.place.kind != wildcard || k.target.Kind == OnResource {
		return false
	}
	first := &c.method.Requirements[0]
	return first.Binding.Target == k.target && first.Permission == k.permission
}

// isOpen reports whether a check that is not denied needs a row.
func (c *Call) isOpen(k check) bool {
	return k.place.kind == single && c.authority.at(k.permission.Key, k.place.name) == pending ||
		k.place.kind == wildcard && (k.target.Kind == OnResource || c.isSearch(&k))
}

func (c *Call) needsRows() bool {
	return slices.ContainsFunc(c.units(), func(it *item) bool { return slices.ContainsFunc(it.checks, c.isOpen) })
}

// screenItem judges an item of a batch in the order of §4.3: what it names,
// then whether it names anything.
func (c *Call) screenItem(it *item) *Error {
	isUnbound := it.named && it.place.kind == unbound || !it.named && len(it.checks) == 0 && c.method.Shape != nil
	for i := range it.checks {
		k := &it.checks[i]
		if k.place.kind == unbound {
			isUnbound = true
			if c.authority.caller.Ceiling.permits(k.permission) {
				continue
			}
		}
		if c.denies(k) {
			return c.engine.deny(k)
		}
	}
	switch {
	case !isUnbound && !it.invalid:
		return nil
	case !isUnbound || c.mayReport(it):
		return c.engine.Fail(codes.InvalidArgument)
	}
	for i := range it.checks {
		if it.checks[i].place.kind == unbound {
			return c.engine.deny(&it.checks[i])
		}
	}
	return c.engine.Deny(c.method.primary(), "")
}

// mayReport reports whether the caller may learn that an item names nothing,
// or that a batch is empty: it holds all that the item needs, wherever an
// item of this batch can be.
func (c *Call) mayReport(it *item) bool {
	region, ok := c.region()
	if !ok || len(it.checks) == 0 && !it.named {
		return false
	}
	return !slices.ContainsFunc(it.checks, func(k check) bool {
		if k.target.Kind == OnRoot {
			return !c.authority.throughout(k.permission.Key, Pattern{})
		}
		return !c.authority.below(k.permission.Key, region)
	})
}

// region returns where all items of a batch have to be.
func (c *Call) region() (Pattern, bool) {
	if parent := c.plan.parent; parent != nil {
		switch parent.place.kind {
		case single:
			return exactly(parent.place.name), true
		case wildcard:
			return parent.place.pattern, true
		}
		return Pattern{}, false
	}
	if shape := c.method.Shape; shape != nil {
		return Pattern{}, shape.Binding.PerItem && shape.Binding.atRoot()
	}
	seen := false
	for i := range c.method.Requirements {
		if binding := &c.method.Requirements[i].Binding; binding.PerItem {
			if !binding.atRoot() {
				return Pattern{}, false
			}
			seen = true
		}
	}
	return Pattern{}, seen
}

// atRoot reports whether a binding names only the root or what is right below.
func (b *Binding) atRoot() bool {
	return b.Target.Kind == OnRoot || !slices.ContainsFunc(b.Patterns, func(p Pattern) bool {
		if b.Target.Kind != OnParent {
			p = p.parent()
		}
		return !p.isRoot()
	})
}

// batchDenial refuses a batch without telling for which item.
func (c *Call) batchDenial() *Error {
	supplied := ""
	if c.plan.parent != nil {
		supplied = c.plan.parent.supplied
	}
	return c.engine.Deny(c.method.primary(), supplied)
}

// primaryDenial names the method's own permission and the name supplied for it.
func (c *Call) primaryDenial() *Error { return c.primaryOf(c.plan.checks) }

func (c *Call) primaryOf(checks []check) *Error {
	key := c.method.primary()
	for i := range checks {
		if checks[i].permission.Key == key {
			return c.engine.deny(&checks[i])
		}
	}
	return c.engine.Deny(key, "")
}

// evidence is what the storage says about the names of a request. The zero
// value says nothing.
type evidence struct {
	rows    map[Name]Row
	matches map[string][]Row
}

func (e *evidence) lacks(name Name) bool {
	_, exists := e.rows[name]
	return e.rows != nil && !exists
}

// subject is a resource that has to exist.
type subject struct {
	name Name
	// addressed: it is what the method or the item is about.
	addressed bool
}

// subjects returns what has to exist for a unit of [Call.units]. It is all that
// the unit names if the engine ends it, since a missing resource comes before
// whatever else is wrong (§4.3). Otherwise it is what the unit acts on, and the
// handler finds out about the rest.
func (c *Call) subjects(i int, unit *item) []subject {
	var found []subject
	creates, p := c.creates(unit), c.plan
	if name, ok := c.member(unit); ok && !creates {
		found = append(found, subject{name, true})
	}
	isEnd := c.wrong
	if p.partial {
		// The handler answers only for its items.
		isEnd = i == 0 || isInvalid(c.screened[i-1])
	}
	if !isEnd {
		return found
	}
	add := func(at place, addressed bool) {
		if at.kind == single && c.engine.in.declares(at.name) {
			found = append(found, subject{at.name, addressed})
		}
	}
	if !creates {
		add(unit.place, true)
	}
	for j := range unit.checks {
		k := &unit.checks[j]
		addressed := c.isAddressed(k) && k.target.Kind == OnResource
		if k.target.Kind == OnResource && k.permission.Class == Create || creates && addressed {
			continue
		}
		add(k.place, addressed)
	}
	// Whether the parent exists is only for a caller who holds all that the
	// batch needs anywhere under it.
	if i == 0 && !p.partial && p.parent != nil && !slices.ContainsFunc(p.items, func(it *item) bool { return !c.mayReport(it) }) {
		add(p.parent.place, true)
	}
	return found
}

// member returns the row that a unit is about, if the call needs it to exist.
func (c *Call) member(unit *item) (Name, bool) {
	at := unit.place
	if shape := c.method.Shape; shape != nil {
		switch shape.Operation {
		case OpList, OpCreate, OpBatchCreate:
			return "", false
		}
	} else if acted := acts(unit.checks); acted != nil {
		if acted.permission.Class == Create && acted.target.Kind == OnResource {
			return "", false
		}
		at = acted.place
	}
	if c.method.ItemFilter != nil || c.method.ServerStreaming || at.kind != single || at.name == Root {
		return "", false
	}
	return at.name, true
}

// acts returns the check of the strongest change to something that exists. In
// a move that is the source. Without one it is the creation.
func acts(checks []check) *check {
	var strongest *check
	best := -1
	for i := range checks {
		k := &checks[i]
		strength := map[AccessClass]int{Read: 0, Create: 2, Admin: 3, Execute: 3, Update: 4, Delete: 5}[k.permission.Class]
		if strength > 2 && k.permission.Class != Delete && guardsCreation(k, checks) {
			strength = 1
		}
		if strength > best {
			strongest, best = k, strength
		}
	}
	return strongest
}

// guardsCreation reports whether a check only adds to that of a creation.
func guardsCreation(k *check, checks []check) bool {
	return (k.permission.Class != Update || k.target.Kind != OnResource) &&
		slices.ContainsFunc(checks, func(other check) bool {
			return other.permission.Class == Create && other.permission.ResourceType == k.permission.ResourceType &&
				other.place.kind == single && k.place.kind == single && other.place.name == k.place.name
		})
}

// creates reports whether a missing resource is created by a unit.
func (c *Call) creates(unit *item) bool {
	if c.method.Shape != nil {
		return unit.upsert
	}
	acted := acts(unit.checks)
	return acted != nil && acted.permission.Class == Update && acted.target.Kind == OnResource &&
		slices.ContainsFunc(unit.checks, func(k check) bool {
			return k.permission.Class == Create && k.permission.ResourceType == acted.permission.ResourceType &&
				k.target.Kind != OnRoot && k.target.Path == acted.target.Path
		})
}

// read asks the storage for all that the call depends on, at once.
func (c *Call) read(ctx context.Context, rows Rows) (*evidence, error) {
	found := &evidence{rows: map[Name]Row{}, matches: map[string][]Row{}}
	needed := map[Name]bool{}
	ranges := map[string]Pattern{}
	predicates := map[string]bool{}
	need := func(key string, touches func(Name) bool) {
		for _, name := range c.authority.predicates(key, touches) {
			predicates[name] = true
		}
	}
	for i, unit := range c.units() {
		if i > 0 && isDenial(c.screened[i-1]) {
			continue
		}
		for _, s := range c.subjects(i, unit) {
			needed[s.name] = true
		}
		for j := range unit.checks {
			k := &unit.checks[j]
			switch {
			case !c.isOpen(*k):
			case k.place.kind == single:
				needed[k.place.name] = true
				need(k.permission.Key, func(scope Name) bool { return scope.Covers(k.place.name) })
			default:
				ranges[k.place.pattern.String()] = k.place.pattern
				need(k.permission.Key, k.place.pattern.Reaches)
			}
		}
	}
	names := slices.SortedFunc(maps.Keys(needed), compareNames)
	conditions := slices.Sorted(maps.Keys(predicates))
	if len(names) > 0 {
		list, err := rows.Find(ctx, names, conditions)
		if err != nil {
			return nil, fmt.Errorf("find: %w", err)
		}
		for _, row := range list {
			if !needed[row.Name] {
				return nil, fmt.Errorf("find: %q was not asked for", row.Name)
			}
			found.rows[row.Name] = row
		}
	}
	for text, p := range ranges {
		list, err := rows.Match(ctx, p, conditions)
		if err != nil {
			return nil, fmt.Errorf("match %s: %w", text, err)
		}
		if slices.ContainsFunc(list, func(row Row) bool { return !p.Matches(row.Name) }) {
			return nil, fmt.Errorf("match %s: another name was returned", text)
		}
		found.matches[text] = list
	}
	return found, nil
}

// conclude decides the call. What the caller learns first is that it is
// denied, then that something does not exist, then that the request is wrong.
func (c *Call) conclude(ctx context.Context, found *evidence) error {
	p := c.plan
	units := c.units()
	whole := c.judge(ctx, 0, units[0], found)
	if whole.denial != nil {
		return whole.denial
	}
	if c.refused {
		return c.batchDenial()
	}
	missing := whole.missing
	failed := map[int]*Error{}
	for i, unit := range units[1:] {
		err := c.screened[i]
		if isDenial(err) {
			failed[i] = err
			continue
		}
		switch v := c.judge(ctx, i+1, unit, found); {
		case v.denial != nil:
			err = v.denial
		case v.missing:
			err = c.engine.Fail(codes.NotFound)
		}
		if err == nil {
			continue
		}
		failed[i] = err
		if !p.partial {
			if isDenial(err) {
				return c.batchDenial()
			}
			missing = missing || err.Code == codes.NotFound
		}
	}
	switch {
	case missing:
		return c.engine.Fail(codes.NotFound)
	case p.partial && len(p.items) > 0 && len(failed) == len(p.items):
		// The operation fails with this error, and the call succeeds.
		c.failed, c.settled = failed, true
		return c.engine.allFailed(c.method.Batch, failed)
	case c.wrong:
		return c.engine.Fail(codes.InvalidArgument)
	}
	c.failed, c.settled = failed, true
	return nil
}

// verdict is what the rows make of the operation or of one item.
type verdict struct {
	denial  *Error
	missing bool
}

// The groups of the causes of a denial, in the order in which they count
// (§4.3). The first two do not depend on whether the row exists.
const (
	// undisclosed: a check on the addressed field that keeps from the caller
	// that the row is missing.
	undisclosed = iota
	// independent: a check on another field.
	independent
	// matched: a check on the addressed field that the row fails.
	matched
)

// judge decides the open checks of a unit, and whether what it needs exists.
func (c *Call) judge(ctx context.Context, unit int, of *item, found *evidence) verdict {
	j := &judge{call: c, unit: of, found: found, creates: c.creates(of), group: matched + 1}
	place, hasPlace := j.addressedRow()
	for i := range of.checks {
		k := &of.checks[i]
		if !c.isOpen(*k) {
			continue
		}
		switch {
		case k.place.kind == single:
			j.row(i, k, hasPlace && place == k.place.name)
		case c.isSearch(k):
			c.parents = []Name{}
			for _, row := range found.matches[k.place.pattern.String()] {
				if c.authority.allows(k.permission.Key, row) {
					c.parents = append(c.parents, row.Name)
				}
			}
		default:
			j.wildcard(ctx, i, k)
		}
	}
	for _, s := range c.subjects(unit, of) {
		if found.lacks(s.name) {
			j.lack(s.addressed)
		}
	}
	if j.refused {
		return verdict{denial: j.cause}
	}
	return verdict{missing: j.missing}
}

type judge struct {
	call  *Call
	unit  *item
	found *evidence
	// cause is what a denial would name, from its group and check on.
	cause *Error
	group int
	order int
	// creates: a missing row is created.
	creates bool
	refused bool
	missing bool
}

func (j *judge) explain(group, order int, denial *Error) {
	if group < j.group || group == j.group && order < j.order {
		j.group, j.order, j.cause = group, order, denial
	}
}

// addressedRow returns the row that the request is about.
func (j *judge) addressedRow() (Name, bool) {
	if j.unit.named {
		return j.unit.place.name, j.unit.place.kind == single
	}
	for i := range j.unit.checks {
		k := &j.unit.checks[i]
		if j.call.isAddressed(k) && k.target.Kind != OnParentOf {
			return k.place.name, k.place.kind == single
		}
	}
	return "", false
}

// isAddressed reports whether a check is on the field that the method
// addresses.
func (c *Call) isAddressed(k *check) bool {
	target, _ := c.method.addressed()
	return (target.Kind == OnRoot) == (k.target.Kind == OnRoot) && target.Path == k.target.Path
}

// row decides a check on a single name. If isPlace, that is the name that the
// request is about, whichever field it is in.
func (j *judge) row(order int, k *check, isPlace bool) {
	a, denial := j.call.authority, j.call.engine.deny(k)
	discloses := a.canList(k.place.name)
	group := independent
	if j.call.isAddressed(k) {
		group = matched
		if k.target.Kind == OnParentOf {
			group = undisclosed
		}
	}
	addressed := group == matched || group == independent && isPlace
	if group == matched && !discloses {
		j.explain(undisclosed, order, denial)
	}
	if group == independent && isPlace {
		j.explain(independent, order, denial)
	}
	row, exists := j.found.rows[k.place.name]
	switch {
	case exists && a.allows(k.permission.Key, row):
	case !exists && discloses && !j.creates:
		if group == independent {
			j.explain(independent, order, denial)
		}
		j.lose(addressed)
	default:
		j.explain(group, order, denial)
		j.refused = true
	}
}

// wildcard decides a check on the one resource that a "-" has to stand for.
func (j *judge) wildcard(ctx context.Context, order int, k *check) {
	a, denial := j.call.authority, j.call.engine.deny(k)
	key, p := k.permission.Key, k.place.pattern
	addressed, discloses := j.call.isAddressed(k), a.mayMiss(key, p)
	group := independent
	if addressed {
		group = matched
		if !discloses {
			j.explain(undisclosed, order, denial)
		}
	}
	rows := j.found.matches[p.String()]
	if addressed {
		// A check on another field can be about the same row.
		for i := range j.unit.checks {
			other := &j.unit.checks[i]
			if other.place.kind == single && j.call.isOpen(*other) && !j.call.isAddressed(other) &&
				slices.ContainsFunc(rows, func(row Row) bool { return row.Name == other.place.name }) {
				j.explain(independent, i, j.call.engine.deny(other))
			}
		}
	}
	switch {
	case len(rows) == 0:
		if !addressed {
			j.explain(independent, order, denial)
		}
		if discloses {
			j.lose(addressed)
		} else {
			j.refused = true
		}
	case len(rows) > 1:
		_ = j.call.engine.fault(ctx, errors.New(k.permission.ResourceType+": an ID is not unique across parents"))
		if addressed {
			j.explain(matched, 0, j.call.primaryOf(j.unit.checks))
		} else {
			j.explain(independent, order, denial)
		}
		j.refused = true
	case !a.allows(key, rows[0]):
		j.explain(group, order, denial)
		j.refused = true
	case addressed && !j.call.isBatch():
		j.call.target = rows[0].Name
	}
}

// lose: the caller may learn that a row is missing, unless another check on
// the addressed row keeps it.
func (j *judge) lose(addressed bool) {
	if addressed && j.cause != nil && j.group == undisclosed {
		j.refused = true
		return
	}
	j.lack(addressed)
}

// lack: the caller may learn that a row is missing.
func (j *judge) lack(addressed bool) {
	j.missing = j.missing || !addressed || !j.unit.spares
}
