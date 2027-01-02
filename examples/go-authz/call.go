package authz

import (
	"context"
	"fmt"
	"slices"
	"strings"

	"google.golang.org/grpc/codes"
)

// Rows reads the resources that a decision depends on. The handler implements
// it on the transaction that has the effect, so that both see one state.
type Rows interface {
	// Find returns the resources that exist among these names.
	Find(ctx context.Context, names []Name, predicates []string) ([]Row, error)
	// Match returns every resource whose name has the pattern.
	Match(ctx context.Context, pattern Pattern, predicates []string) ([]Row, error)
}

// Call is a call that the policy alone does not refuse.
type Call struct {
	engine    *Engine
	method    *Method
	authority *authority
	plan      *plan
	// screened are the errors of the items before any row is read.
	screened []*Error
	// failed are the errors of the items of a partial batch.
	failed  map[int]*Error
	target  Name
	parents []Name
	// refused: the items of the batch are denied, unless the operation is
	// denied for a reason of its own.
	refused bool
	// wrong: the whole request is refused if it is authorized and all that it
	// names exists.
	wrong   bool
	settled bool
}

// Settled reports whether the call is allowed, whatever is stored. A handler
// must not have an effect before.
func (c *Call) Settled() bool { return c.settled }

// Settle decides what depends on stored rows, and reports whatever else is
// wrong with an authorized request. The error is what the caller is told.
func (c *Call) Settle(ctx context.Context, rows Rows) error {
	if c.settled {
		return nil
	}
	found, err := c.read(ctx, rows)
	if err != nil {
		return c.engine.fault(ctx, err)
	}
	return c.conclude(ctx, found)
}

// Refuse returns the denial of the call, for one that cannot be settled.
func (c *Call) Refuse() error {
	if c.method.Disposition != ByRequirements {
		return c.engine.Deny("", "")
	}
	return c.primaryDenial()
}

// Target returns the resource that a wildcard Get found, or "".
func (c *Call) Target() Name { return c.target }

// Failed returns the errors of the items that a partial batch must not do, by
// their index in the request.
func (c *Call) Failed() map[int]*Error { return c.failed }

// AllFailed returns the error of a partial batch of which every item failed,
// for the reasons that the engine found or for those of the handler.
func (c *Call) AllFailed(failed map[int]*Error) *Error {
	return c.engine.allFailed(c.method.Batch, failed)
}

// Parents returns the parents that a Search with a "-" for one looks in. Any
// other Search looks where its request says, and the result is false.
func (c *Call) Parents() ([]Name, bool) { return c.parents, c.parents != nil }

// Shows reports whether a Search returns this row.
func (c *Call) Shows(row Row) bool {
	filter := c.method.ItemFilter
	return c.settled && filter != nil && (c.parents == nil || slices.Contains(c.parents, row.Name.Parent())) &&
		c.authority.allows(filter.Key, row)
}

// ShowsIf returns the predicates that Shows depends on.
func (c *Call) ShowsIf() []string {
	if c.method.ItemFilter == nil {
		return nil
	}
	return c.authority.predicates(c.method.ItemFilter.Key, func(Name) bool { return true })
}

// Taken returns the error of a creation or a move whose name has a resource
// already. It says so only to a caller who can read that resource (§4.3).
func (c *Call) Taken(ctx context.Context, row Row) error {
	for i, unit := range c.units() {
		creation := c.creation(unit)
		if creation == nil {
			continue
		}
		created := row.Name
		if creation.target.Kind != OnResource {
			created = row.Name.Parent()
			if unit.id != "" && !strings.HasSuffix(string(row.Name), "/"+unit.id) {
				continue
			}
		}
		if creation.place.name != created {
			continue
		}
		switch {
		case c.authority.sees(row):
			return c.engine.Fail(codes.AlreadyExists)
		case i > 0 && !c.plan.partial:
			return c.batchDenial()
		default:
			return c.engine.deny(creation)
		}
	}
	return c.engine.fault(ctx, fmt.Errorf("%s does not create %q", c.method.RPC, row.Name))
}

// units returns the whole operation as an item, and then the items.
func (c *Call) units() []*item {
	p := c.plan
	whole := &item{
		checks: p.checks, place: p.place, named: p.place.kind != unbound, id: p.id, upsert: p.upsert, spares: p.spares,
	}
	return append([]*item{whole}, p.items...)
}

// creation returns the check of the creation that a unit asks for.
func (c *Call) creation(unit *item) *check {
	shape := c.method.Shape
	if shape != nil && shape.Operation != OpCreate && shape.Operation != OpBatchCreate {
		return nil
	}
	i := slices.IndexFunc(unit.checks, func(k check) bool {
		if k.permission.Class != Create || k.target.Kind == OnParentOf || k.place.kind != single {
			return false
		}
		resource := c.engine.in.resource(k.permission.ResourceType)
		return resource != nil && (k.target.Kind == OnResource || slices.ContainsFunc(resource.Patterns, func(p Pattern) bool {
			return !p.isRoot() && p.parent().Matches(k.place.name)
		}))
	})
	if i < 0 {
		return nil
	}
	return &unit.checks[i]
}

func (c *Call) isBatch() bool { return c.method.Batch != nil }
