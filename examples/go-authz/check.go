package authz

import (
	"context"
	"slices"
)

// Allows decides one permission on one row, for a handler policy or for a
// handler that has more to check than its method declares. A nil error means
// that it is allowed. The refusal names the permission and the row.
func (e *Engine) Allows(ctx context.Context, caller *Caller, key string, row Row) error {
	a, err := e.authority(ctx, caller)
	if err != nil {
		return e.fault(ctx, err)
	}
	if !a.allows(key, row) {
		return e.Deny(key, string(row.Name))
	}
	return nil
}

// AllowsEverywhere decides one permission on every resource that has it, now
// or later. It is refused if a rule that the caller cannot name may say
// otherwise (§3.6).
func (e *Engine) AllowsEverywhere(ctx context.Context, caller *Caller, key string) error {
	a, err := e.authority(ctx, caller)
	if err != nil {
		return e.fault(ctx, err)
	}
	p := e.in.Permission(key)
	if p == nil || slices.ContainsFunc(p.patterns, func(pattern Pattern) bool { return !a.provable(key, pattern) }) {
		return e.Deny(key, "")
	}
	return nil
}

// AllowsSomewhere decides whether the caller holds a permission on anything
// that there can be, for a policy that decides before it knows the resource.
// It takes into account only grants that the caller can know of.
func (e *Engine) AllowsSomewhere(ctx context.Context, caller *Caller, key string) error {
	a, err := e.authority(ctx, caller)
	if err != nil {
		return e.fault(ctx, err)
	}
	if !slices.ContainsFunc(a.rules, func(r rule) bool { return !r.forbid && !r.hidden && r.selects(key) }) {
		return e.Deny(key, "")
	}
	return nil
}
