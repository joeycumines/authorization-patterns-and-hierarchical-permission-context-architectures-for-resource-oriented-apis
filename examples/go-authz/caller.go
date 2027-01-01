package authz

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json/v2"
	"errors"
	"fmt"
	"slices"
	"strings"
	"time"
)

// Caller is who makes a call and what it holds. A service makes one from what
// authentication has verified and from its own records, and never from the
// request. The zero Caller is refused.
//
// The same function has to make it for the calls themselves and for
// [Engine.Query], or a client is told something else than what is enforced.
type Caller struct {
	// Expiry is when the credential ends.
	Expiry time.Time
	// Ceiling is what the credential was consented to, or nil for no limit.
	Ceiling *Ceiling
	// Subject is the principal, such as a user or a machine.
	Subject string
	// Context identifies the subject together with its session, its consent and
	// all else that is known of it. A client drops what it was told when this
	// changes (§3.8). [ContextOf] makes it.
	Context string
	// Agent is who acts for the subject, or "". No decision depends on it, but
	// the ceilings of the caller are those that it got.
	Agent string
	// Grants are what the caller holds, whether or not the policy knows of it.
	Grants []Grant
	// ScopedCeilings limit this caller below certain scopes, such as a tenant.
	ScopedCeilings []ScopedCeiling
	// Stored adds what the policy assigns to the subject and its groups. Without
	// it, Grants are all there is.
	Stored bool
}

func (c *Caller) validate() error {
	switch {
	case c == nil:
		return errors.New("there is no caller")
	case c.Subject == "" || c.Context == "":
		return errors.New("a caller needs a subject and a context")
	case c.Expiry.IsZero():
		return errors.New("a caller needs an end")
	}
	return c.Ceiling.validate()
}

// ContextOf returns the [Caller.Context] for what is known of a caller. All that
// the caller is made from has to be in the JSON form of these facts, apart from
// what belongs to the revision of the engine: the same context at the same
// revision has to stand for the same rights. Leave out when the facts end, or
// each call of a session that is prolonged is a context of its own.
//
// It is not made from the rights themselves, because then it would change with
// a rule that the caller is not told of (§3.6). It is a digest that the caller
// sees, so a fact that is to be kept from the caller does not belong here.
func ContextOf(facts any) (string, error) {
	// Text that is not UTF-8 is an error here, and not replaced by what other
	// text would be replaced by too. A missing list is another fact than an empty
	// one.
	text, err := json.Marshal(facts, json.Deterministic(true), json.FormatNilSliceAsNull(true), json.FormatNilMapAsNull(true))
	if err != nil {
		return "", fmt.Errorf("the facts about a caller: %w", err)
	}
	return digest(fmt.Sprintf("%T", facts), string(text))[:32], nil
}

// Rights returns a digest of all that decisions about the caller depend on
// besides the policy. It is the same for the same rights in whatever order they
// are given, so a test can compare callers by it.
func (c *Caller) Rights() string {
	parts := []string{c.Subject, fmt.Sprint(c.Stored), c.Ceiling.String()}
	parts = append(parts, sorted(c.ScopedCeilings, func(s ScopedCeiling) string {
		return fmt.Sprintf("below %q %s", s.Scope, s.Ceiling)
	})...)
	parts = append(parts, sorted(c.Grants, func(g Grant) string {
		selectors := sorted(g.Selectors, func(s Selector) string {
			return fmt.Sprintf("%q %q %q", s.ResourceType, s.Class, s.Operation)
		})
		return fmt.Sprintf("grant %q %q %t %t %s %q %q", g.Scope, g.When, g.Forbid, g.Private, g.Ceiling,
			slices.Sorted(slices.Values(g.Roles)), selectors)
	})...)
	return digest(parts...)
}

// String writes a ceiling for a reader of logs.
func (c *Ceiling) String() string {
	if c == nil {
		return "unlimited"
	}
	return fmt.Sprintf("at most %q", sorted(c.limits, func(l Limit) string { return string(l.Class) + " " + l.ResourceType }))
}

func sorted[T any](values []T, text func(T) string) []string {
	texts := make([]string, len(values))
	for i, value := range values {
		texts[i] = text(value)
	}
	slices.Sort(texts)
	return texts
}

// digest keeps two lists apart that read the same when joined.
func digest(parts ...string) string {
	out := &strings.Builder{}
	for _, part := range parts {
		fmt.Fprintf(out, "%d:%s", len(part), part)
	}
	sum := sha256.Sum256([]byte(out.String()))
	return hex.EncodeToString(sum[:])
}
