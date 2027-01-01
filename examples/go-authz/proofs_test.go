package authz

import (
	"fmt"
	"log/slog"
	"os"
	"slices"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"

	"example.com/authz/authzv1"
)

func proving(t *testing.T) *Engine {
	t.Helper()
	data, err := os.ReadFile("../../tests/fixtures/library.pb")
	if err != nil {
		t.Fatal(err)
	}
	set := new(descriptorpb.FileDescriptorSet)
	if err := proto.Unmarshal(data, set); err != nil {
		t.Fatal(err)
	}
	in, err := Interpret(set, "library.v1.LibraryService", "library.options.v1")
	if err != nil {
		t.Fatal(err)
	}
	return &Engine{in: in, policy: &Policy{}, logger: slog.New(slog.DiscardHandler)}
}

func (e *Engine) prove(t *testing.T, caller *Caller, anchor Name) []claim {
	t.Helper()
	a, err := e.authority(t.Context(), caller)
	if err != nil {
		t.Fatal(err)
	}
	return e.proofs.find(a, caller.Rights(), anchor, authzv1.Profile_PROFILE_SCOPED_CLAIMS)
}

// reader returns a caller that can read everything.
func reader(change func(*Caller)) *Caller {
	caller := &Caller{
		Subject: "ada", Context: "1", Expiry: time.Now().Add(time.Hour),
		Grants: []Grant{{Selectors: []Selector{{ResourceType: "*", Class: Read}}}},
	}
	if change != nil {
		change(caller)
	}
	return caller
}

func TestCallersWithTheSameRightsShareProofs(t *testing.T) {
	e := proving(t)
	books, authors := Limit{"library.example/Book", Read}, Limit{"library.example/Author", Read}
	north := Grant{Scope: "branches/north", Selectors: []Selector{{ResourceType: "*", Class: Create}, {ResourceType: "*", Class: Update}}}
	first := reader(func(c *Caller) {
		c.Ceiling = AtMost(books, authors)
		c.Grants = append(c.Grants, north)
	})
	if len(e.prove(t, first, "")) == 0 {
		t.Fatal("there is nothing to share")
	}
	for about, one := range map[string]struct {
		change func(*Caller)
		isSame bool
	}{
		"another session":          {func(c *Caller) { c.Context = "2" }, true},
		"an agent":                 {func(c *Caller) { c.Agent = "helper" }, true},
		"another order of grants":  {func(c *Caller) { slices.Reverse(c.Grants) }, true},
		"another order of limits":  {func(c *Caller) { c.Ceiling = AtMost(authors, books) }, true},
		"another order of classes": {func(c *Caller) { c.Grants[1].Selectors = []Selector{north.Selectors[1], north.Selectors[0]} }, true},
		"another user":             {func(c *Caller) { c.Subject = "ben" }, false},
		"no ceiling":               {func(c *Caller) { c.Ceiling = nil }, false},
		"a ceiling of nothing":     {func(c *Caller) { c.Ceiling = AtMost() }, false},
		"a limit of a grant":       {func(c *Caller) { c.Grants[1].Ceiling = AtMost() }, false},
		"a limit somewhere":        {func(c *Caller) { c.ScopedCeilings = []ScopedCeiling{{Ceiling: AtMost(books)}} }, false},
		"one grant less":           {func(c *Caller) { c.Grants = c.Grants[:1] }, false},
		"one grant somewhere else": {func(c *Caller) { c.Grants[1].Scope = "branches/south" }, false},
		"a condition":              {func(c *Caller) { c.Grants[1].When = "book_owner" }, false},
		"a forbid":                 {func(c *Caller) { c.Grants[1].Forbid = true }, false},
		"what the policy assigns":  {func(c *Caller) { c.Stored = true }, false},
	} {
		other := reader(func(c *Caller) {
			c.Ceiling = AtMost(books, authors)
			c.Grants = append(c.Grants, north)
			one.change(c)
		})
		before := len(e.proofs.known)
		e.prove(t, other, "")
		if added := len(e.proofs.known) - before; (added == 0) != one.isSame {
			t.Errorf("%s: %d more proofs", about, added)
		}
	}
}

func TestProofsAreBounded(t *testing.T) {
	e := proving(t)
	caller := reader(nil)
	first := Name("branches/0")
	for i := range maxProofs + 1 {
		e.prove(t, caller, Name(fmt.Sprintf("branches/%d", i)))
	}
	if len(e.proofs.known) != maxProofs || len(e.proofs.order) != maxProofs {
		t.Errorf("it keeps %d", len(e.proofs.known))
	}
	if slices.ContainsFunc(e.proofs.order, func(key proofKey) bool { return key.anchor == first }) {
		t.Error("the oldest is still there")
	}
	if len(e.prove(t, caller, first)) == 0 {
		t.Error("it is not proven again")
	}
}
