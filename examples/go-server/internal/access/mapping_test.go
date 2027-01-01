package access

import (
	"encoding/json"
	"os"
	"testing"
	"time"

	"example.com/authz"
)

// table is what every server of the library is tested with.
type table struct {
	Bindings json.RawMessage
	Cases    []struct {
		About    string
		Facts    json.RawMessage
		Bindings json.RawMessage // other than those of the table
		Caller   *struct {
			Subject, Agent string
			Ceiling        *authz.Ceiling
			ScopedCeilings []authz.ScopedCeiling
			Grants         []authz.Grant
		}
		Ignored int
		Fault   bool
	}
}

func readTable(t testing.TB) table {
	t.Helper()
	data, err := os.ReadFile("../../../../tests/fixtures/library.mapping.json")
	if err != nil {
		t.Fatal(err)
	}
	var cases table
	if err := json.Unmarshal(data, &cases); err != nil {
		t.Fatal(err)
	}
	return cases
}

func TestCallersComeFromFacts(t *testing.T) {
	cases := readTable(t)
	// A client keeps what it was told for as long as the context is the same, so
	// the same facts have to come to the same rights under the same bindings.
	rights := map[string]string{}
	end := time.Now().Add(time.Hour)
	if len(cases.Cases) == 0 {
		t.Fatal("the table is empty")
	}
	for _, c := range cases.Cases {
		document := cases.Bindings
		if c.Bindings != nil {
			document = c.Bindings
		}
		bindings, err := ParseBindings(document)
		if err != nil {
			t.Fatal(err)
		}
		facts, err := ReadFacts(c.Facts, end)
		if err != nil {
			t.Fatal(c.About, err)
		}
		caller, ignored, err := bindings.Caller(facts)
		switch {
		case c.Fault != (err != nil):
			t.Errorf("%s: got the error %v", c.About, err)
		case len(ignored) != c.Ignored:
			t.Errorf("%s: it ignores %q", c.About, ignored)
		case !c.Fault:
			if !caller.Expiry.Equal(end) {
				t.Errorf("%s: it ends at %v, and the credentials at %v", c.About, caller.Expiry, end)
			}
			want := &authz.Caller{
				Subject: c.Caller.Subject, Agent: c.Caller.Agent,
				Ceiling: c.Caller.Ceiling, ScopedCeilings: c.Caller.ScopedCeilings, Grants: c.Caller.Grants,
			}
			if caller.Rights() != want.Rights() || caller.Agent != want.Agent {
				t.Errorf("%s:\ngot  %+v\nwant %+v", c.About, caller, want)
			}
			context, err := authz.ContextOf(facts)
			if before, known := rights[context+string(document)]; err != nil || known && before != caller.Rights() {
				t.Errorf("%s: another caller has the same context (%v)", c.About, err)
			}
			rights[context+string(document)] = caller.Rights()
		}
	}
}

func BenchmarkCaller(b *testing.B) {
	bindings, err := ParseBindings(readTable(b).Bindings)
	if err != nil {
		b.Fatal(err)
	}
	facts := Signed{Session: "1", Person: Person{
		Subject: "cleo", Teams: []string{"fiction-desk"}, SecondFactor: true, Memberships: []Membership{{"north", "manager", "basic"}},
	}}
	for b.Loop() {
		if _, _, err := bindings.Caller(facts); err != nil {
			b.Fatal(err)
		}
	}
}
