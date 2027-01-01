package authn_test

import (
	"context"
	"errors"
	"strings"
	"testing"

	"example.com/authz/authn"
)

// prefixed knows the tokens that begin with its name, and accepts "<name>-good".
type prefixed struct {
	err  error
	name string
}

func (p prefixed) Authenticate(_ context.Context, credentials authn.Credentials) (string, bool, error) {
	switch {
	case p.err != nil:
		return "", false, p.err
	case !strings.HasPrefix(credentials.Token, p.name):
		return "", false, nil
	case credentials.Token != p.name+"-good":
		return "", true, authn.ErrRefused
	}
	return p.name, true, nil
}

func TestChains(t *testing.T) {
	broken := errors.New("no route to the issuer")
	for about, c := range map[string]struct {
		chain authn.Chain[string]
		token string
		facts string
		err   error
	}{
		"the first of its kind":               {authn.Chain[string]{prefixed{name: "a"}, prefixed{name: "b"}}, "a-good", "a", nil},
		"the second":                          {authn.Chain[string]{prefixed{name: "a"}, prefixed{name: "b"}}, "b-good", "b", nil},
		"both could, and the order decides":   {authn.Chain[string]{prefixed{name: "a"}, prefixed{name: "a-go"}}, "a-good", "a", nil},
		"a refusal is not asked of the next":  {authn.Chain[string]{prefixed{name: "a"}, prefixed{name: "a-b"}}, "a-b-good", "", authn.ErrRefused},
		"no such kind":                        {authn.Chain[string]{prefixed{name: "a"}}, "c-good", "", authn.ErrRefused},
		"no credentials":                      {authn.Chain[string]{prefixed{name: "a"}}, "", "", authn.ErrRefused},
		"nobody is known":                     {nil, "a-good", "", authn.ErrRefused},
		"a fault ends it, whoever comes next": {authn.Chain[string]{prefixed{err: broken}, prefixed{name: "a"}}, "a-good", "", broken},
	} {
		facts, err := c.chain.Authenticate(t.Context(), authn.Credentials{Token: c.token})
		if facts != c.facts || !errors.Is(err, c.err) {
			t.Errorf("%s: got %q and %v, want %q and %v", about, facts, err, c.facts, c.err)
		}
	}
}

// revocable accepts one token until it is revoked.
type revocable struct{ revoked bool }

func (r *revocable) Authenticate(context.Context, authn.Credentials) (string, bool, error) {
	if r.revoked {
		return "", true, authn.ErrRefused
	}
	return "ada", true, nil
}

func TestIdentities(t *testing.T) {
	issuer := &revocable{}
	ctx, err := authn.Chain[string]{issuer}.Attach(t.Context(), authn.Credentials{Token: "a"})
	if err != nil {
		t.Fatal(err)
	}
	if authn.From[string](t.Context()) != nil || authn.From[int](ctx) != nil {
		t.Error("a context without a caller of this type has one")
	}
	identity := authn.From[string](authn.Carry(t.Context(), ctx))
	if identity == nil || identity.Facts() != "ada" {
		t.Fatal("the caller is lost on the other side")
	}
	if again, err := identity.Again(t.Context()); err != nil || again.Facts() != "ada" {
		t.Error(again, err)
	}
	issuer.revoked = true
	if _, err := identity.Again(t.Context()); !errors.Is(err, authn.ErrRefused) {
		t.Errorf("after the token was revoked: got %v", err)
	}
	if ctx, err := (authn.Chain[string]{issuer}).Attach(t.Context(), authn.Credentials{}); ctx != nil || err == nil {
		t.Error("a refused caller has a context")
	}
}

func TestBearer(t *testing.T) {
	for about, c := range map[string]struct {
		values []string
		token  string
		err    error
	}{
		"none":                  {nil, "", nil},
		"a token":               {[]string{"Bearer abc"}, "abc", nil},
		"in other letters":      {[]string{"bearer abc"}, "abc", nil},
		"two":                   {[]string{"Bearer abc", "Bearer abc"}, "", authn.ErrRefused},
		"an empty one, and one": {[]string{"", "Bearer abc"}, "", authn.ErrRefused},
		"another scheme":        {[]string{"Basic abc"}, "", authn.ErrRefused},
		"a scheme alone":        {[]string{"Bearer"}, "", authn.ErrRefused},
		"nothing after it":      {[]string{"Bearer "}, "", authn.ErrRefused},
		"nothing at all":        {[]string{""}, "", authn.ErrRefused},
	} {
		got, err := authn.Bearer(c.values)
		if got != (authn.Credentials{Token: c.token}) || !errors.Is(err, c.err) {
			t.Errorf("%s: got %v and %v", about, got, err)
		}
	}
}

// An operator makes the digest of a key with other tools.
func TestDigests(t *testing.T) {
	// The example of FIPS 180-2, B.1.
	if got := authn.Digest("abc"); got != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" {
		t.Error(got)
	}
}
