// Package credentials has the ways in which callers of the library prove who
// they are. Each ends in facts, and none says what anybody may do.
package credentials

import (
	"context"
	"strings"
	"sync"

	"example.com/authz/authn"
	"example.com/library/internal/access"
)

// Issuer knows what its tokens stand for. A service asks its identity provider
// here, for example by token introspection (RFC 7662).
type Issuer interface {
	// Lookup returns nil for a token that the issuer does not know, or has
	// ended. It is given the digest, so that it need not keep any token.
	Lookup(ctx context.Context, digest string) (access.Facts, error)
}

// Opaque accepts tokens that say nothing by themselves. It asks the issuer at
// every call, so that a sign-out or a lost membership counts at once.
type Opaque struct {
	Issuer Issuer
	// Prefix begins every token of this issuer, so that no other is asked.
	Prefix string
	// Cookie says whether browsers have such a token in their cookie.
	Cookie bool
}

// Authenticate implements [authn.Authenticator].
func (o *Opaque) Authenticate(ctx context.Context, credentials authn.Credentials) (access.Facts, bool, error) {
	token := credentials.Token
	if token == "" && o.Cookie {
		token = credentials.Cookie
	}
	if !strings.HasPrefix(token, o.Prefix) {
		return nil, false, nil
	}
	facts, err := o.Issuer.Lookup(ctx, authn.Digest(token))
	if err == nil && facts == nil {
		err = authn.ErrRefused
	}
	return facts, true, err
}

// Directory stands in for an identity provider in a demonstration and in tests.
// What it says can change at any time.
type Directory struct {
	facts map[string]access.Facts
	mutex sync.RWMutex
}

// SignIn has a token stand for these facts from now on.
func (d *Directory) SignIn(token string, facts access.Facts) {
	d.mutex.Lock()
	defer d.mutex.Unlock()
	if d.facts == nil {
		d.facts = map[string]access.Facts{}
	}
	d.facts[authn.Digest(token)] = facts
}

// SignOut ends what a token stands for.
func (d *Directory) SignOut(token string) {
	d.mutex.Lock()
	defer d.mutex.Unlock()
	delete(d.facts, authn.Digest(token))
}

// Lookup implements [Issuer].
func (d *Directory) Lookup(_ context.Context, digest string) (access.Facts, error) {
	d.mutex.RLock()
	defer d.mutex.RUnlock()
	return d.facts[digest], nil
}
