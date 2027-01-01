// Package authn finds out who makes a call. Each transport extracts the
// credentials in its own way, and one chain of authenticators judges them.
//
// What an authenticator returns are facts: what it has verified, and nothing
// about permissions. The service defines their type F. What they come to is
// decided later, by the same revision of the policy as the call itself.
package authn

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"strings"
	"time"
)

// ErrRefused is returned for credentials that are missing, unknown or invalid.
// The caller is not told which.
var ErrRefused = errors.New("not authenticated")

// Credentials are what a caller sent to prove who it is.
type Credentials struct {
	// Token is a bearer token.
	Token string
	// Cookie is the session of a browser.
	Cookie string
}

// Authenticator recognizes one kind of credentials.
type Authenticator[F any] interface {
	// Authenticate returns false for credentials of another kind. An error for
	// its own kind ends the search, so that no other authenticator accepts what
	// this one refused. Any error but [ErrRefused] is a fault of the service.
	Authenticate(ctx context.Context, credentials Credentials) (facts F, matched bool, err error)
}

// Chain asks its authenticators in order.
type Chain[F any] []Authenticator[F]

// Authenticate returns what the first authenticator that knows this kind of
// credentials says of them.
func (c Chain[F]) Authenticate(ctx context.Context, credentials Credentials) (F, error) {
	var nobody F
	for _, authenticator := range c {
		facts, matched, err := authenticator.Authenticate(ctx, credentials)
		switch {
		case err != nil:
			return nobody, err
		case matched:
			return facts, nil
		}
	}
	return nobody, ErrRefused
}

// Identity is an authenticated caller on its way through a call. Only a [Chain]
// makes one, so that a handler cannot claim to be somebody.
type Identity[F any] struct {
	chain       Chain[F]
	credentials Credentials
	facts       F
	since       time.Time
}

// Facts returns what the authenticator has verified.
func (i *Identity[F]) Facts() F { return i.facts }

// Since returns when the credentials were verified.
func (i *Identity[F]) Since() time.Time { return i.since }

// Again verifies the credentials once more, for a call that outlives what
// was known when it began.
func (i *Identity[F]) Again(ctx context.Context) (*Identity[F], error) {
	return i.chain.identify(ctx, i.credentials)
}

func (c Chain[F]) identify(ctx context.Context, credentials Credentials) (*Identity[F], error) {
	// What the issuer says holds for when it was asked, however long it takes.
	since := time.Now()
	facts, err := c.Authenticate(ctx, credentials)
	if err != nil {
		return nil, err
	}
	return &Identity[F]{c, credentials, facts, since}, nil
}

type identityKey struct{}

// Attach returns a context that knows the caller.
func (c Chain[F]) Attach(ctx context.Context, credentials Credentials) (context.Context, error) {
	identity, err := c.identify(ctx, credentials)
	if err != nil {
		return nil, err
	}
	return context.WithValue(ctx, identityKey{}, identity), nil
}

// From returns the caller that a context knows, or nil.
func From[F any](ctx context.Context) *Identity[F] {
	identity, _ := ctx.Value(identityKey{}).(*Identity[F])
	return identity
}

// Carry copies the caller to the context of the same call on another side.
func Carry(to, from context.Context) context.Context {
	if identity := from.Value(identityKey{}); identity != nil {
		to = context.WithValue(to, identityKey{}, identity)
	}
	return to
}

// Bearer reads the values of an Authorization header. There can be none. Two
// are refused, because two readers could then see two callers, and so is any
// other scheme.
func Bearer(values []string) (Credentials, error) {
	if len(values) == 0 {
		return Credentials{}, nil
	}
	scheme, token, found := strings.Cut(values[0], " ")
	if len(values) > 1 || !found || token == "" || !strings.EqualFold(scheme, "Bearer") {
		return Credentials{}, ErrRefused
	}
	return Credentials{Token: token}, nil
}

// Digest is how a secret is stored and looked up: its SHA-256 in hexadecimal,
// as in `printf %s "$key" | shasum -a 256`. Secrets are random and long, so they
// need no slow hash.
func Digest(text string) string {
	sum := sha256.Sum256([]byte(text))
	return hex.EncodeToString(sum[:])
}
