package credentials

import (
	"context"
	"crypto/ed25519"
	"encoding/json/v2"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/golang-jwt/jwt/v5"

	"example.com/authz/authn"
	"example.com/library/internal/access"
)

// Delegated accepts tokens that let an agent act for a person. The identity
// provider signs them, so nobody is asked. Each has the facts of the sign-in at
// which the person agreed, and is short-lived for that reason.
type Delegated struct {
	Issuer   string
	Audience string
	Key      ed25519.PublicKey
}

// claims are those of a token exchange (RFC 8693), and the two that the
// provider adds for the library.
type claims struct {
	jwt.RegisteredClaims
	Actor *struct {
		Subject string `json:"sub"`
	} `json:"act"`
	// Scope has what the person has agreed to, with spaces between.
	Scope *string `json:"scope"`
	// These limit who may use a token (RFC 7800) and what for (RFC 9396). The
	// provider sends neither, and nothing here could enforce them.
	Confirmation any                 `json:"cnf"`
	Details      any                 `json:"authorization_details"`
	Methods      []string            `json:"amr"`
	Memberships  []access.Membership `json:"memberships"`
	Teams        []string            `json:"teams"`
}

// lastSecond ends the year 9999. A time far beyond it wraps around into the past.
const lastSecond = 253402300799

// UnmarshalJSON reads each claim by its exact name and refuses one that is there
// twice (RFC 7519, section 4). By itself the parser of the token would take the
// last one, in any case of its letters, so that one could lift another.
func (c *claims) UnmarshalJSON(data []byte) error {
	type plain claims
	if err := json.Unmarshal(data, (*plain)(c)); err != nil {
		return err
	}
	for _, date := range []*jwt.NumericDate{c.ExpiresAt, c.NotBefore} {
		if date != nil && (date.Unix() < 0 || date.Unix() > lastSecond) {
			return errors.New("no clock has such a time")
		}
	}
	return nil
}

// Authenticate implements [authn.Authenticator].
func (d *Delegated) Authenticate(_ context.Context, credentials authn.Credentials) (access.Facts, bool, error) {
	// The provider's signed tokens are the only ones with dots.
	if strings.Count(credentials.Token, ".") != 2 {
		return nil, false, nil
	}
	parser := jwt.NewParser(
		jwt.WithValidMethods([]string{jwt.SigningMethodEdDSA.Alg()}), jwt.WithIssuer(d.Issuer), jwt.WithAudience(d.Audience),
		jwt.WithExpirationRequired(), jwt.WithStrictDecoding(),
	)
	c := &claims{}
	token, err := parser.ParseWithClaims(credentials.Token, c, func(*jwt.Token) (any, error) { return d.Key, nil })
	if err != nil {
		return nil, true, fmt.Errorf("%w: %w", authn.ErrRefused, err)
	}
	// Whatever is critical, it is nothing that the library knows (RFC 7515).
	if _, isCritical := token.Header["crit"]; isCritical || c.Confirmation != nil || c.Details != nil {
		return nil, true, fmt.Errorf("%w: the token has a limit that the library cannot keep", authn.ErrRefused)
	}
	// One without a scope would be for all that the person can do.
	if c.Subject == "" || c.ID == "" || c.Actor == nil || c.Actor.Subject == "" || c.Scope == nil {
		return nil, true, fmt.Errorf("%w: a delegated token names a person, an agent, itself and a scope", authn.ErrRefused)
	}
	return access.Delegated{
		Expiry: c.ExpiresAt.Time, Agent: c.Actor.Subject, Consent: c.ID, Scopes: strings.Fields(*c.Scope),
		Person: access.Person{
			Subject: c.Subject, Memberships: c.Memberships, Teams: c.Teams, SecondFactor: slices.Contains(c.Methods, "mfa"),
		},
	}, true, nil
}
