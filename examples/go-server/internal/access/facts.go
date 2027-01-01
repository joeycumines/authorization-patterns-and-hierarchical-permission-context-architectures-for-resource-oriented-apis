// Package access says what callers of the library may do. Authentication has
// found out who they are and stops there. What that comes to is decided in one
// place, [Bindings.Caller]: a function of the facts about a caller and of what
// the library has stored, which looks up nothing.
//
// Three parties have a say. The identity provider knows who belongs to which
// branch, in which role, and what the branch has paid for. This release has the
// tables that turn those words into roles of the authorization policy. The
// library itself binds teams to roles, in a document that can change while the
// server runs.
package access

import (
	"encoding/json/v2"
	"fmt"
	"time"

	"example.com/authz"
)

// Facts is what authentication has verified about a caller: [Signed],
// [Delegated], [Machine], [Former] or [Local]. Nothing in it is a permission.
//
// The JSON form of facts identifies what a client was told to whom. It has all
// that callers are made from but their end, which may move with each call.
type Facts interface{ isFacts() }

// Person is what the identity provider says of somebody.
type Person struct {
	Subject     string       `json:"subject"`
	Memberships []Membership `json:"memberships"`
	Teams       []string     `json:"teams"`
	// SecondFactor says whether the person has shown one at this sign-in.
	SecondFactor bool `json:"secondFactor"`
}

// Membership is the role of a person in a branch, in the provider's own words.
type Membership struct {
	// Branch is an ID such as north.
	Branch string `json:"branch"`
	Role   string `json:"role"`
	// Plan is what the branch has paid for. It limits everybody there.
	Plan string `json:"plan"`
}

// UnmarshalJSON implements [json.Unmarshaler], also for the claims of a token.
// A membership with something in it that the library has never heard of, such as
// that it is suspended, is an error, because it could limit the person.
func (m *Membership) UnmarshalJSON(data []byte) error {
	type plain Membership
	return authz.ParseStrict(data, (*plain)(m))
}

// Signed is a person who has signed in.
type Signed struct {
	Expiry  time.Time `json:"-"`
	Session string    `json:"session"`
	Person
}

// Delegated is an agent that a person has let act for them.
type Delegated struct {
	Expiry time.Time `json:"-"`
	Agent  string    `json:"agent"`
	// Consent identifies the token that the person has agreed to.
	Consent string `json:"consent"`
	// Scopes are what the person has agreed to.
	Scopes []string `json:"scopes"`
	Person
}

// Machine is a device of a branch, known by its key.
type Machine struct {
	Expiry time.Time `json:"-"`
	Branch string    `json:"branch"`
	// Key is the digest of the key.
	Key string `json:"key"`
}

// Former is somebody who has signed in at the catalogue that this server
// replaces. It knows nothing of memberships, plans and second factors.
type Former struct {
	Expiry  time.Time `json:"-"`
	Name    string    `json:"name"`
	Session string    `json:"session"`
	Branch  string    `json:"branch"`
	IsStaff bool      `json:"isStaff"`
}

// Local is whoever can reach a server that only listens to its own computer.
type Local struct {
	Expiry time.Time `json:"-"`
}

func (Signed) isFacts()    {}
func (Delegated) isFacts() {}
func (Machine) isFacts()   {}
func (Former) isFacts()    {}
func (Local) isFacts()     {}

// ReadFacts reads facts from JSON, where "kind" has the name of their type. They
// hold until the expiry. A field that is not one of the kind is an error.
func ReadFacts(data []byte, expiry time.Time) (Facts, error) {
	var tag struct {
		Kind string `json:"kind"`
	}
	if err := json.Unmarshal(data, &tag); err != nil {
		return nil, err
	}
	switch tag.Kind {
	case "signed":
		return read(data, Signed{Expiry: expiry})
	case "delegated":
		return read(data, Delegated{Expiry: expiry})
	case "machine":
		return read(data, Machine{Expiry: expiry})
	case "former":
		return read(data, Former{Expiry: expiry})
	case "local":
		return read(data, Local{Expiry: expiry})
	default:
		return nil, fmt.Errorf("there are no facts of the kind %q", tag.Kind)
	}
}

func read[F Facts](data []byte, facts F) (Facts, error) {
	tagged := struct {
		Kind  string `json:"kind"`
		Facts F      `json:",embed"`
	}{Facts: facts}
	if err := authz.ParseStrict(data, &tagged); err != nil {
		return nil, err
	}
	return tagged.Facts, nil
}
