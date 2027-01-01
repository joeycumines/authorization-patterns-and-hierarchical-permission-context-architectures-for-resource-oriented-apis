package authz

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"unicode"
)

// maxRevision is the largest integer that every JSON reader keeps exact.
const maxRevision = 1<<53 - 1

// Revision says which state of the stored policy an [Engine] serves. The store
// gives each state a higher number than the one before, so that a client can
// tell a newer answer from an older one (§3.8). The number is the same for
// every caller: one of their own would tell them that a private rule about
// them has changed (§3.6).
type Revision struct {
	// Authority names the store that counts. Numbers of two stores say nothing
	// about each other.
	Authority string
	// Epoch grows when another store takes over under the same name, and starts
	// at one.
	Epoch, Number uint64
}

// token returns the snapshot_token of the revision.
func (r Revision) token() string {
	return fmt.Sprintf("v1:%s:%d:%d", r.Authority, r.Epoch, r.Number)
}

func (r Revision) validate() error {
	switch {
	case r.Authority == "" || strings.ContainsFunc(r.Authority, func(c rune) bool { return c == ':' || c == '\ufeff' || unicode.IsSpace(c) }):
		return fmt.Errorf("revision: %q cannot name an authority", r.Authority)
	case r.Epoch == 0 || r.Epoch > maxRevision || r.Number > maxRevision:
		return errors.New("revision: the epoch or the number is out of range")
	}
	return nil
}

var errToken = errors.New("not a snapshot token of this service")

func parseToken(token string) (Revision, error) {
	parts := strings.Split(token, ":")
	if len(parts) != 4 || parts[0] != "v1" {
		return Revision{}, errToken
	}
	var numbers [2]uint64
	for i, text := range parts[2:] {
		value, err := strconv.ParseUint(text, 10, 64)
		if err != nil || strconv.FormatUint(value, 10) != text {
			return Revision{}, errToken
		}
		numbers[i] = value
	}
	r := Revision{parts[1], numbers[0], numbers[1]}
	return r, r.validate()
}

// isBehind reports whether a caller has seen a later state than this one. An
// answer from here could then undo a revocation.
func (r Revision) isBehind(floor Revision) bool {
	return r.Authority == floor.Authority &&
		(r.Epoch < floor.Epoch || r.Epoch == floor.Epoch && r.Number < floor.Number)
}
