package credentials

import (
	"context"
	"maps"
	"strings"
	"sync/atomic"
	"time"

	"example.com/authz/authn"
	"example.com/library/internal/access"
)

// lifetime is how long an answer may be kept that was given to a caller whose
// credentials have no end of their own.
const lifetime = time.Hour

// MachinePrefix begins every key of a machine.
const MachinePrefix = "machine-"

// Machines accepts the keys of the devices in the branches. Only the port that
// they use has it in its chain.
type Machines struct {
	branches atomic.Pointer[map[string]string]
}

// Set replaces all that is known. It has the branch of each device by the digest
// of its key. A key that is not there any more is refused from then on.
func (m *Machines) Set(branches map[string]string) {
	branches = maps.Clone(branches)
	m.branches.Store(&branches)
}

// Authenticate implements [authn.Authenticator].
func (m *Machines) Authenticate(_ context.Context, credentials authn.Credentials) (access.Facts, bool, error) {
	if !strings.HasPrefix(credentials.Token, MachinePrefix) {
		return nil, false, nil
	}
	digest := authn.Digest(credentials.Token)
	if branches := m.branches.Load(); branches != nil {
		if branch, known := (*branches)[digest]; known {
			return access.Machine{Branch: branch, Key: digest, Expiry: time.Now().Add(lifetime)}, true, nil
		}
	}
	return nil, true, authn.ErrRefused
}

// Local accepts whoever brings no credentials. It belongs into the chain of a
// server that nobody but its own computer can reach.
type Local struct{}

// Authenticate implements [authn.Authenticator].
func (Local) Authenticate(_ context.Context, credentials authn.Credentials) (access.Facts, bool, error) {
	if credentials != (authn.Credentials{}) {
		return nil, false, nil
	}
	return access.Local{Expiry: time.Now().Add(lifetime)}, true, nil
}
