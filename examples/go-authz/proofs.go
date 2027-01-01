package authz

import (
	"sync"

	"example.com/authz/authzv1"
)

// maxProofs bounds what an engine keeps, whoever asks.
const maxProofs = 4096

// proofKey has everything that a projection depends on besides the engine. An
// engine is one revision of the policy with one set of descriptors, and all of
// its proofs go away with it (§3.8).
//
// Nothing of the session is in here, and so nothing of it can be in a proof:
// each reply gets the context, the token and the expiry of its own caller.
type proofKey struct {
	// rights are the digest of what the caller holds.
	rights  string
	anchor  Name
	profile authzv1.Profile
}

// proofs remembers projections. The oldest goes first.
type proofs struct {
	known map[proofKey][]claim
	order []proofKey
	mu    sync.Mutex
}

// find returns what holds at an anchor, computing it at most once for callers
// with the same rights.
func (p *proofs) find(a *authority, rights string, anchor Name, profile authzv1.Profile) []claim {
	key := proofKey{rights, anchor, profile}
	p.mu.Lock()
	claims, found := p.known[key]
	p.mu.Unlock()
	if found {
		return claims
	}
	claims = a.project(anchor, profile)
	p.mu.Lock()
	defer p.mu.Unlock()
	if _, found := p.known[key]; found {
		return claims
	}
	if p.known == nil {
		p.known = map[proofKey][]claim{}
	}
	if len(p.order) == maxProofs {
		delete(p.known, p.order[0])
		p.order = p.order[1:]
	}
	p.known[key] = claims
	p.order = append(p.order, key)
	return claims
}
