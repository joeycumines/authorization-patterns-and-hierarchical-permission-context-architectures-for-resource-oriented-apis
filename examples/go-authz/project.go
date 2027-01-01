package authz

import (
	"context"
	"slices"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/protobuf/types/known/timestamppb"

	"example.com/authz/authzv1"
)

const (
	maxAnchors = 1024
	// proofLifetime is how long a client may use a reply. A revocation in the
	// meantime takes effect on the server at once.
	proofLifetime = 5 * time.Minute
)

// Query answers what the caller may do at and below some names, from the
// policy alone (§3.6). A client uses the answer to offer what will work, and
// never needs it to make a call.
func (e *Engine) Query(ctx context.Context, caller *Caller, request *authzv1.QueryPermissionContextsRequest) (*authzv1.QueryPermissionContextsResponse, error) {
	anchors, ok := e.anchors(request)
	profile := max(request.GetMaxProfile(), authzv1.Profile_PROFILE_GRANT_SHAPED)
	if _, known := authzv1.Profile_name[int32(request.GetMaxProfile())]; !ok || !known {
		return nil, e.Fail(codes.InvalidArgument)
	}
	if token := request.GetMinSnapshotToken(); token != "" {
		floor, err := parseToken(token)
		switch {
		case err != nil:
			return nil, e.Fail(codes.InvalidArgument)
		case e.revision.isBehind(floor):
			return nil, e.Fail(codes.Unavailable)
		}
	}
	authority, err := e.authority(ctx, caller)
	if err != nil {
		return nil, e.fault(ctx, err)
	}
	expiry := time.Now().Add(proofLifetime)
	if caller.Expiry.Before(expiry) {
		expiry = caller.Expiry
	}
	response := &authzv1.QueryPermissionContextsResponse{
		Service:          e.in.API,
		DescriptorEtag:   e.in.ETag,
		SubjectContextId: caller.Context,
		SnapshotToken:    e.revision.token(),
		ExpireTime:       timestamppb.New(expiry),
		Profile:          profile,
	}
	rights := caller.Rights()
	for _, anchor := range anchors {
		claims := e.proofs.find(authority, rights, anchor, profile)
		response.Contexts = append(response.Contexts, e.contextOf(anchor, claims, response))
	}
	return response, nil
}

// anchors returns the names that a query is about, in the order of the reply.
func (e *Engine) anchors(request *authzv1.QueryPermissionContextsRequest) ([]Name, bool) {
	if request.GetService() != e.in.API || len(request.GetAnchors()) == 0 || len(request.GetAnchors()) > maxAnchors {
		return nil, false
	}
	var anchors []Name
	for _, anchor := range request.GetAnchors() {
		var name Name
		switch target := anchor.GetTarget().(type) {
		case *authzv1.Anchor_ServiceRoot:
		case *authzv1.Anchor_Resource:
			parsed, err := ParseName(target.Resource)
			if err != nil || !e.in.isResource(parsed) {
				return nil, false
			}
			name = parsed
		default:
			return nil, false
		}
		if slices.Contains(anchors, name) {
			return nil, false
		}
		anchors = append(anchors, name)
	}
	slices.SortFunc(anchors, compareNames)
	return anchors, true
}

// cell is a scope without the scopes below it that differ in kind.
type cell struct {
	scope    Name
	children []*cell
	kind     authzv1.Claim_Kind
}

// claim states the same of some keys, in a scope without its holes. Callers can
// share one, so nothing changes it.
type claim struct {
	scope Name
	holes []Name
	keys  []string
	kind  authzv1.Claim_Kind
}

// project states what holds for every key at an anchor and below.
func (a *authority) project(anchor Name, profile authzv1.Profile) []claim {
	whole := profile == authzv1.Profile_PROFILE_GRANT_SHAPED
	var claims []claim
	for _, p := range a.engine.in.Permissions {
		if !anyReaches(p.patterns, anchor) || a.engine.mayHide(p.Key, exactly(anchor)) || a.isTainted(p.Key, anchor) {
			continue
		}
		for _, c := range a.cells(p.Key, anchor, whole) {
			holes := c.holes()
			if whole && (c.kind != authzv1.Claim_ALLOW || len(holes) > 0) || !(region{c.scope, holes}).hasAny(p.patterns) {
				continue
			}
			same := slices.IndexFunc(claims, func(other claim) bool {
				return other.scope == c.scope && other.kind == c.kind && slices.Equal(other.holes, holes)
			})
			if same < 0 {
				same = len(claims)
				claims = append(claims, claim{scope: c.scope, holes: holes, kind: c.kind})
			}
			claims[same].keys = append(claims[same].keys, p.Key)
		}
	}
	for _, c := range claims {
		slices.SortFunc(c.keys, compareNames)
	}
	return claims
}

// contextOf writes the claims for an anchor. The sets of keys are shared by the
// whole reply.
func (e *Engine) contextOf(anchor Name, claims []claim, response *authzv1.QueryPermissionContextsResponse) *authzv1.PermissionContext {
	result := &authzv1.PermissionContext{
		Anchor: anchorOf(anchor), RequestedAnchors: []*authzv1.Anchor{anchorOf(anchor)},
	}
	for _, c := range claims {
		written := &authzv1.Claim{Kind: c.kind, KeySet: keySet(response, c.keys), Scope: e.scopeOf(c.scope)}
		for _, hole := range c.holes {
			written.Holes = append(written.Holes, e.scopeOf(hole))
		}
		result.Claims = append(result.Claims, written)
	}
	return result
}

// isTainted reports whether a private rule is where no level admits one. The
// policy is checked for this, and a claim must not tell if it happens anyway.
func (a *authority) isTainted(key string, anchor Name) bool {
	return slices.ContainsFunc(a.rules, func(r rule) bool {
		return r.hidden && r.selects(key) &&
			(anchor.Covers(r.scope) && anchor != r.scope || r.scope.Covers(anchor) && r.when != "")
	})
}

// cells divides the anchor at the scopes of the rules for a key, and joins
// neighbors of which the same is true.
func (a *authority) cells(key string, anchor Name, joinWhole bool) []*cell {
	scopes := []Name{anchor}
	for i := range a.rules {
		if r := &a.rules[i]; r.selects(key) && anchor.Covers(r.scope) && !slices.Contains(scopes, r.scope) {
			scopes = append(scopes, r.scope)
		}
	}
	slices.SortFunc(scopes, compareNames)
	var cells []*cell
	for _, scope := range scopes {
		c := &cell{scope: scope, kind: a.kind(key, scope)}
		var parent *cell
		for _, other := range cells {
			if other.scope.Covers(scope) && (parent == nil || parent.scope.Covers(other.scope)) {
				parent = other
			}
		}
		if parent != nil {
			parent.children = append(parent.children, c)
		}
		cells = append(cells, c)
	}
	joined := map[*cell]bool{}
	for _, c := range slices.Backward(cells) {
		var same, others []*cell
		for _, child := range c.children {
			if child.kind == c.kind {
				same = append(same, child)
				others = append(others, child.children...)
			} else {
				others = append(others, child)
			}
		}
		if joinWhole && len(others) > 0 {
			// A claim without the exceptions would be lost, and with it what
			// is known of the children.
			continue
		}
		c.children = others
		for _, child := range same {
			joined[child] = true
		}
	}
	return slices.DeleteFunc(cells, func(c *cell) bool { return joined[c] })
}

func (c *cell) holes() []Name {
	var holes []Name
	for _, child := range c.children {
		holes = append(holes, child.scope)
	}
	slices.SortFunc(holes, compareNames)
	return holes
}

// kind says what the rules at and above a scope come to there.
func (a *authority) kind(key string, scope Name) authzv1.Claim_Kind {
	switch a.standing(key, scope) {
	case allowed:
		return authzv1.Claim_ALLOW
	case pending:
		return authzv1.Claim_CONDITIONAL
	default:
		return authzv1.Claim_DENY
	}
}

// keySet returns the ID of a set of keys in the reply.
func keySet(response *authzv1.QueryPermissionContextsResponse, keys []string) int32 {
	for _, set := range response.KeySets {
		if slices.Equal(set.Keys, keys) {
			return set.Id
		}
	}
	id := int32(len(response.KeySets) + 1)
	response.KeySets = append(response.KeySets, &authzv1.KeySet{Id: id, Keys: keys})
	return id
}

func anchorOf(name Name) *authzv1.Anchor {
	if name == Root {
		return &authzv1.Anchor{Target: &authzv1.Anchor_ServiceRoot{ServiceRoot: &authzv1.ServiceRoot{}}}
	}
	return &authzv1.Anchor{Target: &authzv1.Anchor_Resource{Resource: string(name)}}
}

func (e *Engine) scopeOf(name Name) *authzv1.Scope {
	switch {
	case name == Root:
		return &authzv1.Scope{Target: &authzv1.Scope_ServiceRoot{ServiceRoot: &authzv1.ServiceRoot{}}}
	case e.in.isCollection(name):
		return &authzv1.Scope{Target: &authzv1.Scope_Collection{Collection: string(name)}}
	default:
		return &authzv1.Scope{Target: &authzv1.Scope_Resource{Resource: string(name)}}
	}
}
