package authz

import (
	"slices"
)

// region is every name at or below a scope that is not at or below a hole.
type region struct {
	scope Name
	holes []Name
}

// has reports whether the region holds a name of the pattern. Holes can take
// every ID that still fits into a very long name (§3.4).
func (r region) has(p Pattern) bool {
	spare, ok := p.spare(r.scope)
	if !ok {
		return false
	}
	depth := len(r.scope.Segments())
	taken := taken{}
	for _, hole := range r.holes {
		if hole.Covers(r.scope) {
			return false
		}
		if !r.scope.Covers(hole) || !p.compatible(hole) {
			continue
		}
		var ids []string
		for i, segment := range hole.Segments() {
			if i >= depth && p.atoms[i].id {
				ids = append(ids, segment)
			}
		}
		if len(ids) == 0 {
			return false
		}
		taken.add(ids)
	}
	open := 0
	for _, a := range p.atoms[depth:] {
		if a.id {
			open++
		}
	}
	return taken.cheapest(open) <= spare
}

func (r region) hasAny(patterns []Pattern) bool {
	return slices.ContainsFunc(patterns, r.has)
}

// taken holds the IDs that holes take below a scope, by their segment. All
// that is below an ID is taken if its entry is nil.
type taken map[string]taken

func (t taken) add(ids []string) {
	for _, id := range ids[:len(ids)-1] {
		next, known := t[id]
		if known && next == nil {
			return
		}
		if !known {
			next = taken{}
			t[id] = next
		}
		t = next
	}
	t[ids[len(ids)-1]] = nil
}

// cheapest returns the fewest bytes, beyond one for each open ID, of a name
// that no hole takes.
func (t taken) cheapest(open int) int {
	if open == 0 {
		return 0
	}
	best := t.shortestFree() - 1
	for id, below := range t {
		if below != nil {
			best = min(best, len(id)-1+below.cheapest(open-1))
		}
	}
	return best
}

// shortestFree returns the length of the shortest ID that is not in t.
func (t taken) shortestFree() int {
	used := map[int]int{}
	for id := range t {
		used[len(id)]++
	}
	// How many texts have 0, -1, -2 and -3 bytes. Without "%", "/" and "\",
	// 125 characters take one byte, and 1920, 61440 and 1048576 take more.
	counts := [4]int{1}
	for length := 1; ; length++ {
		count := counts[0]*125 + counts[1]*1920 + counts[2]*61_440 + counts[3]*1_048_576
		// "." and "-" are not IDs, and neither is "..".
		reserved := max(0, 3-length)
		if used[length] < count-reserved {
			return length
		}
		counts = [4]int{count, counts[0], counts[1], counts[2]}
	}
}
