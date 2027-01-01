package authz

import (
	"fmt"
	"slices"
	"strings"
)

// Pattern describes the names of a resource type, such as
// branches/{branch}/shelves/{shelf}. The root is the pattern "".
type Pattern struct {
	atoms []atom
}

// atom is one segment of a pattern: a fixed text, or an ID that the variable
// of this name stands for.
type atom struct {
	text string
	id   bool
}

// ParsePattern reads alternating literals and variables.
func ParsePattern(text string) (Pattern, error) {
	var p Pattern
	if text == "" {
		return p, nil
	}
	for i, segment := range strings.Split(text, "/") {
		a := atom{text: segment}
		if i%2 == 1 {
			inner, open := strings.CutPrefix(segment, "{")
			inner, closed := strings.CutSuffix(inner, "}")
			if !open || !closed {
				return Pattern{}, fmt.Errorf("pattern %q: segment %q is not a variable", text, segment)
			}
			a = atom{text: inner, id: true}
		}
		if !isSegment(a.text) || strings.ContainsAny(a.text, "{}*") || a.id && slices.Contains(p.atoms, a) {
			return Pattern{}, fmt.Errorf("pattern %q: segment %q is not valid", text, segment)
		}
		p.atoms = append(p.atoms, a)
	}
	if !p.Reaches(Root) {
		return Pattern{}, fmt.Errorf("pattern %q: no name is this short", text)
	}
	return p, nil
}

// exactly returns the pattern of a single name.
func exactly(name Name) Pattern {
	var p Pattern
	for _, segment := range name.Segments() {
		p.atoms = append(p.atoms, atom{text: segment})
	}
	return p
}

func (p Pattern) String() string {
	segments := make([]string, len(p.atoms))
	for i, a := range p.atoms {
		segments[i] = a.text
		if a.id {
			segments[i] = "{" + a.text + "}"
		}
	}
	return strings.Join(segments, "/")
}

func (p Pattern) isRoot() bool { return len(p.atoms) == 0 }

// compatible reports whether every segment of name could start a name of p.
func (p Pattern) compatible(name Name) bool {
	segments := name.Segments()
	if len(segments) > len(p.atoms) {
		return false
	}
	for i, segment := range segments {
		if !p.atoms[i].id && p.atoms[i].text != segment {
			return false
		}
	}
	return true
}

// spare returns how many bytes a name of p at or below scope can spend on IDs
// longer than one byte, and false if there is no such name.
func (p Pattern) spare(scope Name) (int, bool) {
	if len(p.atoms) > maxNameSegments || !p.compatible(scope) {
		return 0, false
	}
	length := len(scope)
	for i := len(scope.Segments()); i < len(p.atoms); i++ {
		if i > 0 {
			length++
		}
		if p.atoms[i].id {
			length++
		} else {
			length += len(p.atoms[i].text)
		}
	}
	return maxNameBytes - length, length <= maxNameBytes
}

// Reaches reports whether p has a name at or below scope.
func (p Pattern) Reaches(scope Name) bool {
	_, ok := p.spare(scope)
	return ok
}

// Matches reports whether name is a name of p.
func (p Pattern) Matches(name Name) bool {
	return len(name.Segments()) == len(p.atoms) && p.Reaches(name)
}

// overlaps reports whether the literals of two patterns agree.
func (p Pattern) overlaps(other Pattern) bool {
	return len(p.atoms) == len(other.atoms) && p.touches(other)
}

// touches is overlaps for as many segments as both patterns have.
func (p Pattern) touches(other Pattern) bool {
	for i := range min(len(p.atoms), len(other.atoms)) {
		a, b := p.atoms[i], other.atoms[i]
		if !a.id && !b.id && a.text != b.text {
			return false
		}
	}
	return true
}

// parent returns the pattern of the parents.
func (p Pattern) parent() Pattern {
	if p.isRoot() {
		return p
	}
	return Pattern{p.atoms[:len(p.atoms)-2+len(p.atoms)%2]}
}

// fixed returns how many segments come before the first variable.
func (p Pattern) fixed() int {
	if i := slices.IndexFunc(p.atoms, func(a atom) bool { return a.id }); i >= 0 {
		return i
	}
	return len(p.atoms)
}

// under reports whether every name of p is at or below scope.
func (p Pattern) under(scope Name) bool {
	segments := scope.Segments()
	return len(segments) <= p.fixed() && p.compatible(scope)
}

// restrict returns the names of p with these segments, where "-" stands for
// any ID of a variable that mayOpen accepts.
func (p Pattern) restrict(segments []string, mayOpen func(variable string) bool) (Pattern, bool) {
	if len(segments) != len(p.atoms) {
		return Pattern{}, false
	}
	atoms := slices.Clone(p.atoms)
	for i, segment := range segments {
		switch {
		case segment == "-":
			if !atoms[i].id || !mayOpen(atoms[i].text) {
				return Pattern{}, false
			}
		case !isSegment(segment) || !atoms[i].id && atoms[i].text != segment:
			return Pattern{}, false
		default:
			atoms[i] = atom{text: segment}
		}
	}
	return Pattern{atoms}, true
}

func anyMatches(patterns []Pattern, name Name) bool {
	return slices.ContainsFunc(patterns, func(p Pattern) bool { return p.Matches(name) })
}

func anyReaches(patterns []Pattern, scope Name) bool {
	return slices.ContainsFunc(patterns, func(p Pattern) bool { return p.Reaches(scope) })
}

func anyOverlaps(patterns []Pattern, other Pattern) bool {
	return slices.ContainsFunc(patterns, func(p Pattern) bool { return p.overlaps(other) })
}

// distinct leaves out the patterns that name what an earlier one names.
func distinct(patterns []Pattern) []Pattern {
	var kept []Pattern
	for _, p := range patterns {
		if !anyOverlaps(kept, p) {
			kept = append(kept, p)
		}
	}
	return kept
}

func parentsOf(patterns []Pattern) []Pattern {
	parents := make([]Pattern, len(patterns))
	for i, p := range patterns {
		parents[i] = p.parent()
	}
	return distinct(parents)
}
