package authz

import (
	"errors"
	"strings"
	"unicode/utf16"
	"unicode/utf8"
)

const (
	maxNameBytes    = 65_536
	maxNameSegments = 256
)

// ErrName is returned for a text that is not a resource name of this service.
var ErrName = errors.New("not a relative resource name")

// Name is a relative resource name such as branches/north/shelves/rare, or a
// collection of them. Names are compared segment by segment as written.
type Name string

// Root is the service root, above every resource. It is never written.
const Root Name = ""

// ParseName checks the text against the grammar of §3.4.
func ParseName(text string) (Name, error) {
	if text == "" || len(text) > maxNameBytes || strings.Count(text, "/") >= maxNameSegments {
		return "", ErrName
	}
	for segment := range strings.SplitSeq(text, "/") {
		if !isSegment(segment) {
			return "", ErrName
		}
	}
	return Name(text), nil
}

func isSegment(text string) bool {
	switch text {
	case "", ".", "..", "-":
		return false
	}
	return !strings.ContainsAny(text, `%/\`) && utf8.ValidString(text)
}

// Covers reports whether other is n or below it.
func (n Name) Covers(other Name) bool {
	return n == Root || strings.HasPrefix(string(other), string(n)) && (len(n) == len(other) || other[len(n)] == '/')
}

// Segments returns the parts between the slashes, and none for the root.
func (n Name) Segments() []string {
	if n == Root {
		return nil
	}
	return strings.Split(string(n), "/")
}

// Parent returns the parent of a resource: the name without its collection
// and ID, or without its singleton.
func (n Name) Parent() Name {
	segments := n.Segments()
	drop := 2 - len(segments)%2
	if len(segments) < drop {
		return Root
	}
	return Name(strings.Join(segments[:len(segments)-drop], "/"))
}

// child returns the name of a resource in a collection of n.
func (n Name) child(collection, id string) Name {
	if n == Root {
		return Name(collection + "/" + id)
	}
	return n + Name("/"+collection+"/"+id)
}

// compareNames orders names by UTF-16 code units, which is how the replies to
// clients are sorted (§4.4).
func compareNames[T ~string](a, b T) int {
	for a != "" && b != "" {
		x, sizeX := utf8.DecodeRuneInString(string(a))
		y, sizeY := utf8.DecodeRuneInString(string(b))
		if x != y {
			// Only a surrogate pair can sort below a larger code point.
			first := func(r rune) rune {
				if high, _ := utf16.EncodeRune(r); high != utf8.RuneError {
					return high
				}
				return r
			}
			if first(x) != first(y) {
				return int(first(x) - first(y))
			}
			return int(x - y)
		}
		a, b = a[sizeX:], b[sizeY:]
	}
	return len(a) - len(b)
}
