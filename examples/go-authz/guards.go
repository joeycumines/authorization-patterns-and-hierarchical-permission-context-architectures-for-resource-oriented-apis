package authz

import (
	"maps"
	"slices"
	"strings"

	"google.golang.org/protobuf/reflect/protoreflect"
)

// Bounds on what is read of one request to find its guards. Beyond them the
// request counts as one that writes every field.
const (
	maxMaskPaths     = 1024
	maxMaskWildcards = 8
	maxWrittenPaths  = 10_000
)

// write is what one item, or a request without items, says about a change.
type write struct {
	// body is the resource in the request, or nil.
	body protoreflect.Message
	// masks are the field masks that apply. An item can have one beside that
	// of its batch.
	masks [][]string
	// upsert: the resource is created if it does not exist.
	upsert bool
}

func (w *write) addMask(from protoreflect.Message) {
	if paths, ok := maskAt(from, "update_mask"); ok {
		w.masks = append(w.masks, paths)
	}
}

// selectGuards returns the permissions that guard what a request writes
// (§4.5), and false if a mask is malformed. It then counts as one that names
// every field.
func (w *Writer) selectGuards(change write) ([]*Permission, bool) {
	written, valid := newWritten(w.Messages), true
	for _, paths := range change.masks {
		valid = written.addMask(paths) && valid
	}
	switch masked := len(change.masks) > 0; {
	case w.Operation == OpCreate:
		// A mask neither narrows nor extends a creation, which has no earlier
		// member of a oneof to clear either.
		written = newWritten(w.Messages)
		written.populate(change.body, false)
	case !masked && !w.HasMask:
		written.whole[0] = true
	case !masked || change.upsert:
		written.populate(change.body, true)
	}
	if !valid {
		written.whole[0] = true
	}
	return written.guards(), valid
}

// written is the set of fields that a request writes. A message is the index
// of its fields in messages.
type written struct {
	fields map[*WriteField]bool
	// whole has the messages of which every field is written.
	whole    map[int]bool
	messages [][]WriteField
}

func newWritten(messages [][]WriteField) *written {
	return &written{messages: messages, fields: map[*WriteField]bool{}, whole: map[int]bool{}}
}

func (w *written) populate(body protoreflect.Message, clears bool) {
	paths := w.populated(body)
	if len(paths) > maxWrittenPaths {
		w.whole[0] = true
		return
	}
	for _, path := range paths {
		w.add(path, clears)
	}
}

// populated returns the paths that a request without a mask writes: singular
// messages down to their fields, and collections as a whole. An empty message
// writes nothing, unless it is the chosen member of a oneof.
func (w *written) populated(body protoreflect.Message) [][]string {
	type part struct {
		message protoreflect.Message
		path    []string
		fields  int
	}
	var paths [][]string
	queue := []part{{message: body}}
	for i := 0; i < len(queue); i++ {
		at := queue[i]
		if at.message == nil {
			continue
		}
		unread := unread(at.message)
		for _, declared := range w.messages[at.fields] {
			fd := fieldNamed(at.message, declared.Name)
			if fd == nil || !declared.Writable || !at.message.Has(fd) && !unread[fd.Number()] {
				continue
			}
			here := append(slices.Clone(at.path), declared.Name)
			if declared.Collection || declared.Child < 0 || !isMessage(fd) || !at.message.Has(fd) {
				paths = append(paths, here)
				continue
			}
			child := at.message.Get(fd).Message()
			if hasFields(child) {
				queue = append(queue, part{child, here, declared.Child})
			} else if declared.Oneof != "" {
				paths = append(paths, here)
			}
		}
	}
	return paths
}

func hasFields(message protoreflect.Message) bool {
	found := len(unread(message)) > 0
	message.Range(func(protoreflect.FieldDescriptor, protoreflect.Value) bool {
		found = true
		return false
	})
	return found
}

// position is where a path stands: before the name of a field, or before the
// key or index of an entry.
type position struct {
	// fields has the messages of which the next segment names a field.
	fields map[int]bool
	// entries has the messages in a collection of which it names one.
	entries map[int]bool
	// singular: the last segment named a field that is no collection, after
	// which "*" has no meaning.
	singular bool
}

func newPosition() position { return position{fields: map[int]bool{}, entries: map[int]bool{}} }

// addMask adds what a field mask writes. It returns false if the mask is
// malformed.
func (w *written) addMask(paths []string) bool {
	if len(paths) > maxMaskPaths {
		return false
	}
	valid := true
	for _, text := range paths {
		if text == "*" {
			w.whole[0] = true
		}
		path, ok := splitPath(text)
		valid = ok && w.add(path, true) && valid
	}
	return valid
}

// add adds what a path writes: the field, what is in it and what it is in. If
// clears, choosing a member of a oneof also writes the other members.
func (w *written) add(path []string, clears bool) bool {
	positions, ok := w.follow(path)
	if !ok {
		return false
	}
	// Go back from the end, because a route that ends at a field which nobody
	// can write does not write the messages on its way.
	after := positions[len(path)]
	maps.Copy(w.whole, after.fields)
	maps.Copy(w.whole, after.entries)
	for i, segment := range slices.Backward(path) {
		before := newPosition()
		for message := range positions[i].entries {
			if after.fields[message] {
				before.entries[message] = true
			}
		}
		for message := range positions[i].fields {
			if w.writes(message, segment, after, clears) {
				before.fields[message] = true
			}
		}
		after = before
	}
	return true
}

// follow returns where a path stands before each segment and after the last.
func (w *written) follow(path []string) ([]position, bool) {
	start := newPosition()
	start.fields[0] = true
	positions := []position{start}
	wildcards := 0
	for _, segment := range path {
		here := positions[len(positions)-1]
		if segment == "*" {
			if wildcards++; here.singular || wildcards > maxMaskWildcards {
				return nil, false
			}
		}
		next := newPosition()
		maps.Copy(next.fields, here.entries)
		for message := range here.fields {
			for _, field := range w.messages[message] {
				if segment != "*" && segment != field.Name {
					continue
				}
				next.singular = next.singular || !field.Collection
				switch {
				case field.Child < 0:
				case field.Collection:
					next.entries[field.Child] = true
				default:
					next.fields[field.Child] = true
				}
			}
		}
		positions = append(positions, next)
	}
	return positions, true
}

// writes reports whether a segment, and the path after it, write anything in
// a message, and adds the fields.
func (w *written) writes(message int, segment string, after position, clears bool) bool {
	named, writes := false, false
	for i := range w.messages[message] {
		field := &w.messages[message][i]
		if segment != "*" && segment != field.Name {
			continue
		}
		named = true
		if !field.Writable {
			continue
		}
		if clears && w.clearOthers(message, field) {
			writes = true
		}
		inside := after.fields
		if field.Collection {
			inside = after.entries
		}
		if field.Child < 0 || inside[field.Child] {
			w.fields[field] = true
			writes = true
		}
	}
	// The guards above a name that does not exist still apply.
	return writes || !named
}

// clearOthers adds the other members of a oneof.
func (w *written) clearOthers(message int, chosen *WriteField) bool {
	cleared := false
	for i := range w.messages[message] {
		field := &w.messages[message][i]
		if field == chosen || !field.Writable || field.Oneof == "" || field.Oneof != chosen.Oneof {
			continue
		}
		cleared = true
		w.fields[field] = true
		if field.Child >= 0 {
			w.whole[field.Child] = true
		}
	}
	return cleared
}

// guards returns every guard on a written field.
func (w *written) guards() []*Permission {
	queue := slices.Collect(maps.Keys(w.whole))
	for len(queue) > 0 {
		message := queue[0]
		queue = queue[1:]
		for _, field := range w.messages[message] {
			if field.Child >= 0 && !w.whole[field.Child] {
				w.whole[field.Child] = true
				queue = append(queue, field.Child)
			}
		}
	}
	var guards []*Permission
	for message, fields := range w.messages {
		for i := range fields {
			field := &fields[i]
			if field.Guard != nil && field.Writable && (w.whole[message] || w.fields[field]) &&
				!slices.Contains(guards, field.Guard) {
				guards = append(guards, field.Guard)
			}
		}
	}
	return guards
}

// splitPath returns the segments of a mask path. A dot between backquotes
// belongs to a key.
func splitPath(text string) ([]string, bool) {
	var path []string
	quoted, start := false, 0
	for i := range len(text) + 1 {
		if i < len(text) {
			if text[i] == '`' {
				quoted = !quoted
			}
			if text[i] != '.' || quoted {
				continue
			}
		}
		segment := text[start:i]
		plain := strings.ReplaceAll(segment, "`", "")
		if plain == "" {
			return nil, false
		}
		if plain == "*" && segment != "*" {
			plain = "`*`" // A quoted "*" is a key and not a wildcard.
		}
		path, start = append(path, plain), i+1
	}
	return path, !quoted
}
