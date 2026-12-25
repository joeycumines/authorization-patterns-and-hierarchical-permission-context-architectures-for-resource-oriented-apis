package main

import (
	"regexp"
	"slices"
	"unicode/utf16"

	"google.golang.org/protobuf/reflect/protoreflect"
)

func get(message protoreflect.Message, name protoreflect.Name) protoreflect.Value {
	return message.Get(message.Descriptor().Fields().ByName(name))
}

func has(message protoreflect.Message, name protoreflect.Name) bool {
	return message.Has(message.Descriptor().Fields().ByName(name))
}

func messages(message protoreflect.Message, name protoreflect.Name) []protoreflect.Message {
	list := get(message, name).List()
	out := make([]protoreflect.Message, list.Len())
	for i := range out {
		out[i] = list.Get(i).Message()
	}
	return out
}

// target is the arm that an anchor or a scope has set, and what it says.
func target(message protoreflect.Message) string {
	arm := message.WhichOneof(message.Descriptor().Oneofs().ByName("target"))
	switch {
	case arm == nil:
		return ""
	case arm.Message() != nil:
		return "root"
	}
	return string(arm.Name()) + ":" + message.Get(arm).String()
}

var plainName = regexp.MustCompile(`^resource:[a-z][a-zA-Z0-9]*(/[a-zA-Z0-9]+)*$|^root$`)

// reader decides about the names for which the libraries have no rule (§3.4).
// A plain name is always good. Any other is good for one reader and bad for
// the other, so that the crate has to be between the two.
type reader struct{ trusting bool }

var trusting, suspicious = reader{true}, reader{false}

func (r reader) named(anchor protoreflect.Message) (string, bool) {
	name := target(anchor)
	return name, name != "" && (r.trusting || plainName.MatchString(name))
}

// faulty reports a query that is refused before anything else is inspected
// (§4.1), or a response-wide error, which discards the whole reply (§4.4).
func (r reader) faulty(message protoreflect.Message) bool {
	if message.Descriptor().FullName() == queryName {
		return r.faultyQuery(message)
	}
	expires := get(message, "expire_time").Message()
	seconds, nanos := get(expires, "seconds").Int(), get(expires, "nanos").Int()
	if !has(message, "expire_time") || seconds < -62135596800 || seconds > 253402300799 || nanos < 0 || nanos > 999999999 {
		return true
	}
	if profile := get(message, "profile").Enum(); profile != 1 && profile != 2 {
		return true
	}
	return faultyKeys(message) || r.sharedAnchors(message)
}

func (r reader) faultyQuery(message protoreflect.Message) bool {
	anchors := messages(message, "anchors")
	seen := map[string]bool{}
	for _, anchor := range anchors {
		name, good := r.named(anchor)
		if !good || seen[name] {
			return true
		}
		seen[name] = true
	}
	maximum := get(message, "max_profile").Enum()
	return len(anchors) == 0 || get(message, "service").String() == "" || maximum < 0 || maximum > 2
}

func faultyKeys(message protoreflect.Message) bool {
	ids := map[int64]bool{}
	for _, set := range messages(message, "key_sets") {
		id, keys := get(set, "id").Int(), get(set, "keys").List()
		if id < 1 || ids[id] {
			return true
		}
		ids[id] = true
		for i := 1; i < keys.Len(); i++ {
			before, after := utf16.Encode([]rune(keys.Get(i-1).String())), utf16.Encode([]rune(keys.Get(i).String()))
			if slices.Compare(before, after) >= 0 {
				return true
			}
		}
	}
	return false
}

// sharedAnchors reports two contexts with one canonical anchor, or with one
// requested anchor. A context takes part once those of its own are good, even
// if it is discarded for something else.
func (r reader) sharedAnchors(message protoreflect.Message) bool {
	canonical, requested := map[string]bool{}, map[string]bool{}
	for _, context := range messages(message, "contexts") {
		anchor, good := r.named(get(context, "anchor").Message())
		if !good {
			continue
		}
		if canonical[anchor] {
			return true
		}
		canonical[anchor] = true
		own := map[string]bool{}
		for _, asked := range messages(context, "requested_anchors") {
			name, each := r.named(asked)
			own[name], good = true, good && each
		}
		if !good {
			continue
		}
		for name := range own {
			if requested[name] {
				return true
			}
			requested[name] = true
		}
	}
	return false
}

// plainlyGood reports a context in which nothing can be wrong: only plain
// names, and only allows without holes, each for the anchor itself.
func plainlyGood(context protoreflect.Message) bool {
	anchor, good := suspicious.named(get(context, "anchor").Message())
	for _, asked := range messages(context, "requested_anchors") {
		_, plain := suspicious.named(asked)
		good = good && plain
	}
	for _, claim := range messages(context, "claims") {
		good = good && target(get(claim, "scope").Message()) == anchor && get(claim, "key_set").Int() > 0 &&
			get(claim, "kind").Enum() == 1 && len(messages(claim, "holes")) == 0
	}
	return good
}
