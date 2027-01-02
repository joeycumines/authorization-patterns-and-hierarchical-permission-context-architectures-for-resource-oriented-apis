package authz

import (
	"slices"
	"strings"

	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// check is a permission that a request needs in some place.
type check struct {
	permission *Permission
	// supplied is the name as the request gives it.
	supplied string
	target   Target
	place    place
}

// place is where a permission is needed. The zero place is no place: the
// request gives no name that the permission can apply to.
type place struct {
	// name is the place, if it is a single one.
	name Name
	// pattern describes the places that a "-" stands for.
	pattern Pattern
	kind    placeKind
}

type placeKind uint8

const (
	unbound placeKind = iota
	single
	wildcard
)

func at(name Name) place { return place{kind: single, name: name} }

// item is one of the requests of a batch.
type item struct {
	// id is the ID that the item chooses for what it creates.
	id     string
	checks []check
	// place is what a standard batch says that the item is about.
	place place
	// named reports whether the method is a standard batch with such places.
	named  bool
	upsert bool
	// spares: a missing resource is no failure.
	spares  bool
	invalid bool
}

// plan is all that a request says about its authorization.
type plan struct {
	method *Method
	// parent is that of a batch, if the request gives one.
	parent *check
	// blank is what an item of an empty batch would need.
	blank *item
	id    string
	// checks are those of the whole operation.
	checks []check
	items  []*item
	// place is what a standard method is about, if it is no batch.
	place   place
	partial bool
	upsert  bool
	// spares: a missing resource is no failure.
	spares  bool
	invalid bool
}

// binder reads the targets of a request (§4.2, §4.3).
type binder struct {
	in      *Interpretation
	message protoreflect.Message
	plan
}

func (in *Interpretation) bind(method *Method, message protoreflect.Message) *plan {
	b := &binder{in: in, message: message, plan: plan{method: method}}
	for i := range method.Requirements {
		b.require(&method.Requirements[i])
	}
	b.guard()
	if method.Batch != nil {
		b.bindItems()
	}
	b.bindTarget()
	return &b.plan
}

// splitItems splits requests[].book.name into requests and book.name.
func splitItems(path string) (items, field string) {
	items, field, split := strings.Cut(path, "[]")
	if !split {
		return "", path
	}
	return items, strings.TrimPrefix(field, ".")
}

func (b *binder) require(r *Requirement) {
	if !r.Binding.PerItem {
		if b.applies(r.Condition, 0) {
			b.checks = append(b.checks, newCheck(r.Permission, &r.Binding, b.supplied(&r.Binding)))
		}
		return
	}
	items := "requests"
	if r.Binding.Target.Kind != OnRoot {
		items, _ = splitItems(r.Binding.Target.Path)
	}
	count := b.count(items)
	if count == 0 && b.applies(r.Condition, 0) {
		// A requirement without a target is not satisfied.
		b.checks = append(b.checks, check{permission: r.Permission, target: r.Binding.Target})
	}
	for i := range count {
		item := b.item(i)
		if !b.applies(r.Condition, i) {
			continue
		}
		for _, name := range b.names(&r.Binding, i) {
			item.checks = append(item.checks, newCheck(r.Permission, &r.Binding, name))
		}
	}
}

// supplied returns the name that a request without items gives.
func (b *binder) supplied(binding *Binding) string {
	if binding.Target.Kind == OnRoot {
		return ""
	}
	return textAt(b.message, binding.Target.Path)
}

func (b *binder) item(i int) *item {
	for len(b.items) <= i {
		b.items = append(b.items, &item{})
	}
	return b.items[i]
}

// count returns how many items to bind. An empty batch binds one that is
// blank (§4.3).
func (b *binder) count(items string) int {
	count := lengthAt(b.message, items)
	if batch := b.method.Batch; count == 0 && batch != nil && items == batch.Items {
		return 1
	}
	return count
}

// entry returns an item that is a message, or nil.
func (b *binder) entry(items string, i int) protoreflect.Message {
	if value, ok := elementAt(b.message, items, i).(protoreflect.Message); ok {
		return value
	}
	return nil
}

func (b *binder) applies(condition string, i int) bool {
	if condition == "" {
		return true
	}
	items, field := splitItems(condition)
	if items == "" {
		return flagAt(b.message, field)
	}
	return b.isHoisted(items, field) && flagAt(b.message, field) || flagAt(b.entry(items, i), field)
}

// isHoisted reports whether a field of the batch counts for the same field
// of every item.
func (b *binder) isHoisted(items, field string) bool {
	batch := b.method.Batch
	first, _, _ := strings.Cut(field, ".")
	return batch != nil && batch.Items == items && slices.Contains(batch.Hoisted, first)
}

// names returns what an item gives as the name of a target: its own last,
// and before it that of the batch if it differs. Both are authorized (§4.2).
func (b *binder) names(binding *Binding, i int) []string {
	if binding.Target.Kind == OnRoot {
		return []string{""}
	}
	items, field := splitItems(binding.Target.Path)
	own := ""
	switch entry := elementAt(b.message, items, i).(type) {
	case protoreflect.Message:
		own = textAt(entry, field)
	case string:
		own = entry
	}
	var names []string
	if b.isHoisted(items, field) {
		if top := textAt(b.message, field); top != "" && top != own {
			names = append(names, top)
		}
	}
	if own == "" && b.inheritsParent(binding) {
		own = textAt(b.message, "parent")
	}
	if own != "" || len(names) == 0 {
		names = append(names, own)
	}
	return names
}

// inheritsParent: only an item of a BatchCreate takes the parent of its batch.
func (b *binder) inheritsParent(binding *Binding) bool {
	shape, batch := b.method.Shape, b.method.Batch
	return shape != nil && shape.Operation == OpBatchCreate && batch != nil && batch.Parent != nil &&
		binding.Target == Target{Path: "requests[].parent", Kind: OnParent}
}

// guard adds a check for every guarded field that the request writes (§4.5).
func (b *binder) guard() {
	w, batch := b.method.Writer, b.method.Batch
	if w == nil {
		return
	}
	items, field := splitItems(w.Body)
	count := 1
	if items != "" {
		count = b.count(items)
	}
	hoists := func(name string) bool { return batch != nil && slices.Contains(batch.Hoisted, name) }
	for i := range count {
		own := b.message
		var names []string
		if items != "" {
			own, names = b.entry(items, i), b.names(&w.Binding, i)
		} else {
			names = []string{b.supplied(&w.Binding)}
		}
		change := write{
			body:   messageAt(own, field),
			upsert: hoists("allow_missing") && flagAt(b.message, "allow_missing") || flagAt(own, "allow_missing"),
		}
		if hoists("update_mask") {
			change.addMask(b.message)
		}
		change.addMask(own)
		guards, valid := w.selectGuards(change)
		checks, invalid := &b.checks, &b.invalid
		if items != "" {
			item := b.item(i)
			item.upsert = change.upsert
			checks, invalid = &item.checks, &item.invalid
		} else {
			b.upsert = change.upsert && w.Operation != OpCreate
		}
		*invalid = *invalid || !valid
		for _, guard := range guards {
			for _, name := range names {
				*checks = append(*checks, newCheck(guard, &w.Binding, name))
				if change.upsert && w.Operation != OpCreate && w.Binding.Target.Kind == OnResource {
					parent := w.Binding
					parent.Target.Kind = OnParentOf
					*checks = append(*checks, newCheck(guard, &parent, name))
				}
			}
		}
	}
}

// bindItems finds what each item of a batch is about, and what is wrong with
// it once it is authorized (§4.3).
func (b *binder) bindItems() {
	shape, batch := b.method.Shape, b.method.Batch
	count := lengthAt(b.message, batch.Items)
	b.item(max(count, 1) - 1)
	b.partial = batch.PartialSuccess == Always ||
		batch.PartialSuccess == RequestSelected && flagAt(b.message, "return_partial_success")
	if batch.Parent != nil && len(b.method.Requirements) > 0 {
		supplied := b.supplied(batch.Parent)
		onlyRoot := !slices.ContainsFunc(batch.Parent.Patterns, func(p Pattern) bool { return !p.isRoot() })
		if supplied != "" || onlyRoot {
			parent := newCheck(b.method.Requirements[0].Permission, batch.Parent, supplied)
			b.parent = &parent
		}
	}
	for i, item := range b.items {
		entry := b.entry(batch.Items, i)
		if shape != nil && shape.Binding.PerItem && len(b.method.Requirements) > 0 {
			names := b.names(&shape.Binding, i)
			item.named, item.place = true, shape.Binding.locate(names[len(names)-1])
		}
		if batch.ItemID != "" {
			item.id = textAt(entry, batch.ItemID)
		}
		item.invalid = item.invalid || b.contradicts(entry)
		if shape == nil {
			continue
		}
		if shape.Operation == OpBatchDelete {
			// Names without a request of their own have only the batch's flag.
			shared := entry == nil || b.isHoisted(batch.Items, "allow_missing")
			item.spares = flagAt(entry, "allow_missing") || shared && flagAt(b.message, "allow_missing")
		}
		creates := shape.Operation == OpBatchCreate
		if b.parent != nil && !b.parent.place.holds(item, creates) ||
			creates && !b.in.canCreate(shape.Resource, item.place, item.id) {
			item.invalid = true
		}
	}
	if count == 0 {
		b.blank, b.items = b.items[len(b.items)-1], nil
	}
	b.findDuplicates()
}

// holds reports whether the direct parent of an item is this one.
func (p place) holds(it *item, creates bool) bool {
	if it.place.kind != single || p.kind == unbound {
		return p.kind != unbound
	}
	own := it.place.name
	if !creates {
		own = own.Parent()
	}
	return p.kind == single && p.name == own || p.kind == wildcard && p.pattern.Matches(own)
}

func (b *binder) findDuplicates() {
	if b.method.Shape == nil {
		return
	}
	creates := b.method.Shape.Operation == OpBatchCreate
	type key struct {
		name Name
		id   string
	}
	seen := map[key]*item{}
	for _, item := range b.items {
		// Two creations without an ID never name the same resource.
		if item.place.kind != single || creates && item.id == "" {
			continue
		}
		this := key{name: item.place.name}
		if creates {
			this.id = item.id
		}
		if other := seen[this]; other != nil {
			other.invalid, item.invalid = true, true
		} else {
			seen[this] = item
		}
	}
}

// contradicts reports whether an item sets a hoisted field to another value
// than its batch.
func (b *binder) contradicts(entry protoreflect.Message) bool {
	return entry != nil && slices.ContainsFunc(b.method.Batch.Hoisted, func(name string) bool {
		top, own := fieldNamed(b.message, name), fieldNamed(entry, name)
		if top == nil || own == nil || !b.message.Has(top) || !entry.Has(own) {
			return false
		}
		if paths, isMask := maskAt(b.message, name); isMask {
			others, _ := maskAt(entry, name)
			return !sameSet(paths, others)
		}
		return !b.message.Get(top).Equal(entry.Get(own))
	})
}

func sameSet(a, b []string) bool {
	return slices.Equal(slices.Compact(slices.Sorted(slices.Values(a))), slices.Compact(slices.Sorted(slices.Values(b))))
}

func (b *binder) bindTarget() {
	shape := b.method.Shape
	if shape == nil || shape.Binding.PerItem || len(b.method.Requirements) == 0 {
		return
	}
	b.place = shape.Binding.locate(b.supplied(&shape.Binding))
	switch shape.Operation {
	case OpCreate:
		if shape.IDField != "" {
			b.id = textAt(b.message, shape.IDField)
			b.invalid = b.invalid || !b.in.canCreate(shape.Resource, b.place, b.id)
		}
	case OpDelete:
		b.spares = flagAt(b.message, "allow_missing")
	}
}

// canCreate reports whether a resource can have the ID that a request chose
// for it under this parent.
func (in *Interpretation) canCreate(resource *Resource, parent place, id string) bool {
	if id == "" {
		return true
	}
	if !isSegment(id) {
		return false
	}
	if parent.kind != single {
		return true
	}
	depth := len(parent.name.Segments())
	return slices.ContainsFunc(resource.Patterns, func(p Pattern) bool {
		if len(p.atoms) != depth+2 || p.atoms[depth].id {
			return false
		}
		return p.Matches(parent.name.child(p.atoms[depth].text, id))
	})
}

func newCheck(permission *Permission, binding *Binding, supplied string) check {
	return check{permission: permission, target: binding.Target, supplied: supplied, place: binding.locate(supplied)}
}

// locate returns what a name in a request stands for.
func (b *Binding) locate(supplied string) place {
	if b.Target.Kind == OnRoot {
		return at(Root)
	}
	found := b.find(supplied)
	if b.Target.Kind != OnParentOf {
		return found
	}
	switch found.kind {
	case single:
		return at(found.name.Parent())
	case wildcard:
		if parent := found.pattern.parent(); !parent.isRoot() {
			return place{kind: wildcard, pattern: parent}
		}
	}
	return place{}
}

func (b *Binding) find(supplied string) place {
	if supplied == "" {
		if b.Target.Kind == OnParent && slices.ContainsFunc(b.Patterns, Pattern.isRoot) {
			return at(Root)
		}
		return place{}
	}
	if name, err := ParseName(supplied); err == nil {
		if anyMatches(b.Patterns, name) {
			return at(name)
		}
		return place{}
	}
	if len(supplied) > maxNameBytes || strings.Count(supplied, "/") >= maxNameSegments {
		return place{}
	}
	segments := strings.Split(supplied, "/")
	for _, p := range b.Patterns {
		if names, ok := p.restrict(segments, func(variable string) bool {
			return slices.Contains(b.Wildcards, variable)
		}); ok {
			return place{kind: wildcard, pattern: names}
		}
	}
	return place{}
}

// The functions below read a message by the names of its fields. They accept
// nil, which has none.

func fieldNamed(in protoreflect.Message, name string) protoreflect.FieldDescriptor {
	if in == nil {
		return nil
	}
	return fieldOf(in.Descriptor(), name)
}

// holderAt returns the message with the last field of a path, and that field.
func holderAt(from protoreflect.Message, path string) (protoreflect.Message, protoreflect.FieldDescriptor) {
	names := strings.Split(path, ".")
	for _, name := range names[:len(names)-1] {
		from = messageAt(from, name)
	}
	return from, fieldNamed(from, names[len(names)-1])
}

// messageAt returns the message at a path, or nil if it is not set.
func messageAt(from protoreflect.Message, path string) protoreflect.Message {
	from, fd := holderAt(from, path)
	if fd == nil || !isMessage(fd) || !from.Has(fd) {
		return nil
	}
	return from.Get(fd).Message()
}

func textAt(from protoreflect.Message, path string) string {
	from, fd := holderAt(from, path)
	if fd == nil || !isText(fd) {
		return ""
	}
	return from.Get(fd).String()
}

func flagAt(from protoreflect.Message, path string) bool {
	from, fd := holderAt(from, path)
	return fd != nil && isFlag(fd) && from.Get(fd).Bool()
}

func lengthAt(from protoreflect.Message, path string) int {
	from, fd := holderAt(from, path)
	if fd == nil || !fd.IsList() {
		return 0
	}
	return from.Get(fd).List().Len()
}

// elementAt returns the entry of a repeated field, or nil if there is none.
func elementAt(from protoreflect.Message, path string, i int) any {
	if i >= lengthAt(from, path) {
		return nil
	}
	from, fd := holderAt(from, path)
	return from.Get(fd).List().Get(i).Interface()
}

// maskAt returns the paths of a field mask, and false if it is not set.
func maskAt(from protoreflect.Message, name string) ([]string, bool) {
	value := messageAt(from, name)
	if value == nil || value.Descriptor().FullName() != "google.protobuf.FieldMask" {
		return nil, false
	}
	var paths []string
	for i := range lengthAt(value, "paths") {
		paths = append(paths, elementAt(value, "paths", i).(string))
	}
	return paths, true
}

// unread returns the fields that have a value which the message could not
// keep, such as a number that a closed enum does not declare.
func unread(from protoreflect.Message) map[protowire.Number]bool {
	fields := map[protowire.Number]bool{}
	for rest := from.GetUnknown(); len(rest) > 0; {
		number, _, size := protowire.ConsumeField(rest)
		if size < 0 {
			break
		}
		fields[number] = true
		rest = rest[size:]
	}
	return fields
}
