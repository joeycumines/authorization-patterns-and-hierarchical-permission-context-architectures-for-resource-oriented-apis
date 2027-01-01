package authz

import (
	"slices"
	"strings"
	"unicode"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"

	"example.com/authz/authzv1"
)

const (
	emptyMessage     protoreflect.FullName = "google.protobuf.Empty"
	maskMessage      protoreflect.FullName = "google.protobuf.FieldMask"
	operationMessage protoreflect.FullName = "google.longrunning.Operation"
)

func (o Operation) singular() Operation {
	return Operation(strings.TrimPrefix(string(o), "BATCH_"))
}

func (o Operation) writes() bool {
	return o.singular() == OpCreate || o.singular() == OpUpdate
}

// operationOf returns the standard method with this name, or "".
func operationOf(rpc string, resource *Resource) Operation {
	_, one, _ := strings.Cut(resource.Type, "/")
	if rest, batch := strings.CutPrefix(rpc, "Batch"); batch {
		for _, operation := range []Operation{OpGet, OpCreate, OpUpdate, OpDelete} {
			if resource.Plural != "" && rest == title(operation)+upperFirst(resource.Plural) {
				return "BATCH_" + operation
			}
		}
		// A resource can be called Batch, so go on.
	}
	for _, operation := range []Operation{OpGet, OpCreate, OpUpdate, OpDelete} {
		if rpc == title(operation)+one {
			return operation
		}
	}
	if resource.Plural != "" && rpc == "List"+upperFirst(resource.Plural) {
		return OpList
	}
	return ""
}

func title(operation Operation) string {
	return string(operation[:1]) + strings.ToLower(string(operation[1:]))
}

func upperFirst(text string) string {
	return strings.ToUpper(text[:1]) + text[1:]
}

// idFieldOf returns book_id for library.example/Book.
func idFieldOf(resource *Resource) string {
	_, noun, _ := strings.Cut(resource.Type, "/")
	var name strings.Builder
	for i, r := range noun {
		if i > 0 && unicode.IsUpper(r) {
			name.WriteByte('_')
		}
		name.WriteRune(unicode.ToLower(r))
	}
	return name.String() + "_id"
}

// shape finds the standard method that an RPC is, or nil. It has the name, the
// request and the response of one (AIP-131 to AIP-135, AIP-231 to AIP-235).
func (d *deriver) shape(service protoreflect.ServiceDescriptor, method protoreflect.MethodDescriptor, resources []*Resource) *Shape {
	owner := service.ParentFile().Package()
	if method.Input().FullName() != owner.Append(method.Name()+"Request") || method.IsStreamingClient() || method.IsStreamingServer() {
		return nil
	}
	var found *Shape
	for _, resource := range resources {
		operation := operationOf(string(method.Name()), resource)
		if operation == "" || !returns(owner, method, operation, resource) {
			continue
		}
		if found == nil {
			if binding := d.locate(method.Input(), resource, operation); binding != nil {
				found = &Shape{Operation: operation, Resource: resource, Binding: *binding}
				if operation == OpCreate {
					found.IDField = idFieldOf(resource)
				}
				continue
			}
		}
		// Nothing would check the guards of a resource that it seems to write.
		if operation.writes() && len((&Writer{Messages: d.writeFields(resource)}).guards()) > 0 {
			d.fail(service.FullName().Append(method.Name()), "it is not a standard method, and %s has guarded fields", resource.Type)
		}
	}
	return found
}

func returns(owner protoreflect.FullName, method protoreflect.MethodDescriptor, operation Operation, resource *Resource) bool {
	output := method.Output()
	isResource := output.FullName() == resource.Message
	isLong := output.FullName() == operationMessage
	isEmpty := output.FullName() == emptyMessage
	lists := false
	if output.FullName() == owner.Append(method.Name()+"Response") {
		for field := range descriptors(output.Fields()) {
			lists = lists || isMessageList(field) && field.Message().FullName() == resource.Message
		}
	}
	switch operation {
	case OpGet:
		return isResource
	case OpList, OpBatchGet:
		return lists
	case OpCreate, OpUpdate:
		return isResource || isLong
	case OpDelete:
		return isResource || isEmpty || isLong
	case OpBatchCreate, OpBatchUpdate:
		return isLong || lists
	default:
		return isEmpty || isLong || lists
	}
}

// locate finds where a standard request names what it acts on, or nil.
func (d *deriver) locate(input protoreflect.MessageDescriptor, resource *Resource, operation Operation) *Binding {
	parents := parentsOf(resource.Patterns)
	onlyRoot := !slices.ContainsFunc(parents, func(p Pattern) bool { return !p.isRoot() })
	refers := func(field protoreflect.FieldDescriptor, asParent bool) bool {
		return d.referenceOf(field) == reference{resource: resource.Type, isParent: asParent}
	}
	at := func(kind TargetKind, path string) *Binding {
		patterns := resource.Patterns
		if kind != OnResource {
			patterns = parents
		}
		return &Binding{Target: Target{Path: path, Kind: kind}, Patterns: patterns, PerItem: operation != operation.singular()}
	}
	switch operation {
	case OpGet, OpDelete:
		if name := fieldOf(input, "name"); isText(name) && refers(name, false) {
			return at(OnResource, "name")
		}
	case OpList, OpCreate:
		parent := fieldOf(input, "parent")
		if parent == nil && onlyRoot {
			return at(OnRoot, "")
		}
		if isText(parent) && refers(parent, true) {
			return at(OnParent, "parent")
		}
	case OpUpdate:
		if path := d.bodyName(input, resource); path != "" {
			return at(OnResource, path)
		}
	case OpBatchGet, OpBatchDelete:
		names, child := fieldOf(input, "names"), requestOf(input)
		if (names == nil) == (fieldOf(input, "requests") == nil) {
			return nil
		}
		if names != nil && names.Kind() == protoreflect.StringKind && names.IsList() && refers(names, false) {
			return at(OnResource, "names[]")
		}
		if child != nil && isText(fieldOf(child, "name")) && refers(fieldOf(child, "name"), false) {
			return at(OnResource, "requests[].name")
		}
	case OpBatchCreate:
		child := requestOf(input)
		if child == nil || bodyOf(child, resource) == nil {
			return nil
		}
		parent := fieldOf(child, "parent")
		if parent == nil && onlyRoot {
			return at(OnRoot, "")
		}
		if parent == nil || isText(parent) && refers(parent, true) {
			return at(OnParent, "requests[].parent")
		}
	case OpBatchUpdate:
		if child := requestOf(input); child != nil && hasMask(input) {
			if path := d.bodyName(child, resource); path != "" {
				return at(OnResource, "requests[]."+path)
			}
		}
	}
	return nil
}

// requestOf returns the request of each item of a batch.
func requestOf(input protoreflect.MessageDescriptor) protoreflect.MessageDescriptor {
	if field := fieldOf(input, "requests"); isMessageList(field) {
		return field.Message()
	}
	return nil
}

// bodyName returns the path to the name of the resource in an Update.
func (d *deriver) bodyName(request protoreflect.MessageDescriptor, resource *Resource) string {
	body := bodyOf(request, resource)
	if body == nil || !hasMask(request) || !isText(fieldOf(body.Message(), resource.NameField)) {
		return ""
	}
	return string(body.Name()) + "." + resource.NameField
}

func bodyOf(request protoreflect.MessageDescriptor, resource *Resource) protoreflect.FieldDescriptor {
	for field := range descriptors(request.Fields()) {
		if isMessage(field) && field.Message().FullName() == resource.Message {
			return field
		}
	}
	return nil
}

// hasMask reports whether a request has a mask that can be read, or none.
func hasMask(request protoreflect.MessageDescriptor) bool {
	mask := fieldOf(request, "update_mask")
	return mask == nil || isMessage(mask) && mask.Message().FullName() == maskMessage
}

// upsert returns what an Update that can create the resource also needs.
func (d *deriver) upsert(input protoreflect.MessageDescriptor, shape *Shape) []Requirement {
	if shape.Operation.singular() != OpUpdate {
		return nil
	}
	request, condition := input, "allow_missing"
	if shape.Binding.PerItem {
		request, condition = requestOf(input), "requests[].allow_missing"
	}
	if !d.allowsMissing(request) {
		return nil
	}
	binding := Binding{
		Target:   Target{Path: shape.Binding.Target.Path, Kind: OnParentOf},
		Patterns: shape.Resource.Patterns,
		PerItem:  shape.Binding.PerItem,
	}
	return d.requirement(d.standardPermission(OpCreate, shape.Resource), binding, condition)
}

func (d *deriver) allowsMissing(request protoreflect.MessageDescriptor) bool {
	field := fieldOf(request, "allow_missing")
	if field != nil && !isFlag(field) {
		d.fail(request.FullName(), "its allow_missing is not a boolean field")
	}
	return isFlag(field)
}

// writer describes what a standard Create or Update writes, or is nil.
func (d *deriver) writer(m *Method, shape *Shape) *Writer {
	if shape == nil || !shape.Operation.writes() {
		return nil
	}
	request, prefix := m.Input, ""
	if shape.Binding.PerItem {
		request, prefix = requestOf(m.Input), "requests[]."
	}
	body := bodyOf(request, shape.Resource)
	if body == nil {
		d.fail(m.RPC, "the request does not hold the resource")
		return nil
	}
	operation := shape.Operation.singular()
	return &Writer{
		Operation:    operation,
		Body:         prefix + string(body.Name()),
		Binding:      shape.Binding,
		Messages:     d.writeFields(shape.Resource),
		HasMask:      operation == OpUpdate && fieldOf(request, "update_mask") != nil,
		AllowMissing: operation == OpUpdate && d.allowsMissing(request),
	}
}

// writeFields lists the fields of a resource and of every message that can be
// written in it, with their guards.
func (d *deriver) writeFields(resource *Resource) [][]WriteField {
	var messages [][]WriteField
	i := slices.IndexFunc(d.messages, func(m protoreflect.MessageDescriptor) bool { return m.FullName() == resource.Message })
	if i < 0 {
		return nil
	}
	reached := []protoreflect.MessageDescriptor{d.messages[i]}
	for at := 0; at < len(reached); at++ {
		var fields []WriteField
		for field := range descriptors(reached[at].Fields()) {
			isName := at == 0 && string(field.Name()) == resource.NameField
			writable := !isName && !isServerSet(field)
			f := WriteField{
				Name:       string(field.Name()),
				Oneof:      realOneof(field),
				Child:      -1,
				Collection: field.IsList() || field.IsMap(),
				Writable:   writable,
				Guard:      d.guard(field, resource),
			}
			if held := heldBy(field); held != nil && f.Writable {
				f.Child = slices.IndexFunc(reached, func(m protoreflect.MessageDescriptor) bool { return m.FullName() == held.FullName() })
				if f.Child < 0 {
					f.Child = len(reached)
					reached = append(reached, held)
				}
			}
			if f.Guard != nil && !f.Writable {
				d.fail(field.FullName(), "a guard on a field that nobody writes")
			}
			fields = append(fields, f)
		}
		messages = append(messages, fields)
	}
	return messages
}

// heldBy returns the message in a field. A map holds that of its values.
func heldBy(field protoreflect.FieldDescriptor) protoreflect.MessageDescriptor {
	if field.IsMap() {
		return field.MapValue().Message()
	}
	return field.Message()
}

func (d *deriver) guard(field protoreflect.FieldDescriptor, resource *Resource) *Permission {
	authz, found, err := option(field.Options(), d.field, &authzv1.FieldAuthz{})
	if err != nil {
		d.fail(field.FullName(), "%w", err)
	}
	if !found || err != nil {
		return nil
	}
	class := AccessClass("")
	switch authz.GetAccessClass() {
	case authzv1.FieldAuthz_UPDATE:
		class = Update
	case authzv1.FieldAuthz_ADMIN:
		class = Admin
	}
	return d.permission(resource.Type, authz.GetOperation(), class, authz.GetExplicitGrantOnly())
}

// batch describes the items of a method, if it has one list of them.
func (d *deriver) batch(m *Method, service protoreflect.ServiceDescriptor, method protoreflect.MethodDescriptor, authz *authzv1.MethodAuthz, wildcards []string) *Batch {
	var lists []string
	collect := func(b Binding) {
		if !b.PerItem {
			return
		}
		items := "requests"
		if b.Target.Kind != OnRoot {
			items = itemsOf(b.Target.Path)
		}
		if !slices.Contains(lists, items) {
			lists = append(lists, items)
		}
	}
	for _, r := range m.Requirements {
		collect(r.Binding)
	}
	if m.Shape != nil {
		collect(m.Shape.Binding)
	}
	if len(lists) == 0 && isFlag(fieldOf(m.Input, "return_partial_success")) {
		for field := range descriptors(m.Input.Fields()) {
			if isMessageList(field) {
				lists = append(lists, string(field.Name()))
			}
		}
	}
	partial, metadata := d.partial(m, service, method, authz, len(lists))
	if len(lists) != 1 {
		return nil
	}
	b := &Batch{Items: lists[0], PartialSuccess: partial, Metadata: metadata}
	if list := fieldOf(m.Input, b.Items); isMessageList(list) {
		for field := range descriptors(m.Input.Fields()) {
			name := string(field.Name())
			if name != "parent" && name != b.Items && fieldOf(list.Message(), name) != nil {
				b.Hoisted = append(b.Hoisted, name)
			}
		}
		if m.Shape != nil && m.Shape.Operation == OpBatchCreate && isText(fieldOf(list.Message(), idFieldOf(m.Shape.Resource))) {
			b.ItemID = idFieldOf(m.Shape.Resource)
		}
	}
	if parent := d.batchParent(m); parent != nil {
		b.Parent = &Binding{
			Target:    Target{Path: "parent", Kind: OnParent},
			Patterns:  parentsOf(parent.Patterns),
			Wildcards: wildcards,
		}
	}
	return b
}

// batchParent returns the type of the items, if the batch can name their
// parent.
func (d *deriver) batchParent(m *Method) *Resource {
	field := fieldOf(m.Input, "parent")
	if field == nil || !isText(field) && m.Shape == nil {
		return nil
	}
	named := d.referenceOf(field)
	if m.Shape != nil {
		if !isText(field) || named != (reference{resource: m.Shape.Resource.Type, isParent: true}) {
			d.fail(m.RPC, "its parent is not that of its items")
		}
		return m.Shape.Resource
	}
	for _, r := range m.Requirements {
		if r.Binding.PerItem && r.Permission.ResourceType != named.resource {
			return nil
		}
	}
	if !named.isParent {
		return nil
	}
	return d.resourceType(named.resource)
}

func (d *deriver) partial(m *Method, service protoreflect.ServiceDescriptor, method protoreflect.MethodDescriptor, authz *authzv1.MethodAuthz, lists int) (PartialSuccess, string) {
	reports := d.reports(service, method)
	selects := isFlag(fieldOf(m.Input, "return_partial_success"))
	isLong := method.Output().FullName() == operationMessage
	capable := lists == 1 && !(m.Shape != nil && m.Shape.Operation == OpBatchGet) && !m.ServerStreaming
	if stated := authz.GetPartialSuccess(); stated != 0 {
		mode := PartialSuccess(stated.String())
		known := mode == Never || mode == Always || mode == RequestSelected
		if !known || !capable || mode != Never && !isLong || mode == RequestSelected && !selects {
			d.fail(m.RPC, "it cannot report the results of single items as %s", stated)
		}
		return mode, reports
	}
	if !isLong || !selects && reports == "" {
		return Never, reports
	}
	if lists > 1 {
		d.fail(m.RPC, "it has several lists, so a result cannot name its item")
	}
	switch {
	case !capable:
		return Never, reports
	case selects:
		return RequestSelected, reports
	}
	return Always, reports
}

// reports returns the metadata of an Operation, by the name that the method
// declares, if it has failed_requests.
func (d *deriver) reports(service protoreflect.ServiceDescriptor, method protoreflect.MethodDescriptor) string {
	info, _ := proto.GetExtension(method.Options(), longrunningpb.E_OperationInfo).(*longrunningpb.OperationInfo)
	stated := protoreflect.FullName(info.GetMetadataType())
	if stated == "" {
		return ""
	}
	// A name without a package is one of the service's own (AIP-151).
	for _, name := range []protoreflect.FullName{service.ParentFile().Package() + "." + stated, stated} {
		for _, message := range d.messages {
			if message.FullName() == name {
				if fieldOf(message, "failed_requests") == nil {
					return ""
				}
				return string(stated)
			}
		}
	}
	return ""
}
