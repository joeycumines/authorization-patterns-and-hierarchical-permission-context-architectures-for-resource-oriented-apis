package authz

import (
	"cmp"
	"errors"
	"fmt"
	"slices"
	"strings"

	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"

	"example.com/authz/authzv1"
)

// deriver applies the rules of §4.2 to one API.
type deriver struct {
	*declarations
	api string
	// roster has the resources of the packages that serve the API.
	roster []*Resource
	// known has those, and every other resource that a declaration can name.
	known []*Resource
	// candidates has every definition, also a second one of the same type.
	candidates  []*Resource
	permissions []*Permission
}

// Interpret derives what the API of a protobuf service declares. The options
// are those of the package optionPackage.
//
// It refuses what it cannot enforce. Checking every rule of §4.2 is the task
// of the Buf plugin, which reports all of them with their places in the source.
func Interpret(set *descriptorpb.FileDescriptorSet, service, optionPackage string) (*Interpretation, error) {
	read, err := readDescriptors(set, optionPackage)
	if err != nil {
		return nil, err
	}
	encoded, err := proto.MarshalOptions{Deterministic: true}.Marshal(set)
	if err != nil {
		return nil, err
	}
	d := &deriver{declarations: read}
	selected := d.serviceNamed(service)
	if selected == nil {
		return nil, fmt.Errorf("service %s is not in the descriptors", service)
	}
	d.api = d.apiOf(selected)
	members := []protoreflect.ServiceDescriptor{selected}
	for _, other := range d.services {
		if other != selected && d.api != "" && d.serviceAuthz(other) != nil && d.apiOf(other) == d.api {
			members = append(members, other)
		}
	}
	d.collectResources(members)

	in := &Interpretation{Service: service, API: d.api, descriptors: encoded}
	required := false
	for _, member := range members {
		authz := d.serviceAuthz(member)
		d.checkStatedAPI(member, authz.GetApiService())
		required = required || authz.GetRequired()
		for method := range descriptors(member.Methods()) {
			in.Methods = append(in.Methods, d.local(member, method, authz.GetRequired()))
		}
	}
	imports := d.collectImports(members)
	for _, entry := range imports {
		if method := d.imported(entry); method != nil {
			in.Methods = append(in.Methods, method)
		}
	}
	if required {
		d.checkImports(members, imports)
	}
	d.bindKeys(in.Methods)
	in.Resources = d.referenced(in.Methods)
	d.checkAPI(service, in.Methods)
	d.checkResources(in.Resources)
	d.checkGuards()
	in.Permissions = d.permissions
	if err := errors.Join(d.invalid...); err != nil {
		return nil, err
	}
	in.byKey = map[string]*Permission{}
	for _, permission := range in.Permissions {
		in.byKey[permission.Key] = permission
	}
	in.byRPC = map[string]*Method{}
	for _, method := range in.Methods {
		in.byRPC[method.RPC] = method
	}
	return in, in.publish(d.messages)
}

func (d *deriver) fail(where any, format string, args ...any) {
	d.invalid = append(d.invalid, fmt.Errorf("%v: %w", where, fmt.Errorf(format, args...)))
}

// collectResources prefers what the API's own packages say of a type, and
// else takes the first definition.
func (d *deriver) collectResources(members []protoreflect.ServiceDescriptor) {
	var owners []protoreflect.FullName
	for _, member := range members {
		if owner := member.ParentFile().Package(); !slices.Contains(owners, owner) {
			owners = append(owners, owner)
			d.roster = append(d.roster, d.resourcesOf(owner)...)
			for _, message := range d.messages {
				if message.ParentFile().Package() != owner || !proto.HasExtension(message.Options(), annotations.E_Resource) {
					continue
				}
				if r := d.resourceOf(message); r == nil {
					d.fail(message.FullName(), "its type or a pattern of it is not valid")
				} else if !isText(fieldOf(message, r.NameField)) {
					d.fail(message.FullName(), "it has no name in %s", r.NameField)
				}
			}
		}
	}
	d.candidates = slices.Clone(d.roster)
	for _, message := range d.messages {
		if resource := d.resourceOf(message); resource != nil {
			d.candidates = append(d.candidates, resource)
		}
	}
	d.candidates = append(d.candidates, d.defined...)
	for _, resource := range d.candidates {
		if known := d.resourceType(resource.Type); known == nil {
			d.known = append(d.known, resource)
		} else if known.Plural == "" {
			// A definition can leave out the plural, which another one gives.
			known.Plural = resource.Plural
		}
	}
	for i, resource := range d.roster {
		d.roster[i] = d.resourceType(resource.Type)
	}
}

func (d *deriver) resourceType(name string) *Resource {
	i := slices.IndexFunc(d.known, func(r *Resource) bool { return r.Type == name })
	if i < 0 {
		return nil
	}
	return d.known[i]
}

func (d *deriver) resourceMessage(name protoreflect.FullName) *Resource {
	for _, message := range d.messages {
		if message.FullName() == name {
			return d.resourceOf(message)
		}
	}
	return nil
}

func rpcOf(service protoreflect.ServiceDescriptor, method protoreflect.MethodDescriptor) string {
	return string(service.FullName()) + "/" + string(method.Name())
}

func describe(rpc string, method protoreflect.MethodDescriptor) *Method {
	return &Method{
		RPC:             rpc,
		Input:           method.Input(),
		Disposition:     Undeclared,
		Effect:          UnknownEffect,
		ClientStreaming: method.IsStreamingClient(),
		ServerStreaming: method.IsStreamingServer(),
	}
}

func (d *deriver) local(service protoreflect.ServiceDescriptor, method protoreflect.MethodDescriptor, required bool) *Method {
	m := describe(rpcOf(service, method), method)
	authz, found, err := option(method.Options(), d.method, &authzv1.MethodAuthz{})
	resources := d.resourcesOf(service.ParentFile().Package())
	for i, resource := range resources {
		resources[i] = d.resourceType(resource.Type)
	}
	switch {
	case err != nil:
		d.fail(m.RPC, "%w", err)
	case found:
		d.declare(m, service, method, authz, false, resources)
	case required:
		d.fail(m.RPC, "a required service must declare it")
	default:
		d.checkUnguarded(m, d.shape(service, method, resources))
	}
	return m
}

// imported describes an RPC of another API's service that this one serves.
func (d *deriver) imported(entry *authzv1.ImportedMethod) *Method {
	name, member, _ := strings.Cut(entry.GetMethod(), "/")
	service := d.serviceNamed(name)
	if service == nil || service.Methods().ByName(protoreflect.Name(member)) == nil {
		d.fail(entry.GetMethod(), "there is no such RPC to import")
		return nil
	}
	method := service.Methods().ByName(protoreflect.Name(member))
	m := describe(entry.GetMethod(), method)
	switch {
	case entry.GetUnimplemented() && (entry.GetAuthz() != nil || entry.GetNoSideEffects()):
		d.fail(m.RPC, "an unimplemented RPC has no other declaration")
	case entry.GetUnimplemented():
		m.Disposition = Unimplemented
	case entry.GetAuthz() == nil:
		d.fail(m.RPC, "the import does not declare it")
	case entry.GetAuthz().GetStandard() != nil:
		d.fail(m.RPC, "an import states its requirements")
	default:
		// A resource of the imported package counts too if its fields are guarded.
		resources := slices.Clone(d.roster)
		for _, resource := range d.resourcesOf(service.ParentFile().Package()) {
			operation := operationOf(member, resource)
			if d.resourceIn(d.roster, resource) || operation == "" || !operation.writes() {
				continue
			}
			writer := &Writer{Messages: d.writeFields(resource)}
			if len(writer.guards()) > 0 {
				resources = append(resources, resource)
			}
		}
		d.declare(m, service, method, entry.GetAuthz(), entry.GetNoSideEffects(), resources)
	}
	return m
}

func (d *deriver) resourceIn(list []*Resource, resource *Resource) bool {
	return slices.ContainsFunc(list, func(r *Resource) bool { return r.Message == resource.Message })
}

// checkImports requires a declaration of every RPC of each imported service.
func (d *deriver) checkImports(members []protoreflect.ServiceDescriptor, imports []*authzv1.ImportedMethod) {
	implemented := map[string]bool{}
	for _, entry := range imports {
		name, _, _ := strings.Cut(entry.GetMethod(), "/")
		implemented[name] = true
	}
	for _, member := range members {
		for method := range descriptors(member.Methods()) {
			if method.Output().FullName() == operationMessage {
				implemented["google.longrunning.Operations"] = true
			}
		}
	}
	for name := range implemented {
		service := d.serviceNamed(name)
		if service == nil {
			d.fail(name, "the API implements it, and it is not in the descriptors")
			continue
		}
		for method := range descriptors(service.Methods()) {
			rpc := rpcOf(service, method)
			if !slices.ContainsFunc(imports, func(e *authzv1.ImportedMethod) bool { return e.GetMethod() == rpc }) {
				d.fail(rpc, "the API implements the service and does not declare this RPC")
			}
		}
	}
}

// checkUnguarded refuses a writer whose field guards nothing would enforce.
func (d *deriver) checkUnguarded(m *Method, shape *Shape) {
	if writer := d.writer(m, shape); len(writer.guards()) > 0 {
		d.fail(m.RPC, "it writes guarded fields, so it needs requirements")
	}
}

func (d *deriver) declare(
	m *Method,
	service protoreflect.ServiceDescriptor,
	method protoreflect.MethodDescriptor,
	authz *authzv1.MethodAuthz,
	safe bool,
	resources []*Resource,
) {
	safe = safe || method.Options().(*descriptorpb.MethodOptions).GetIdempotencyLevel() == descriptorpb.MethodOptions_NO_SIDE_EFFECTS
	shape := d.shape(service, method, resources)
	if policy := authz.GetHandlerPolicy(); policy != "" {
		if len(authz.GetRequirements()) > 0 || authz.GetItemFilter() != "" || authz.GetPartialSuccess() != 0 {
			d.fail(m.RPC, "a handler policy stands alone")
		}
		m.Disposition, m.Policy = ByHandlerPolicy, policy
		if safe {
			m.Effect = ReadOnly
		}
		d.checkUnguarded(m, shape)
		return
	}
	m.Disposition = ByRequirements
	var wildcards []string
	if standard := authz.GetStandard(); standard != nil {
		if shape == nil {
			d.fail(m.RPC, "it is not a standard method")
			return
		}
		if len(authz.GetRequirements()) > 0 || authz.GetItemFilter() != "" || authz.GetPartialSuccess() != 0 {
			d.fail(m.RPC, "a standard method declares nothing else")
		}
		wildcards = standard.GetWildcardVariables()
		d.checkStandardWildcards(m, shape, wildcards)
		if !shape.Binding.PerItem {
			shape.Binding.Wildcards = wildcards
		}
		own := d.standardPermission(shape.Operation, shape.Resource)
		m.Requirements = append(d.requirement(own, shape.Binding, ""), d.upsert(m.Input, shape)...)
	} else {
		for _, stated := range authz.GetRequirements() {
			m.Requirements = append(m.Requirements, d.stated(m, stated)...)
		}
		if len(authz.GetRequirements()) == 0 {
			d.fail(m.RPC, "it needs a requirement or a policy")
		}
		if shape != nil {
			shape.Binding.Wildcards = wildcardsOf(m.Requirements, shape.Binding.Target)
		}
		wildcards = wildcardsOf(m.Requirements, Target{Path: "parent", Kind: OnParent})
	}
	if len(m.Requirements) == 0 {
		return // The reason is in d.invalid.
	}
	if m.ClientStreaming || !slices.ContainsFunc(m.Requirements, func(r Requirement) bool { return r.Condition == "" }) {
		d.fail(m.RPC, "a request must exist, and need something whatever it holds")
	}
	m.Shape = shape
	m.Writer = d.writer(m, shape)
	m.Effect = d.effect(m, safe)
	m.Batch = d.batch(m, service, method, authz, wildcards)
	if m.Batch != nil {
		d.checkHoisted(m)
	}
	if filter := authz.GetItemFilter(); filter != "" {
		m.ItemFilter = &Permission{Operation: filter, ResourceType: m.Requirements[0].Permission.ResourceType}
	}
}

// requirement is empty if the permission could not be read.
func (d *deriver) requirement(permission *Permission, binding Binding, condition string) []Requirement {
	if permission == nil {
		return nil
	}
	return []Requirement{{Permission: permission, Binding: binding, Condition: condition}}
}

// permission returns the one with this identity. Two declarations of a key
// must agree on everything (Proposition 3.1).
func (d *deriver) permission(resourceType, operation string, class AccessClass, explicit bool) *Permission {
	plural := "service"
	if resourceType != d.api+"/service" {
		resource := d.resourceType(resourceType)
		if resource == nil || !isPlural(resource.Plural) {
			d.fail(resourceType, "it is not a resource with a plural")
			return nil
		}
		plural = resource.Plural
	}
	key := plural + "." + operation
	if !operationGrammar.MatchString(operation) || class == "" {
		d.fail(key, "a permission needs an operation and an access class")
		return nil
	}
	stated := &Permission{
		Key: key, ResourceType: resourceType, Operation: operation, Class: class, ExplicitGrantOnly: explicit,
	}
	i := slices.IndexFunc(d.permissions, func(p *Permission) bool { return p.Key == key })
	if i < 0 {
		d.permissions = append(d.permissions, stated)
		return stated
	}
	if known := d.permissions[i]; known.ResourceType != resourceType || known.Class != class || known.ExplicitGrantOnly != explicit {
		d.fail(key, "two declarations of the permission differ")
	}
	return d.permissions[i]
}

func (d *deriver) standardPermission(operation Operation, resource *Resource) *Permission {
	verb := operation.singular()
	class := AccessClass(verb)
	if verb == OpGet || verb == OpList {
		class = Read
	}
	return d.permission(resource.Type, strings.ToLower(string(verb)), class, false)
}

func (d *deriver) stated(m *Method, stated *authzv1.Requirement) []Requirement {
	class := AccessClass(stated.GetAccessClass().String())
	if stated.GetAccessClass() == authzv1.Requirement_ACCESS_CLASS_UNSPECIFIED ||
		authzv1.Requirement_AccessClass_name[int32(stated.GetAccessClass())] == "" {
		class = ""
	}
	if condition := stated.GetCondition(); condition != "" {
		field, _ := follow(m.Input, condition)
		if !isFlag(field) || strings.Count(condition, "[]") > 1 || strings.Contains(condition, "[]") && !strings.HasPrefix(stated.GetTargetField(), itemsOf(condition)+"[]") {
			d.fail(m.RPC, "%s is not a boolean field of the request", condition)
		}
	}
	if stated.GetServiceRoot() != nil {
		if stated.GetParentTarget() || len(stated.GetWildcardVariables()) > 0 {
			d.fail(m.RPC, "the service root has no parent and no variables")
		}
		resourceType := cmp.Or(stated.GetResourceType(), d.api+"/service")
		permission := d.permission(resourceType, stated.GetOperation(), class, stated.GetExplicitGrantOnly())
		return d.requirement(permission, Binding{Patterns: []Pattern{{}}}, stated.GetCondition())
	}
	path := stated.GetTargetField()
	if _, given := stated.GetTarget().(*authzv1.Requirement_TargetField); given && path == "" || strings.Count(path, "[]") > 1 {
		d.fail(m.RPC, "%q is not the path of one list at most", path)
	}
	if path == "" {
		path = d.defaultTarget(m.Input)
	}
	field, holder := follow(m.Input, path)
	if !isText(field) && !(field != nil && field.Kind() == protoreflect.StringKind && strings.HasSuffix(path, "[]")) {
		d.fail(m.RPC, "%q is not a field with a name", path)
		return nil
	}
	named := d.referenceOf(field)
	resourceType := cmp.Or(stated.GetResourceType(), named.resource)
	if resourceType == "" {
		if owner := d.resourceMessage(holder.FullName()); owner != nil && owner.NameField == string(field.Name()) {
			resourceType = owner.Type
		}
	}
	resource := d.resourceType(resourceType)
	if resource == nil || named.resource != "" && named.resource != resourceType {
		d.fail(m.RPC, "%q names no resource of the type %q", path, resourceType)
		return nil
	}
	binding := Binding{
		Target:    Target{Path: path, Kind: OnResource},
		Patterns:  resource.Patterns,
		Wildcards: stated.GetWildcardVariables(),
		PerItem:   strings.Contains(path, "[]"),
	}
	switch {
	case stated.GetParentTarget() && named.isParent:
		d.fail(m.RPC, "%q names a parent already", path)
	case stated.GetParentTarget():
		binding.Target.Kind = OnParentOf
	case named.isParent:
		binding.Target.Kind = OnParent
		binding.Patterns = parentsOf(resource.Patterns)
	}
	d.checkWildcards(m, binding, class, resource)
	permission := d.permission(resourceType, stated.GetOperation(), class, stated.GetExplicitGrantOnly())
	return d.requirement(permission, binding, stated.GetCondition())
}

// defaultTarget is the field that a requirement is about if it does not say.
func (d *deriver) defaultTarget(input protoreflect.MessageDescriptor) string {
	for _, name := range []string{"name", "parent"} {
		if fieldOf(input, name) != nil {
			return name
		}
	}
	for field := range descriptors(input.Fields()) {
		if isMessage(field) {
			if resource := d.resourceMessage(field.Message().FullName()); resource != nil {
				return string(field.Name()) + "." + resource.NameField
			}
		}
	}
	return ""
}

// follow returns the field at a path, and the message that declares it.
func follow(input protoreflect.MessageDescriptor, path string) (protoreflect.FieldDescriptor, protoreflect.MessageDescriptor) {
	segments := strings.Split(path, ".")
	for i, segment := range segments {
		name, repeated := strings.CutSuffix(segment, "[]")
		field := fieldOf(input, name)
		if field == nil || field.IsMap() || field.IsList() != repeated {
			break
		}
		if i == len(segments)-1 {
			return field, input
		}
		if field.Message() == nil {
			break
		}
		input = field.Message()
	}
	return nil, input
}

// itemsOf returns the repeated field of a path such as requests[].name.
func itemsOf(path string) string {
	items, _, _ := strings.Cut(path, "[]")
	return items
}

func wildcardsOf(requirements []Requirement, target Target) []string {
	var wildcards []string
	for _, r := range requirements {
		if r.Binding.PerItem || r.Binding.Target != target {
			continue
		}
		for _, variable := range r.Binding.Wildcards {
			if !slices.Contains(wildcards, variable) {
				wildcards = append(wildcards, variable)
			}
		}
	}
	return wildcards
}

func (d *deriver) effect(m *Method, safe bool) Effect {
	has := map[AccessClass]bool{}
	for _, r := range m.Requirements {
		has[r.Permission.Class] = true
	}
	for _, guard := range m.Writer.guards() {
		has[guard.Class] = true
	}
	changes := has[Create] || has[Update] || has[Delete] || has[Execute]
	switch {
	case safe && changes:
		d.fail(m.RPC, "it changes something, so it has side effects")
		return UnknownEffect
	case safe, !changes && !has[Admin]:
		return ReadOnly
	case has[Delete]:
		return Destructive
	default:
		return Mutating
	}
}

// bindKeys collects every name that each permission is checked on.
func (d *deriver) bindKeys(methods []*Method) {
	add := func(permission *Permission, patterns []Pattern) {
		permission.patterns = distinct(slices.Concat(permission.patterns, patterns))
	}
	var used []*Permission
	use := func(permission *Permission) {
		if !slices.Contains(used, permission) {
			used = append(used, permission)
		}
	}
	for _, m := range methods {
		for _, r := range m.Requirements {
			use(r.Permission)
			add(r.Permission, r.Binding.domain())
		}
		for _, guard := range m.Writer.guards() {
			use(guard)
			add(guard, m.Writer.Binding.Patterns)
			// An upsert that creates the resource is checked on the parent.
			if m.Writer.AllowMissing {
				add(guard, parentsOf(m.Writer.Binding.Patterns))
			}
		}
	}
	d.permissions = used
	for _, m := range methods {
		if m.ItemFilter == nil {
			continue
		}
		d.checkFilter(m, used)
	}
}

// referenced returns the API's own resources, and then those that its methods
// refer to.
func (d *deriver) referenced(methods []*Method) []*Resource {
	resources := slices.Clone(d.roster)
	add := func(name string) {
		if resource := d.resourceType(name); resource != nil && !slices.Contains(resources, resource) {
			resources = append(resources, resource)
		}
	}
	for _, m := range methods {
		for _, r := range m.Requirements {
			add(r.Permission.ResourceType)
		}
		if m.Shape != nil {
			add(m.Shape.Resource.Type)
		}
	}
	return resources
}
