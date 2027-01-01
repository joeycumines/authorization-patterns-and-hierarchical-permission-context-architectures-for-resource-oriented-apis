package authz

import (
	"regexp"
	"slices"
	"strings"

	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"

	"example.com/authz/authzv1"
)

// The checks in this file are those of §4.2 and §4.5 that do not derive
// anything: declarations that contradict each other, or that would leave a
// permission or a guard without effect.

var (
	apiGrammar       = regexp.MustCompile(`^[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?(\.[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?)*$`)
	nounGrammar      = regexp.MustCompile(`^[A-Z][a-zA-Z0-9]*$`)
	operationGrammar = regexp.MustCompile(`^[a-z][A-Za-z0-9]*$`)
)

func isAPI(name string) bool { return len(name) <= 253 && apiGrammar.MatchString(name) }

func isType(name string) bool {
	api, noun, _ := strings.Cut(name, "/")
	return isAPI(api) && nounGrammar.MatchString(noun)
}

func isPlural(name string) bool { return operationGrammar.MatchString(name) && name != "service" }

// checkAPI requires a name for every API that has something to ask about.
func (d *deriver) checkAPI(service string, methods []*Method) {
	if d.api != "" {
		if !isAPI(d.api) {
			d.fail(service, "%q is not the name of an API", d.api)
		}
		return
	}
	handled := false
	for _, m := range methods {
		handled = handled || m.Disposition == ByHandlerPolicy
		if m.Disposition != ByHandlerPolicy && m.Disposition != Unimplemented {
			d.fail(service, "it has no API name, or resources of several APIs")
			return
		}
	}
	if !handled || len(d.roster) > 0 {
		d.fail(service, "it has no API name, or resources of several APIs")
	}
}

// checkStatedAPI refuses an option that contradicts the types of the package.
func (d *deriver) checkStatedAPI(service protoreflect.ServiceDescriptor, stated string) {
	if derived := d.derivedAPI(service); stated != "" && derived != "" && stated != derived {
		d.fail(service.FullName(), "it states the API %s, and its resources are of %s", stated, derived)
	}
}

// collectImports merges what the services of an API say of the RPCs that they
// implement for others.
func (d *deriver) collectImports(members []protoreflect.ServiceDescriptor) []*authzv1.ImportedMethod {
	var imports []*authzv1.ImportedMethod
	for _, member := range members {
		var own []string
		for _, entry := range d.serviceAuthz(member).GetImportedMethods() {
			if slices.Contains(own, entry.GetMethod()) {
				d.fail(entry.GetMethod(), "%s imports it twice", member.FullName())
			}
			own = append(own, entry.GetMethod())
			name, _, _ := strings.Cut(entry.GetMethod(), "/")
			if slices.ContainsFunc(members, func(m protoreflect.ServiceDescriptor) bool { return string(m.FullName()) == name }) {
				d.fail(entry.GetMethod(), "the API defines it, so it cannot import it")
			}
			i := slices.IndexFunc(imports, func(e *authzv1.ImportedMethod) bool { return e.GetMethod() == entry.GetMethod() })
			switch {
			case i < 0:
				imports = append(imports, entry)
			case !proto.Equal(imports[i], entry):
				d.fail(entry.GetMethod(), "two services of the API import it in different ways")
			}
		}
	}
	return imports
}

// checkResources requires that a name has one type, and a key one meaning.
func (d *deriver) checkResources(resources []*Resource) {
	for i, r := range resources {
		if !isPlural(r.Plural) {
			d.fail(r.Type, "%q is not a plural", r.Plural)
		}
		for j, p := range r.Patterns {
			if slices.ContainsFunc(r.Patterns[:j], p.conflicts) {
				d.fail(r.Type, "%q and another pattern share a name", p)
			}
		}
		for _, other := range resources[:i] {
			if other.Plural == r.Plural {
				d.fail(r.Type, "%s has the same plural", other.Type)
			}
			for _, p := range r.Patterns {
				if slices.ContainsFunc(other.Patterns, p.conflicts) {
					d.fail(r.Type, "%q shares a name with %s", p, other.Type)
				}
			}
		}
		if slices.Contains(d.roster, r) {
			continue
		}
		for _, other := range d.candidates {
			if other.Type == r.Type && (!slices.Equal(spell(other.Patterns), spell(r.Patterns)) || other.Plural != "" && other.Plural != r.Plural) {
				d.fail(r.Type, "two definitions of the resource differ")
			}
		}
	}
}

// conflicts reports whether one name could be of both patterns, or a
// singleton of one and a collection of the other.
func (p Pattern) conflicts(other Pattern) bool {
	shared := min(len(p.atoms), len(other.atoms))
	return (len(p.atoms) == len(other.atoms) || shared%2 == 1) && p.touches(other)
}

func (d *deriver) checkStandardWildcards(m *Method, shape *Shape, wildcards []string) {
	if len(wildcards) == 0 {
		return
	}
	binding := shape.Binding
	binding.Wildcards = wildcards
	class := Read
	if binding.PerItem {
		// They are about the parent of the batch, and not about its items.
		binding.PerItem = false
		if fieldOf(m.Input, "parent") == nil {
			d.fail(m.RPC, "it has no parent that can be a wildcard")
		}
	} else if shape.Operation != OpGet && shape.Operation != OpList {
		class = ""
	}
	d.checkWildcards(m, binding, class, shape.Resource)
}

func (d *deriver) checkWildcards(m *Method, binding Binding, class AccessClass, resource *Resource) {
	if len(binding.Wildcards) == 0 {
		return
	}
	if class != Read || binding.PerItem || binding.Target.Kind == OnParentOf || binding.Target.Kind == OnRoot {
		d.fail(m.RPC, "only the one target of a read can be a wildcard")
	}
	for _, variable := range binding.Wildcards {
		known := slices.ContainsFunc(resource.Patterns, func(p Pattern) bool {
			return slices.Contains(p.parent().atoms, atom{text: variable, id: true})
		})
		if !known {
			d.fail(m.RPC, "%q is not a variable of a parent", variable)
		}
	}
}

// checkFilter requires that a Search can ask for the permission of its items.
func (d *deriver) checkFilter(m *Method, used []*Permission) {
	i := slices.IndexFunc(used, func(p *Permission) bool {
		return p.ResourceType == m.ItemFilter.ResourceType && p.Operation == m.ItemFilter.Operation
	})
	if i < 0 || used[i].Class != Read {
		d.fail(m.RPC, "%q is not a permission to read an item", m.ItemFilter.Operation)
		return
	}
	m.ItemFilter = used[i]
	_, name, _ := strings.Cut(m.RPC, "/")
	for _, r := range d.known {
		if operationOf(name, r) != "" {
			d.fail(m.RPC, "a standard method returns the same items to everyone")
		}
		if r.Type != used[i].ResourceType {
			continue
		}
		for _, p := range r.Patterns {
			if !anyOverlaps(used[i].patterns, p) {
				d.fail(m.RPC, "%s is not checked on items such as %s", used[i].Key, p)
			}
		}
	}
	perItem := slices.ContainsFunc(m.Requirements, func(r Requirement) bool { return r.Binding.PerItem })
	if first := m.Requirements[0].Binding.Target.Kind; perItem || first == OnResource {
		d.fail(m.RPC, "it must search a parent or the service")
	}
}

// checkHoisted requires that a field that a batch and its items share means
// the same in both.
func (d *deriver) checkHoisted(m *Method) {
	items := fieldOf(m.Input, m.Batch.Items)
	if !isMessageList(items) {
		return
	}
	check := func(name string) {
		above, below := fieldOf(m.Input, name), fieldOf(items.Message(), name)
		if above == nil || name == "parent" {
			return
		}
		if below == nil || !sameType(above, below) || d.referenceOf(above) != d.referenceOf(below) {
			d.fail(m.RPC, "%s differs between the batch and its items", name)
		}
	}
	if m.Shape != nil && m.Shape.Operation == OpBatchUpdate {
		check("update_mask")
		check("allow_missing")
	}
	for _, r := range m.Requirements {
		for _, path := range []string{r.Binding.Target.Path, r.Condition} {
			if _, rest, perItem := strings.Cut(path, "[]."); perItem {
				name, _, _ := strings.Cut(rest, ".")
				if slices.Contains(m.Batch.Hoisted, strings.TrimSuffix(name, "[]")) {
					check(strings.TrimSuffix(name, "[]"))
				}
			}
		}
	}
}

func sameType(a, b protoreflect.FieldDescriptor) bool {
	if a.Kind() != b.Kind() || a.Cardinality() == protoreflect.Repeated != (b.Cardinality() == protoreflect.Repeated) {
		return false
	}
	switch {
	case a.Message() != nil:
		return a.Message().FullName() == b.Message().FullName()
	case a.Enum() != nil:
		return a.Enum().FullName() == b.Enum().FullName()
	}
	return true
}

// checkGuards requires that something enforces every field guard, whatever
// resource it is on.
func (d *deriver) checkGuards() {
	if d.field == 0 {
		return
	}
	var writable []protoreflect.MessageDescriptor
	for _, message := range d.messages {
		if proto.HasExtension(message.Options(), annotations.E_Resource) {
			writable = append(writable, message)
		}
	}
	writable = d.reachable(writable)
	for _, message := range d.messages {
		resource := d.resourceOf(message)
		for field := range descriptors(message.Fields()) {
			authz, guarded, err := option(field.Options(), d.field, &authzv1.FieldAuthz{})
			if !guarded {
				continue
			}
			if class := authz.GetAccessClass(); err != nil || class != authzv1.FieldAuthz_UPDATE && class != authzv1.FieldAuthz_ADMIN ||
				!operationGrammar.MatchString(authz.GetOperation()) {
				d.fail(field.FullName(), "a guard needs an operation and an access class")
			}
			var inside []protoreflect.MessageDescriptor
			for inner := range descriptors(message.Fields()) {
				if held := heldBy(inner); held != nil {
					inside = append(inside, held)
				}
			}
			switch {
			case isServerSet(field) || resource != nil && resource.NameField == string(field.Name()) || !slices.Contains(writable, message):
				d.fail(field.FullName(), "it is guarded, and nobody writes it")
			case slices.Contains(d.reachable(inside), message):
				d.fail(field.FullName(), "it is guarded in a message that can hold itself")
			}
		}
	}
}

// reachable returns these messages and all that a request can write in them.
func (d *deriver) reachable(messages []protoreflect.MessageDescriptor) []protoreflect.MessageDescriptor {
	reached := slices.Clone(messages)
	for i := 0; i < len(reached); i++ {
		for field := range descriptors(reached[i].Fields()) {
			if held := heldBy(field); held != nil && !isServerSet(field) && !slices.Contains(reached, held) {
				reached = append(reached, held)
			}
		}
	}
	return reached
}

func isServerSet(field protoreflect.FieldDescriptor) bool {
	return behaves(field, annotations.FieldBehavior_OUTPUT_ONLY, annotations.FieldBehavior_IDENTIFIER)
}
