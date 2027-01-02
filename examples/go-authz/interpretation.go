package authz

import (
	"slices"

	"google.golang.org/protobuf/reflect/protoreflect"
)

// AccessClass groups operations, so that a role can select all reads, say.
type AccessClass string

const (
	Read    AccessClass = "READ"
	Create  AccessClass = "CREATE"
	Update  AccessClass = "UPDATE"
	Delete  AccessClass = "DELETE"
	Admin   AccessClass = "ADMIN"
	Execute AccessClass = "EXECUTE"
)

// Effect says what calling a method can change.
type Effect string

const (
	ReadOnly      Effect = "READ_ONLY"
	Mutating      Effect = "MUTATING"
	Destructive   Effect = "DESTRUCTIVE"
	UnknownEffect Effect = "UNKNOWN"
)

// Disposition says who decides about the calls of a method.
type Disposition string

const (
	// ByRequirements: the requirements that the descriptors declare.
	ByRequirements Disposition = "REQUIREMENTS"
	// ByHandlerPolicy: a policy that the service registers by name.
	ByHandlerPolicy Disposition = "HANDLER_POLICY"
	// Unimplemented: nobody, because the service does not serve it.
	Unimplemented Disposition = "UNIMPLEMENTED"
	// Undeclared: the service itself, outside this contract.
	Undeclared Disposition = "UNDECLARED"
)

// Permission is an operation on a type of resource.
type Permission struct {
	// Key is its display form, such as books.get.
	Key          string
	ResourceType string
	Operation    string
	Class        AccessClass

	// patterns describe every name that some method checks it on.
	patterns          []Pattern
	ExplicitGrantOnly bool
}

// TargetKind says how a requirement finds the name that it applies to.
type TargetKind uint8

const (
	// OnRoot: always the service root.
	OnRoot TargetKind = iota
	// OnResource: the resource that the field names.
	OnResource
	// OnParent: the parent that the field names.
	OnParent
	// OnParentOf: the parent of the resource that the field names.
	OnParentOf
)

// Target is a field of the request, or the service root. A path such as
// requests[].book.name goes through one repeated field at most.
type Target struct {
	Path string
	Kind TargetKind
}

// Binding connects a permission to names in a request.
type Binding struct {
	Target Target
	// Patterns describe the names that the field can hold.
	Patterns []Pattern
	// Wildcards are the variables that the request can give as "-".
	Wildcards []string
	PerItem   bool
}

// domain returns the patterns of the names that the permission is checked on.
func (b Binding) domain() []Pattern {
	if b.Target.Kind == OnParentOf {
		return parentsOf(b.Patterns)
	}
	return b.Patterns
}

// Requirement is a permission that a method needs.
type Requirement struct {
	Permission *Permission
	// Condition is the boolean field of the request that makes it apply.
	Condition string
	Binding   Binding
}

// Operation is one of the standard methods of AIP-131 to AIP-135 and their
// batch forms.
type Operation string

const (
	OpGet         Operation = "GET"
	OpList        Operation = "LIST"
	OpCreate      Operation = "CREATE"
	OpUpdate      Operation = "UPDATE"
	OpDelete      Operation = "DELETE"
	OpBatchGet    Operation = "BATCH_GET"
	OpBatchCreate Operation = "BATCH_CREATE"
	OpBatchUpdate Operation = "BATCH_UPDATE"
	OpBatchDelete Operation = "BATCH_DELETE"
)

// Shape is the standard method that an RPC is by its name, its request and
// its response, whatever it declares.
type Shape struct {
	Resource  *Resource
	Operation Operation
	// IDField is the field with which a Create chooses an ID.
	IDField string
	Binding Binding
}

// PartialSuccess says when the items of a batch succeed or fail on their own.
type PartialSuccess string

const (
	Never           PartialSuccess = "NEVER"
	Always          PartialSuccess = "ALWAYS"
	RequestSelected PartialSuccess = "REQUEST_SELECTED"
)

// Batch describes the items of a method that has one list of them.
type Batch struct {
	Parent *Binding
	// Items is the repeated field with the items.
	Items string
	// ItemID is the field with which each item chooses an ID.
	ItemID         string
	PartialSuccess PartialSuccess
	// Metadata names the message with failed_requests, if it is declared.
	Metadata string
	// Hoisted are fields of the batch that count for every item too.
	Hoisted []string
}

// WriteField is a field of a resource as a Create or Update writes it.
type WriteField struct {
	Guard *Permission
	Name  string
	// Oneof is the oneof that the field is in, if it is a real one.
	Oneof string
	// Child is the index of the message that the field holds, or -1.
	Child      int
	Collection bool
	Writable   bool
}

// Writer is what a standard Create or Update writes (§4.5).
type Writer struct {
	// Operation is OpCreate or OpUpdate. An Update without a mask replaces the
	// whole resource.
	Operation Operation
	Body      string
	// Messages has the fields of the resource, and then of the messages in it.
	Messages     [][]WriteField
	Binding      Binding
	HasMask      bool
	AllowMissing bool
}

func (w *Writer) guards() []*Permission {
	var guards []*Permission
	if w != nil {
		for _, field := range slices.Concat(w.Messages...) {
			if field.Guard != nil && !slices.Contains(guards, field.Guard) {
				guards = append(guards, field.Guard)
			}
		}
	}
	return guards
}

// Method is an RPC of the API, or one that it imports and serves.
type Method struct {
	Input  protoreflect.MessageDescriptor
	Shape  *Shape
	Batch  *Batch
	Writer *Writer
	// ItemFilter is what every item of a Search must allow.
	ItemFilter *Permission
	// RPC is its full name, such as library.v1.LibraryService/GetBook.
	RPC         string
	Disposition Disposition
	Effect      Effect
	// Policy is the name of the handler policy.
	Policy          string
	Requirements    []Requirement
	ClientStreaming bool
	ServerStreaming bool
}

// addressed returns the target that the method is about (§4.3).
func (m *Method) addressed() (Target, string) {
	if m.Shape != nil {
		return m.Shape.Binding.Target, m.Shape.Resource.Type
	}
	if len(m.Requirements) == 0 {
		return Target{}, ""
	}
	first := m.Requirements[0]
	return first.Binding.Target, first.Permission.ResourceType
}

// primary returns the key that a denial without a certain cause reports.
func (m *Method) primary() string {
	target, resource := m.addressed()
	for _, r := range m.Requirements {
		if r.Condition == "" && r.Binding.Target == target && r.Permission.ResourceType == resource {
			return r.Permission.Key
		}
	}
	if len(m.Requirements) == 0 {
		return ""
	}
	return m.Requirements[0].Permission.Key
}

// Resource is a type of resource that the API declares or refers to.
type Resource struct {
	Type      string
	Plural    string
	NameField string
	// Message is the message of the resource, if the descriptors have it.
	Message  protoreflect.FullName
	Patterns []Pattern
}

// Interpretation is what the descriptors of an API declare (§4.2).
type Interpretation struct {
	// Service is the protobuf service that it was asked for.
	Service string
	// API is the name that clients ask permissions of, such as library.example.
	API         string
	ETag        string
	Resources   []*Resource
	Permissions []*Permission
	Methods     []*Method

	byKey       map[string]*Permission
	byRPC       map[string]*Method
	descriptors []byte
	manifest    []byte
}

// Method returns the RPC with this full name, or nil.
func (in *Interpretation) Method(rpc string) *Method { return in.byRPC[rpc] }

// Permission returns the permission with this key, or nil.
func (in *Interpretation) Permission(key string) *Permission { return in.byKey[key] }

// Descriptors returns the descriptor set that was interpreted, for clients that
// interpret it themselves. Its HTTP ETag is the ETag of the interpretation.
func (in *Interpretation) Descriptors() []byte { return in.descriptors }

// Manifest returns the interpretation as JSON for the service's own browser
// application. Its HTTP ETag is the ETag of the interpretation.
func (in *Interpretation) Manifest() []byte { return in.manifest }

func (in *Interpretation) resource(resourceType string) *Resource {
	i := slices.IndexFunc(in.Resources, func(r *Resource) bool { return r.Type == resourceType })
	if i < 0 {
		return nil
	}
	return in.Resources[i]
}

// declares reports whether the API has resources with names like this one. The
// parent of a resource need not be one.
func (in *Interpretation) declares(name Name) bool {
	return slices.ContainsFunc(in.Resources, func(r *Resource) bool { return anyMatches(r.Patterns, name) })
}

// isResource reports whether name is a resource, or the parent of one that
// the API does not declare.
func (in *Interpretation) isResource(name Name) bool {
	return name != Root && in.startsName(name, func(p Pattern, depth int) bool {
		return depth == len(p.atoms) || !p.atoms[depth].id
	})
}

// isCollection reports whether name is one, such as branches/north/shelves.
func (in *Interpretation) isCollection(name Name) bool {
	return len(name.Segments())%2 == 1 && in.startsName(name, func(p Pattern, depth int) bool {
		return depth < len(p.atoms) && p.atoms[depth].id
	})
}

func (in *Interpretation) startsName(name Name, goesOn func(Pattern, int) bool) bool {
	depth := len(name.Segments())
	return slices.ContainsFunc(in.Resources, func(r *Resource) bool {
		return slices.ContainsFunc(r.Patterns, func(p Pattern) bool {
			return p.Reaches(name) && goesOn(p, depth)
		})
	})
}
