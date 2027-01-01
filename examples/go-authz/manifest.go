package authz

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"slices"
	"strings"

	"google.golang.org/protobuf/reflect/protoreflect"
)

// These types are the JSON form of an interpretation (§4.2), which the browser
// application of the service reads in place of its descriptors.
type (
	manifestDoc struct {
		DescriptorETag    string             `json:"descriptorEtag"`
		Service           string             `json:"service"`
		APIService        string             `json:"apiService,omitempty"`
		EnabledExtensions []string           `json:"enabledExtensions"`
		Resources         []manifestResource `json:"resources"`
		Keys              []manifestKey      `json:"keys"`
		Methods           []manifestMethod   `json:"methods"`
		Messages          []manifestMessage  `json:"messages"`
		Enums             []manifestEnum     `json:"enums"`
		AnyTypes          []string           `json:"anyTypes,omitempty"`
		SchemaVersion     int                `json:"schemaVersion"`
	}
	manifestResource struct {
		Type     string   `json:"type"`
		Plural   string   `json:"plural"`
		Patterns []string `json:"patterns"`
	}
	manifestKey struct {
		Key               string      `json:"key"`
		ResourceType      string      `json:"resourceType"`
		Operation         string      `json:"operation"`
		AccessClass       AccessClass `json:"accessClass"`
		Patterns          []string    `json:"patterns"`
		ExplicitGrantOnly bool        `json:"explicitGrantOnly"`
	}
	manifestMethod struct {
		Address         *manifestAddress      `json:"address,omitempty"`
		Batch           *manifestBatch        `json:"batch,omitempty"`
		Writer          *manifestWriter       `json:"writer,omitempty"`
		RPC             string                `json:"rpc"`
		Input           string                `json:"input"`
		Disposition     Disposition           `json:"disposition"`
		Effect          Effect                `json:"effect"`
		HandlerPolicy   string                `json:"handlerPolicy,omitempty"`
		ItemFilter      string                `json:"itemFilter,omitempty"`
		Requirements    []manifestRequirement `json:"requirements"`
		ServerStreaming bool                  `json:"serverStreaming"`
	}
	manifestTarget struct {
		Resource    string `json:"resource,omitempty"`
		Parent      string `json:"parent,omitempty"`
		ParentOf    string `json:"parentOf,omitempty"`
		ServiceRoot bool   `json:"serviceRoot,omitempty"`
	}
	manifestBinding struct {
		Target            manifestTarget `json:"target"`
		Patterns          []string       `json:"patterns"`
		WildcardVariables []string       `json:"wildcardVariables"`
		PerItem           bool           `json:"perItem"`
	}
	manifestRequirement struct {
		Key       string          `json:"key"`
		Condition string          `json:"condition,omitempty"`
		Binding   manifestBinding `json:"binding"`
	}
	manifestAddress struct {
		Operation    Operation       `json:"operation"`
		ResourceType string          `json:"resourceType"`
		IDField      string          `json:"idField,omitempty"`
		Binding      manifestBinding `json:"binding"`
	}
	manifestBatch struct {
		Parent         *manifestBinding `json:"parent,omitempty"`
		Items          string           `json:"items"`
		ItemID         string           `json:"itemId,omitempty"`
		PartialSuccess PartialSuccess   `json:"partialSuccess"`
		HoistedFields  []string         `json:"hoistedFields"`
	}
	manifestWriter struct {
		Operation    string                 `json:"operation"`
		Body         string                 `json:"body"`
		Messages     [][]manifestWriteField `json:"messages"`
		Binding      manifestBinding        `json:"binding"`
		AllowMissing bool                   `json:"allowMissing"`
	}
	manifestWriteField struct {
		Child      *int   `json:"child,omitempty"`
		Name       string `json:"name"`
		Oneof      string `json:"oneof,omitempty"`
		Guard      string `json:"guard,omitempty"`
		Collection bool   `json:"collection"`
		Writable   bool   `json:"writable"`
	}
	manifestMessage struct {
		Name     string          `json:"name"`
		Fields   []manifestField `json:"fields"`
		MapEntry bool            `json:"mapEntry"`
	}
	manifestField struct {
		Name     string `json:"name"`
		JSONName string `json:"jsonName"`
		Kind     string `json:"kind"`
		Type     string `json:"type,omitempty"`
		Oneof    string `json:"oneof,omitempty"`
		Repeated bool   `json:"repeated"`
		Explicit bool   `json:"explicit"`
	}
	manifestEnum struct {
		Name   string              `json:"name"`
		Values []manifestEnumValue `json:"values"`
		Closed bool                `json:"closed"`
	}
	manifestEnumValue struct {
		Name   string `json:"name"`
		Number int32  `json:"number"`
	}
)

// publish writes the manifest. The tag of the interpretation is a digest of
// it, so anything that clients read out of it changes the tag.
func (in *Interpretation) publish(declared []protoreflect.MessageDescriptor) error {
	doc := manifestDoc{
		SchemaVersion:     1,
		Service:           in.Service,
		APIService:        in.API,
		EnabledExtensions: []string{},
		Resources:         []manifestResource{},
		Keys:              []manifestKey{},
		Methods:           []manifestMethod{},
		Messages:          []manifestMessage{},
		Enums:             []manifestEnum{},
	}
	for _, r := range in.Resources {
		doc.Resources = append(doc.Resources, manifestResource{r.Type, r.Plural, spell(r.Patterns)})
	}
	for _, p := range in.Permissions {
		doc.Keys = append(doc.Keys, manifestKey{
			Key: p.Key, ResourceType: p.ResourceType, Operation: p.Operation, AccessClass: p.Class,
			ExplicitGrantOnly: p.ExplicitGrantOnly, Patterns: spell(p.patterns),
		})
	}
	for _, m := range in.Methods {
		if len(m.Writer.guards()) > 0 {
			doc.EnabledExtensions = []string{"FIELD_GUARDS"}
		}
		doc.Methods = append(doc.Methods, m.document())
	}
	doc.reach(in.Methods, declared)
	untagged, err := json.Marshal(doc)
	if err != nil {
		return err
	}
	digest := sha256.Sum256(untagged)
	in.ETag = `"` + hex.EncodeToString(digest[:]) + `"`
	doc.DescriptorETag = in.ETag
	in.manifest, err = json.Marshal(doc)
	return err
}

// reach lists every type that a request can hold.
func (doc *manifestDoc) reach(methods []*Method, declared []protoreflect.MessageDescriptor) {
	var reached []protoreflect.Descriptor
	add := func(d protoreflect.Descriptor) {
		if !slices.ContainsFunc(reached, func(r protoreflect.Descriptor) bool { return r.FullName() == d.FullName() }) {
			reached = append(reached, d)
		}
	}
	for _, m := range methods {
		add(m.Input)
	}
	// The loop also visits what it appends.
	for i := 0; i < len(reached); i++ {
		switch d := reached[i].(type) {
		case protoreflect.EnumDescriptor:
			enum := manifestEnum{Name: string(d.FullName()), Closed: d.IsClosed()}
			for value := range descriptors(d.Values()) {
				enum.Values = append(enum.Values, manifestEnumValue{string(value.Name()), int32(value.Number())})
			}
			doc.Enums = append(doc.Enums, enum)
		case protoreflect.MessageDescriptor:
			message := manifestMessage{Name: string(d.FullName()), MapEntry: d.IsMapEntry(), Fields: []manifestField{}}
			for field := range descriptors(d.Fields()) {
				f := manifestField{
					Name:     string(field.Name()),
					JSONName: field.JSONName(),
					Kind:     kindOf(field),
					Oneof:    realOneof(field),
					Repeated: field.IsList() || field.IsMap(),
					Explicit: field.HasPresence(),
				}
				if held := field.Message(); held != nil {
					f.Type = string(held.FullName())
					add(held)
				} else if held := field.Enum(); held != nil {
					f.Type = string(held.FullName())
					add(held)
				}
				message.Fields = append(message.Fields, f)
			}
			doc.Messages = append(doc.Messages, message)
			if d.FullName() == "google.protobuf.Any" {
				for _, m := range declared {
					doc.AnyTypes = append(doc.AnyTypes, string(m.FullName()))
				}
				slices.Sort(doc.AnyTypes)
			}
		}
	}
}

// kindOf returns the type that the descriptor states. An edition can choose the
// wire format of a group for a message, which is a message all the same.
func kindOf(field protoreflect.FieldDescriptor) string {
	kind := field.Kind()
	if kind == protoreflect.GroupKind && field.ParentFile().Syntax() == protoreflect.Editions {
		kind = protoreflect.MessageKind
	}
	return strings.ToUpper(kind.String())
}

func (m *Method) document() manifestMethod {
	doc := manifestMethod{
		RPC:             m.RPC,
		Input:           string(m.Input.FullName()),
		Disposition:     m.Disposition,
		Effect:          m.Effect,
		HandlerPolicy:   m.Policy,
		ServerStreaming: m.ServerStreaming,
		Requirements:    []manifestRequirement{},
	}
	if m.ItemFilter != nil {
		doc.ItemFilter = m.ItemFilter.Key
	}
	for _, r := range m.Requirements {
		doc.Requirements = append(doc.Requirements, manifestRequirement{r.Permission.Key, r.Condition, r.Binding.document()})
	}
	if s := m.Shape; s != nil {
		doc.Address = &manifestAddress{Operation: s.Operation, ResourceType: s.Resource.Type, IDField: s.IDField, Binding: s.Binding.document()}
	}
	if b := m.Batch; b != nil {
		doc.Batch = &manifestBatch{Items: b.Items, ItemID: b.ItemID, PartialSuccess: b.PartialSuccess, HoistedFields: present(b.Hoisted)}
		if b.Parent != nil {
			parent := b.Parent.document()
			doc.Batch.Parent = &parent
		}
	}
	if w := m.Writer; w != nil {
		doc.Writer = w.document()
	}
	return doc
}

func (w *Writer) document() *manifestWriter {
	doc := &manifestWriter{
		Operation: string(w.Operation), Body: w.Body, AllowMissing: w.AllowMissing, Binding: w.Binding.document(),
	}
	if w.Operation == OpUpdate && !w.HasMask {
		doc.Operation = "REPLACE"
	}
	for _, message := range w.Messages {
		fields := []manifestWriteField{}
		for _, field := range message {
			f := manifestWriteField{Name: field.Name, Oneof: field.Oneof, Collection: field.Collection, Writable: field.Writable}
			if field.Child >= 0 {
				f.Child = &field.Child
			}
			if field.Guard != nil {
				f.Guard = field.Guard.Key
			}
			fields = append(fields, f)
		}
		doc.Messages = append(doc.Messages, fields)
	}
	return doc
}

func (b Binding) document() manifestBinding {
	doc := manifestBinding{Patterns: spell(b.Patterns), PerItem: b.PerItem, WildcardVariables: present(b.Wildcards)}
	switch b.Target.Kind {
	case OnRoot:
		doc.Target.ServiceRoot = true
	case OnResource:
		doc.Target.Resource = b.Target.Path
	case OnParent:
		doc.Target.Parent = b.Target.Path
	case OnParentOf:
		doc.Target.ParentOf = b.Target.Path
	}
	return doc
}

func spell(patterns []Pattern) []string {
	texts := make([]string, len(patterns))
	for i, p := range patterns {
		texts[i] = p.String()
	}
	return texts
}

// present writes a list without members as [], and not as null.
func present(texts []string) []string {
	if texts == nil {
		return []string{}
	}
	return texts
}
