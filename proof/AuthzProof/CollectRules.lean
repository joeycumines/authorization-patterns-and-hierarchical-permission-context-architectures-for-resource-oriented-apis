module
public import AuthzProof.PatternRules
public import AuthzProof.ImportedSymbol
public import AuthzProof.AnnotationFields

/-! What a schema says of a service, and which resources its declarations can name (§4.2). -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.SchemaRules
open Gives

abbrev ServiceOptions := descriptor.register.ServiceOptions
abbrev ImportedEntry := descriptor.register.ImportedEntry
abbrev Message := descriptor.schema.Message
abbrev Service := descriptor.schema.Service

/-- The bytes of an ASCII word. -/
def ascii (s : String) : List Std.U8 := s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- The file with this index. -/
def Within (s : Schema) (file : Std.Usize) (K : descriptor.schema.File → Ans β → Prop) (o : Ans β) : Prop :=
  ∃ f, s.files.val[file.val]? = some f ∧ K f o

/-! ## Service options -/

/-- One entry of `ServiceAuthz.imported`: either a declaration, or `unimplemented` and nothing else. -/
def ImportedDecl (es : Vec ImportedEntry) (r : Record) : Ans (Vec ImportedEntry) → Prop :=
  Then (ClosedFields .ImportedMethod r) fun _ =>
  Then (Record.StringMeaning r (tag 1)) fun method =>
  Then (DescriptorFrames.RecordOption.Meaning r (tag 2)) fun authz =>
  Pick (method.bytes.val = [] ∨ num r (tag 4) ≠ 0 ∧ (authz ≠ none ∨ num r (tag 3) ≠ 0)) (Refuse .InvalidReference) <|
  Pick (num r (tag 4) = 0 ∧ authz = none) (Refuse .AmbiguousDeclaration) <|
  Then (CatalogInterpret.SplitMeaning method) fun _ =>
  Pick (∃ e ∈ es.val, e.method = method) (Refuse .DuplicateOption) <|
  Adds es { method, authz, no_side_effects := decide (num r (tag 3) ≠ 0), unimplemented := decide (num r (tag 4) ≠ 0) } Ok

def ServiceDeclares (s : Schema) (service : Service) : Ans ServiceOptions → Prop :=
  Within s service.file fun f =>
  Named s.extension_package pb%"ServiceAuthz" fun payload =>
  Then (Annotation s f service.options (ascii "google.protobuf.ServiceOptions") s.tags.service payload.bytes.val) fun
    | none => Ok { api := Str.ofBytes [], required := false, imported := alloc.vec.Vec.new _ }
    | some v =>
      Then (ClosedFields .Service v) fun _ =>
      Then (Kids v (tag 3)) fun entries =>
      Goes ImportedDecl (fun es => Then (Record.StringMeaning v (tag 1)) fun api => Ok { api, required := decide (num v (tag 2) ≠ 0), imported := es })
        (alloc.vec.Vec.new _) entries.val

/-! ## Resources -/

/-- The `google.api.resource` option of a message. -/
def ResourceOption (s : Schema) (m : Message) (f : descriptor.schema.File) : Ans (Option Record) → Prop :=
  Annotation s f m.options (ascii "google.protobuf.MessageOptions") (tag 1053) (ascii "google.api.ResourceDescriptor")

/-- The resource name must be a singular string at the indicated field. -/
def StringFieldMeaning (m : Message) (t : Str) (a : Ans descriptor.schema.Column) : Prop :=
  ∃ c, Scan.Lookup (fun f => f.name.bytes.val = t.bytes.val) m.fields.val c ∧
    match c with
    | none => Refuse .InvalidMethodShape a
    | some field => Pick (field.kind = Kind 9 ∧ field.repeated = false)
        (Ok field) (Refuse .InvalidMethodShape) a

/-- The service's own resources: those on messages of its package. -/
def LocalResource (s : Schema) (package : Str) (rs : Vec Resource) (m : Message) : Ans (Vec Resource) → Prop :=
  Within s m.file fun f =>
  Pick (f.package = package)
    (Then (ResourceOption s m f) fun
      | none => Ok rs
      | some v =>
        Pick (rs.val.length = 2048) (Refuse .TooManyResources) <|
        Then (ResourceDecl m.name v true) fun r =>
        Then (StringFieldMeaning m r.name_field) fun _ =>
        Then (DistinctFrom r rs.val) fun _ =>
        Adds rs r Ok)
    (Ok rs)

def LocalResources (s : Schema) (package : Str) : Ans (Vec Resource) → Prop := Goes (LocalResource s package) Ok (alloc.vec.Vec.new _) s.messages.val

/-- A resource is taken up if it can be read and its type is new. One that cannot be read is left out. -/
def Offer (message : Str) (rs : Vec Resource) (v : Record) (o : Ans (Vec Resource)) : Prop :=
  ∃ a, ResourceDecl message v false a ∧ match a with
    | .Err _ => Ok rs o
    | .Ok r => Pick (∃ q ∈ rs.val, q.resource_type = r.resource_type) (Ok rs) (Adds rs r Ok) o

def MessageResource (s : Schema) (rs : Vec Resource) (m : Message) : Ans (Vec Resource) → Prop :=
  Within s m.file fun f => Then (ResourceOption s m f) fun
    | none => Ok rs
    | some v => Offer m.name rs v

/-- The extension behind `google.api.resource_definition`. -/
def DefinesResources (s : Schema) (f : descriptor.schema.File) (e : descriptor.schema.Extension) : Prop :=
  Describes e (tag 1053) pb%"google.protobuf.FileOptions" pb%"google.api.ResourceDescriptor" true ∧
  ∃ g, s.files.val[e.file.val]? = some g ∧ Visible s.files.val f true g.name

/-- The resources a file defines by option, if it can see the extension. -/
def FileDefinitions (s : Schema) (f : descriptor.schema.File) : Ans (Vec Record) → Prop :=
  Pick (∃ e ∈ s.extensions.val, DefinesResources s f e) (Kids f.options (tag 1053)) (Ok (alloc.vec.Vec.new _))

def FileResource (s : Schema) (rs : Vec Resource) (f : descriptor.schema.File) : Ans (Vec Resource) → Prop :=
  Then (FileDefinitions s f) fun defs => Goes (Offer (Str.ofBytes [])) Ok rs defs.val

/-- Every resource a requirement can name: the service's own, then those on messages, then those files define. -/
def AvailableResources (s : Schema) (own : Vec Resource) : Ans (Vec Resource) → Prop :=
  Then (Goes (MessageResource s) Ok own s.messages.val) fun rs => Goes (FileResource s) Ok rs s.files.val

end AuthzProof.SchemaRules
