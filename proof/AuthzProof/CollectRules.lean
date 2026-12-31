module
public import AuthzProof.OptionReads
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

end AuthzProof.SchemaRules
