module
public import AuthzProof.Gives
public import AuthzProof.MetamodelNames
public import AuthzProof.SchemaDecodeColumnExact

/-! What schema a descriptor set declares, and why one is refused (§4.2).

The first thing wrong, in the order given here, is what registration reports. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified InheritMeaning FileMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal SyntheticMeaning)
open AuthzProof.MetamodelNames (CheckMetamodelNamesMeaning)

namespace AuthzProof.SchemaRules
open Gives

abbrev Record := descriptor.record.Record
abbrev Schema := descriptor.schema.Schema
abbrev Features := descriptor.schema.fields.Features
abbrev Declaration := descriptor.schema.fields.Declaration
abbrev Vec := alloc.vec.Vec

abbrev tag (n : Nat) (h : n < UScalarTy.U32.size := by decide) : Std.U32 := ⟨n, h⟩

/-! ## Words for rules -/

def Ok (a : α) (o : Ans α) : Prop := o = .Ok a
def Refuse (e : descriptor.RegistrationError) (o : Ans α) : Prop := o = .Err e

/-- With `x` added at the end. -/
def Adds (v : Vec α) (x : α) (K : Vec α → β → Prop) (o : β) : Prop := ∃ w : Vec α, w.val = v.val ++ [x] ∧ K w o

/-- With the full name of `n` declared inside `parent`. -/
def Named (parent n : Str) (K : Str → Ans β → Prop) (o : Ans β) : Prop := ∃ full, Qualified parent n full ∧ K full o

/-- The messages that field `n` of a record holds, all well formed. -/
abbrev Kids (r : Record) (n : Std.U32) : Ans (Vec Record) → Prop := DescriptorFrames.RecordMessages.Meaning r n

/-- Field `n` of a record, as one message: several occurrences merge. -/
abbrev Merged (r : Record) (n : Std.U32) : Ans Record → Prop := DescriptorFrames.RecordMerged.Meaning r n

/-- The name a declaration gives itself. -/
abbrev Local (r : Record) : Ans Str → Prop := Symbol.LocalMeaning r

/-- The type a field of a declaration refers to. -/
abbrev TypeName (r : Record) (n : Std.U32) : Ans Str → Prop := Symbol.TypeMeaning r n

/-- A record holds a message or string in field `n`. -/
def Has (r : Record) (n : Std.U32) : Prop := ∃ f ∈ r.fields.val, Record.Payload f n

/-! ## Enums -/

/-- A value has a number and a name. -/
def EnumValue (vs : Vec (Str × Std.I32)) (d : Record) : Ans (Vec (Str × Std.I32)) → Prop :=
  match integerVal d (tag 2) with
  | none => Refuse .InvalidField
  | some n => Then (Local d) fun name => Adds vs (name, UScalar.hcast .I32 n) Ok

/-- An enum has at least one value. -/
def EnumValues (d : Record) : Ans (Vec (Str × Std.I32)) → Prop :=
  Then (Kids d (tag 2)) fun ds =>
    Goes EnumValue (fun vs => Pick (vs.val = []) (Refuse .InvalidField) (Ok vs)) (alloc.vec.Vec.new _) ds.val

def EnumDecl (parent : Str) (base : Features) (s : Schema) (d : Record) : Ans Schema → Prop :=
  Then (Local d) fun n => Named parent n fun name =>
  Then (Merged d (tag 3)) fun options =>
  Then (InheritMeaning base options (tag 7)) fun features =>
  Then (EnumValues d) fun values =>
  Adds s.enums { «name» := name, values, closed := features.closed } fun v => Ok { s with enums := v }

/-- The enums that field `n` of a file or message declares. -/
def Enums (parent : Str) (base : Features) (r : Record) (n : Std.U32) (s : Schema) : Ans Schema → Prop :=
  Then (Kids r n) fun ds => Goes (EnumDecl parent base) Ok s ds.val

/-! ## Services -/

def MethodDecl (s : Vec descriptor.schema.Rpc × Vec Str) (d : Record) :
    Ans (Vec descriptor.schema.Rpc × Vec Str) → Prop :=
  Then (Local d) fun name =>
  Pick (name ∈ s.2.val) (Refuse .DuplicateSymbol) <|
  Adds s.2 name fun names =>
  Then (TypeName d (tag 2)) fun input =>
  Then (TypeName d (tag 3)) fun output =>
  Then (Merged d (tag 4)) fun options =>
  Adds s.1 { «name» := name, input, output, client_streaming := numberVal d (tag 5) != ⟨0, by decide⟩,
             server_streaming := numberVal d (tag 6) != ⟨0, by decide⟩, options } fun methods => Ok (methods, names)

/-- The methods a service declares, each named once. -/
def Methods (d : Record) : Ans (Vec descriptor.schema.Rpc) → Prop :=
  Then (Kids d (tag 2)) fun ds => Goes MethodDecl (fun s => Ok s.1) (alloc.vec.Vec.new _, alloc.vec.Vec.new _) ds.val

def ServiceDecl (file : Std.Usize) (package : Str) (s : Schema) (d : Record) : Ans Schema → Prop :=
  Then (Local d) fun n => Named package n fun name =>
  Then (Methods d) fun methods =>
  Then (Merged d (tag 3)) fun options =>
  Adds s.services { file, «name» := name, methods, options } fun v => Ok { s with services := v }

def Services (file : Std.Usize) (package : Str) (r : Record) (s : Schema) : Ans Schema → Prop :=
  Then (Kids r (tag 6)) fun ds => Goes (ServiceDecl file package) Ok s ds.val

/-! ## Fields -/

/-- The number that field `n` of a record holds, or 0. -/
def num (r : Record) (n : Std.U32) : Nat := (numberVal r n).val

/-- 1 for a single field, 2 for a required one, 3 for a repeated one. -/
def label (r : Record) : Nat := match integerVal r (tag 4) with
  | none => 1
  | some n => n.val

/-- Groups, required fields and defaults belong to proto2. -/
def Proto2Only (r : Record) : Prop := num r (tag 5) = 10 ∨ label r = 2 ∨ Has r (tag 7)

/-- A field number out of range or reserved, an unknown label or type, or an extendee where none belongs. -/
def Malformed (r : Record) (extension : Bool) : Prop :=
  num r (tag 3) = 0 ∨ 536870911 < num r (tag 3) ∨ (19000 ≤ num r (tag 3) ∧ num r (tag 3) ≤ 19999) ∨
  ¬ (label r = 1 ∨ label r = 3) ∨ num r (tag 5) = 0 ∨ 18 < num r (tag 5) ∨ ¬ (extension = true ↔ Has r (tag 2))

/-- Messages and enums name their type, and other fields name none. -/
def FieldType (r : Record) : Ans (Option Str) → Prop :=
  Pick (num r (tag 5) = 11 ∨ num r (tag 5) = 14) (Then (TypeName r (tag 6)) fun t => Ok (some t)) <|
  Then (Record.StringMeaning r (tag 6)) fun t => Pick (t.bytes.val = []) (Ok none) (Refuse .InvalidField)

/-- A field that stands alone in a group made up for it. -/
def Synthetic (r : Record) : Prop := num r (tag 17) ≠ 0

/-- A field in a group that cannot be. -/
def BadGroup (r : Record) (groups : List Str) (extension : Bool) : Prop :=
  match integerVal r (tag 9) with
  | none => False
  | some n => groups.length ≤ n.val ∨ label r ≠ 1 ∨ extension = true

/-- The group a field is in, unless it was made up. -/
def group (r : Record) (groups : List Str) : Option Str :=
  if num r (tag 17) = 0 then (integerVal r (tag 9)).bind fun n => groups[n.val]? else none

/-- The JSON name given, or else the one made from the field's name. -/
def JsonName (r : Record) (name : Str) : Ans Str → Prop :=
  Pick (Has r (tag 10)) (Record.StringMeaning r (tag 10)) fun o => ∃ j, SchemaDecodeExact.JsonNameMeaning name j ∧ Ok j o

def FieldDecl (base : Features) (groups : List Str) (proto3 extension : Bool) (r : Record) : Ans descriptor.schema.Column → Prop :=
  Then (Local r) fun name =>
  Pick (Proto2Only r) (Refuse .UnsupportedProto2) <|
  Pick (Malformed r extension) (Refuse .InvalidField) <|
  Then (FieldType r) fun type_name =>
  Then (Merged r (tag 8)) fun options =>
  Then (InheritMeaning base options (tag 21)) fun features =>
  Pick (Synthetic r ∧ (proto3 = false ∨ integerVal r (tag 9) = none)) (Refuse .InvalidField) <|
  Pick (BadGroup r groups extension) (Refuse .InvalidField) <|
  Then (JsonName r name) fun json_name => Ok {
    «name» := name, json_name, type_name, options
    number := UScalar.cast .U32 (numberVal r (tag 3)), kind := UScalar.cast .U8 (numberVal r (tag 5))
    repeated := decide (label r = 3), real_oneof := group r groups
    explicit := decide (label r = 1) && (decide (num r (tag 5) = 11) || (integerVal r (tag 9)).isSome || features.explicit)
    verify_utf8 := features.verify_utf8, delimited := decide (num r (tag 5) = 11) && features.delimited }

/-- The groups a message declares, each named once. -/
def Groups (r : Record) : Ans (Vec Str) → Prop :=
  Then (Kids r (tag 8)) fun ds =>
    Goes (fun names d => Then (Local d) fun n => Pick (n ∈ names.val) (Refuse .DuplicateSymbol) (Adds names n Ok)) Ok (alloc.vec.Vec.new _) ds.val

/-- A field has its own name and number, and a made-up group has one member. -/
def NextField (base : Features) (proto3 : Bool) (groups : Vec Str) (all : Vec Record) (fs : Vec descriptor.schema.Column) (d : Record) :
    Ans (Vec descriptor.schema.Column) → Prop :=
  Then (FieldDecl base groups.val proto3 false d) fun f =>
  Then (Pick (Synthetic d) (SyntheticMeaning all (numberVal d (tag 9))) (Ok ())) fun _ =>
  Pick ((∃ g ∈ fs.val, g.name = f.name ∨ g.number = f.number) ∨ f.name ∈ groups.val) (Refuse .DuplicateSymbol) <|
  Adds fs f Ok

/-- The fields a message declares. -/
def Fields (base : Features) (proto3 : Bool) (r : Record) : Ans (Vec descriptor.schema.Column) → Prop :=
  Pick (4096 < (Record.occurrences r.fields.val (tag 2)).length) (Refuse .TooManyFields) <|
  Then (Groups r) fun groups => Then (Kids r (tag 2)) fun ds => Goes (NextField base proto3 groups ds) Ok (alloc.vec.Vec.new _) ds.val

/-- One extension, of the message it names. -/
def ExtensionDecl (file : Std.Usize) (parent : Str) (base : Features) (proto3 : Bool) (s : Schema) (d : Record) : Ans Schema → Prop :=
  Then (FieldDecl base [] proto3 true d) fun field =>
  Named parent field.name fun symbol =>
  Then (TypeName d (tag 2)) fun target =>
  Adds s.extensions { file, symbol, target, field } fun v => Ok { s with extensions := v }

/-- The extensions that field `n` of a file or message declares. -/
def Extensions (file : Std.Usize) (parent : Str) (base : Features) (proto3 : Bool) (r : Record) (n : Std.U32) (s : Schema) : Ans Schema → Prop :=
  Then (Kids r n) fun ds => Goes (ExtensionDecl file parent base proto3) Ok s ds.val

/-! ## Messages -/

/-- The messages that field `n` of a record declares wait behind those already waiting. -/
def Nested (waiting : Vec Declaration) (parent : Str) (features : Features) (r : Record) (n : Std.U32) : Ans (Vec Declaration) → Prop :=
  Then (Kids r n) fun ds o => ∃ w : Vec Declaration, w.val = waiting.val ++ ds.val.map (fun record => { parent := parent, features := features, record := record }) ∧ Ok w o

/-- One message. Those inside it wait for the next level, and none may be inside the 64th. -/
def MessageDecl (file : Std.Usize) (base : Features) (proto3 : Bool) (depth : Nat) (s : Schema × Vec Declaration) (d : Declaration) :
    Ans (Schema × Vec Declaration) → Prop :=
  Pick (depth = 64 ∧ Has d.record (tag 3)) (Refuse .TooDeep) <|
  Then (Local d.record) fun n => Named d.parent n fun name =>
  Then (Merged d.record (tag 7)) fun options =>
  Then (InheritMeaning d.features options (tag 12)) fun features =>
  Then (Fields features proto3 d.record) fun fields =>
  Then (Nested s.2 name features d.record (tag 3)) fun waiting =>
  Then (Enums name base d.record (tag 4) s.1) fun s =>
  Then (Extensions file name features proto3 d.record (tag 6) s) fun s =>
  Adds s.messages { file, «name» := name, fields, map_entry := numberVal options (tag 7) != ⟨0, by decide⟩, options } fun v =>
  Ok ({ s with messages := v }, waiting)

/-- The messages at one depth, in order. -/
def Level (file : Std.Usize) (base : Features) (proto3 : Bool) (depth : Nat) (s : Schema) (ds : List Declaration) :
    Ans (Schema × Vec Declaration) → Prop :=
  Goes (MessageDecl file base proto3 depth) Ok (s, alloc.vec.Vec.new _) ds

/-- Level after level, until no message is waiting. -/
inductive Levels (file : Std.Usize) (base : Features) (proto3 : Bool) : Nat → Schema → List Declaration → Ans Schema → Prop
  | nil {depth s} : Levels file base proto3 depth s [] (.Ok s)
  | err {depth s d ds e} : Level file base proto3 (depth + 1) s (d :: ds) (.Err e) → Levels file base proto3 depth s (d :: ds) (.Err e)
  | next {depth s s' d ds waiting o} : Level file base proto3 (depth + 1) s (d :: ds) (.Ok (s', waiting)) →
      Levels file base proto3 (depth + 1) s' waiting.val o → Levels file base proto3 depth s (d :: ds) o

/-- The enums, extensions and messages of a file. -/
def Types (file : Std.Usize) (package : Str) (r : Record) (base : Features) (proto3 : Bool) (s : Schema) : Ans Schema → Prop :=
  Then (Enums package base r (tag 5) s) fun s =>
  Then (Extensions file package base proto3 r (tag 7) s) fun s =>
  Then (Nested (alloc.vec.Vec.new _) package base r (tag 4)) fun ds =>
  Levels file base proto3 0 s ds.val

/-! ## Files -/

/-- `proto2`, `proto3` and `editions`. -/
def syntaxes : List Std.U8 × List Std.U8 × List Std.U8 :=
  ((Str.ofBytes [112, 114, 111, 116, 111, 50]).bytes.val, (Str.ofBytes [112, 114, 111, 116, 111, 51]).bytes.val,
    (Str.ofBytes [101, 100, 105, 116, 105, 111, 110, 115]).bytes.val)

/-- What a file is written in: proto2 unless it says something else. The released editions are numbered 1000 to 1002. -/
def Language (r : Record) : Ans descriptor.schema.fields.Revision → Prop :=
  Then (Record.StringMeaning r (tag 12)) fun word => match integerVal r (tag 14) with
  | none =>
    Pick (word.bytes.val = [] ∨ word.bytes.val = syntaxes.1) (Ok .Proto2) <|
    Pick (word.bytes.val = syntaxes.2.1) (Ok .Proto3) (Refuse .UnsupportedEdition)
  | some edition =>
    Pick ((1000 ≤ edition.val ∧ edition.val ≤ 1002) ∧ word.bytes.val = syntaxes.2.2) (Ok .Edition) (Refuse .UnsupportedEdition)

/-- What holds in a file that sets no feature: the defaults that protobuf gives each language. -/
def defaults : descriptor.schema.fields.Revision → Features
  | .Proto2 => { explicit := true, closed := true, verify_utf8 := false, delimited := false }
  | .Proto3 => { explicit := false, closed := false, verify_utf8 := true, delimited := false }
  | .Edition => { explicit := true, closed := false, verify_utf8 := true, delimited := false }

def isProto3 : descriptor.schema.fields.Revision → Bool
  | .Proto3 => true
  | _ => false

/-- The package protobuf's own descriptor file declares: `google.protobuf`. -/
def protobuf : List Std.U8 := (Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102]).bytes.val

/-- The name of that file: `google/protobuf/descriptor.proto`. -/
def descriptorProto : List Std.U8 :=
  (Str.ofBytes [103, 111, 111, 103, 108, 101, 47, 112, 114, 111, 116, 111, 98, 117, 102, 47, 100, 101, 115, 99, 114, 105, 112, 116, 111,
    114, 46, 112, 114, 111, 116, 111]).bytes.val

/-- That file may stand in a descriptor set, but it declares nothing to applications. It imports nothing, has no services or
extensions, and declares the messages it is known for, each once. -/
def Metamodel (f : descriptor.schema.File) (r : Record) : Ans Unit → Prop :=
  Pick (f.package.bytes.val ≠ protobuf ∨ f.dependencies.val ≠ [] ∨ f.option_dependencies.val ≠ [] ∨ Has r (tag 6) ∨ Has r (tag 7))
    (Refuse .InvalidMetamodel) <|
  Then (Kids r (tag 4)) fun ds =>
    Goes (fun names d => Then (Local d) fun n => Pick (n ∈ names.val) (Refuse .InvalidMetamodel) (Adds names n Ok))
      (fun names => CheckMetamodelNamesMeaning names) (alloc.vec.Vec.new _) ds.val

/-- One file of the set. -/
def FileDecl (s : Schema) (bytes : Slice Std.U8) : Ans Schema → Prop :=
  Then (DescriptorFrames.RecordParse.Meaning bytes) fun r =>
  Then (FileMeaning r) fun f =>
  Pick (f.name.bytes.val = descriptorProto) (Then (Metamodel f r) fun _ => Adds s.files f fun v => Ok { s with files := v }) <|
  Then (Language r) fun language =>
  Then (InheritMeaning (defaults language) f.options (tag 50)) fun base =>
  Then (Types (alloc.vec.Vec.len s.files) f.package r base (isProto3 language) s) fun s' =>
  Then (Services (alloc.vec.Vec.len s.files) f.package r s') fun s' =>
  Adds s'.files f fun v => Ok { s' with files := v }

/-- A file rests on the files given: all it imports is there and rests on them too. So no import is missing, and none is circular. -/
inductive Rests (files : List descriptor.schema.File) : Str → Prop
  | file {f} : f ∈ files → (∀ d ∈ f.dependencies.val, Rests files d) → (∀ d ∈ f.option_dependencies.val, Rests files d) →
      Rests files f.name

/-- Every file has its own name and rests on the others. -/
def Complete (files : List descriptor.schema.File) : Prop := (files.map (·.name)).Nodup ∧ ∀ f ∈ files, Rests files f.name

/-- The names a schema declares: messages, services and enums share one namespace. -/
def names (s : Schema) : List Str := s.messages.val.map (·.name) ++ s.services.val.map (·.name) ++ s.enums.val.map (·.name)

/-- The schema with its names numbered and its imports resolved. How the code lays its tables out says nothing about the descriptor;
what they answer is the subject of `NameTables` and `ImportLinks`. -/
def Numbered (s : Schema) (o : Ans Schema) : Prop :=
  ∃ files symbols links, s.name_files = .ok (.Ok files) ∧ descriptor.schema.Schema.name_symbols { s with file_names := files } = .ok (.Ok symbols) ∧
    descriptor.schema.imports.Links.resolve (alloc.vec.Vec.deref s.files) files = .ok (.Ok links) ∧
    Ok { s with file_names := files, symbols, links } o

/-- Once every file is read: names are declared once, and every import is there. -/
def Settle (s : Schema) : Ans Schema → Prop :=
  Pick (¬ (s.files.val.map (·.name)).Nodup) (Refuse .InvalidImport) <|
  Pick (¬ (names s).Nodup) (Refuse .DuplicateSymbol) <|
  Pick (Complete s.files.val) (Numbered s) (Refuse .InvalidImport)

/-- A table without names. -/
def noNames : descriptor.schema.table.Table := { keys := .new _, nodes := .new _ }

/-- A schema that declares nothing yet. -/
def blank (tags : descriptor.extensions.AuthzExtensions) : Schema :=
  { extension_package := Str.ofBytes [], tags, core_client := false, files := .new _,
    messages := .new _, enums := .new _, services := .new _, extensions := .new _,
    file_names := noNames, symbols := noNames, links := { imports := .new _, order := .new _ },
    annotators := { service := .new _, method := .new _, field := .new _, resource := .new _, definitions := .new _,
                    reference := .new _, operation := .new _ } }

/-- What one field of a descriptor set adds: a file if it is field 1, and otherwise nothing. -/
def SetField (s : Schema) (field : wire.Field) : Ans Schema → Prop := match field.value with
  | .Bytes data => Pick (field.number = tag 1) (FileDecl s data) (Ok s)
  | _ => Ok s

/-- The schema that a descriptor set declares, or the first thing wrong with it. -/
def Declares (bytes : Slice Std.U8) (tags : descriptor.extensions.AuthzExtensions) : Ans Schema → Prop :=
  Then (DescriptorFrames.RecordParse.Meaning bytes) fun set =>
    Goes SetField Settle (blank tags) set.fields.val

end AuthzProof.SchemaRules
