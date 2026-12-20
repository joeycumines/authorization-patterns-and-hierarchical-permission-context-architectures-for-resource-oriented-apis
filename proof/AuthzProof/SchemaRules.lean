module
public import AuthzProof.Gives
public import AuthzProof.SchemaDecodeFilesImportsExact
public import AuthzProof.SchemaDecodeColumnExact

/-! What schema a descriptor set declares, and why one is refused (§4.2).

The first thing wrong, in the order given here, is what registration reports. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified InheritMeaning FeaturesFileMeaning FileMeaning RevisionMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal CheckSymbolMeaning SyntheticMeaning)
open AuthzProof.SchemaDecodeFilesImportsExact (CheckMetamodelNamesMeaning)

namespace AuthzProof.SchemaRules
open Gives

abbrev Record := descriptor.record.Record
abbrev Schema := descriptor.schema.Schema
abbrev Features := descriptor.schema.fields.Features
abbrev Declaration := descriptor.schema.fields.Declaration
abbrev Vec := alloc.vec.Vec
abbrev Text := name.Text

abbrev tag (n : Nat) (h : n < UScalarTy.U32.size := by decide) : Std.U32 := ⟨n, h⟩

/-! ## Words for rules -/

def Ok (a : α) (o : Ans α) : Prop := o = .Ok a
def Refuse (e : descriptor.RegistrationError) (o : Ans α) : Prop := o = .Err e

/-- With `x` added at the end. -/
def Adds (v : Vec α) (x : α) (K : Vec α → Ans β → Prop) (o : Ans β) : Prop := ∃ w : Vec α, w.val = v.val ++ [x] ∧ K w o

/-- With the full name of `n` declared inside `parent`. -/
def Named (parent n : Text) (K : Text → Ans β → Prop) (o : Ans β) : Prop := ∃ full, Qualified parent n full ∧ K full o

/-- The messages that field `n` of a record holds, all well formed. -/
abbrev Kids (r : Record) (n : Std.U32) : Ans (Vec Record) → Prop := ClientGatewayLaws.RecordMessages.Meaning r n

/-- Field `n` of a record, as one message: several occurrences merge. -/
abbrev Merged (r : Record) (n : Std.U32) : Ans Record → Prop := ClientGatewayLaws.RecordMerged.Meaning r n

/-- The name a declaration gives itself. -/
abbrev Local (r : Record) : Ans Text → Prop := Symbol.LocalMeaning r

/-- The type a field of a declaration refers to. -/
abbrev TypeName (r : Record) (n : Std.U32) : Ans Text → Prop := Symbol.TypeMeaning r n

/-- A record holds a message or string in field `n`. -/
def Has (r : Record) (n : Std.U32) : Prop := ∃ f ∈ r.fields.val, Record.Payload f n

/-! ## Enums -/

/-- A value has a number and a name. -/
def EnumValue (vs : Vec (Text × Std.I32)) (d : Record) : Ans (Vec (Text × Std.I32)) → Prop :=
  match integerVal d (tag 2) with
  | none => Refuse .InvalidField
  | some n => Then (Local d) fun name => Adds vs (name, UScalar.hcast .I32 n) Ok

/-- An enum has at least one value. -/
def EnumValues (d : Record) : Ans (Vec (Text × Std.I32)) → Prop :=
  Then (Kids d (tag 2)) fun ds =>
    Goes EnumValue (fun vs => Pick (vs.val = []) (Refuse .InvalidField) (Ok vs)) (alloc.vec.Vec.new _) ds.val

def EnumDecl (parent : Text) (base : Features) (s : Schema) (d : Record) : Ans Schema → Prop :=
  Then (Local d) fun n => Named parent n fun name =>
  Then (CheckSymbolMeaning s name) fun _ =>
  Then (Merged d (tag 3)) fun options =>
  Then (InheritMeaning base options (tag 7)) fun features =>
  Then (EnumValues d) fun values =>
  Adds s.enums { «name» := name, values, closed := features.closed } fun v => Ok { s with enums := v }

/-- The enums that field `n` of a file or message declares. -/
def Enums (parent : Text) (base : Features) (r : Record) (n : Std.U32) (s : Schema) : Ans Schema → Prop :=
  Then (Kids r n) fun ds => Goes (EnumDecl parent base) Ok s ds.val

/-! ## Services -/

def MethodDecl (s : Vec descriptor.schema.Rpc × Vec Text) (d : Record) :
    Ans (Vec descriptor.schema.Rpc × Vec Text) → Prop :=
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

def ServiceDecl (file : Std.Usize) (package : Text) (s : Schema) (d : Record) : Ans Schema → Prop :=
  Then (Local d) fun n => Named package n fun name =>
  Then (CheckSymbolMeaning s name) fun _ =>
  Then (Methods d) fun methods =>
  Then (Merged d (tag 3)) fun options =>
  Adds s.services { file, «name» := name, methods, options } fun v => Ok { s with services := v }

def Services (file : Std.Usize) (package : Text) (r : Record) (s : Schema) : Ans Schema → Prop :=
  Then (Kids r (tag 6)) fun ds => Goes (ServiceDecl file package) Ok s ds.val

end AuthzProof.SchemaRules
