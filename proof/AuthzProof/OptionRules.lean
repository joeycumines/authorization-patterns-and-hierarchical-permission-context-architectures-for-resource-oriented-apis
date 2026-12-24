module
public import AuthzProof.SchemaLinks

/-! Which options a declaration carries (§4.2).

An option counts only if the extension that defines it can be seen from the declaring file. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.SchemaRules
open Gives

/-- The bytes of an ASCII word. -/
def ascii (s : String) : List Std.U8 := s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- A file imported by `f`, or publicly imported by one that is. -/
inductive Sees (files : List descriptor.schema.File) (f : descriptor.schema.File) (options : Bool) : Str → Prop
  | direct {n} : n ∈ f.dependencies.val → Sees files f options n
  | option {n} : options = true → n ∈ f.option_dependencies.val → Sees files f options n
  | onward {g i n} : Sees files f options g.name → g ∈ files → i ∈ g.public_dependencies.val → g.dependencies.val[i.val]? = some n → Sees files f options n

/-- A file sees itself and what it imports. -/
def Visible (files : List descriptor.schema.File) (f : descriptor.schema.File) (options : Bool) (n : Str) : Prop := n = f.name ∨ Sees files f options n

/-- The extension with this number of this message. -/
def Extends (target : List Std.U8) (number : Std.U32) (e : descriptor.schema.Extension) : Prop :=
  e.field.number = number ∧ e.target.bytes.val = target

/-- An extension that defines an option: one message, of the type given, from a visible file. -/
def Defines (s : Schema) (f : descriptor.schema.File) (message : List Std.U8) (e : descriptor.schema.Extension) : Prop :=
  ∃ t, e.field.type_name = some t ∧ t.bytes.val = message ∧ (∃ m ∈ s.messages.val, m.name = t) ∧
    e.field.repeated = false ∧ e.field.kind.val = 11 ∧ ∃ g, s.files.val[e.file.val]? = some g ∧ Visible s.files.val f true g.name

/-- One extension alone has this number of this message, and it defines the option. -/
def Defined (s : Schema) (f : descriptor.schema.File) (target : List Std.U8) (number : Std.U32) (message : List Std.U8) : Prop :=
  ∃ before e after, s.extensions.val = before ++ e :: after ∧ Extends target number e ∧ Defines s f message e ∧
    ∀ x ∈ before ++ after, ¬ Extends target number x

/-- The option with this number, if the declaration carries one. -/
def Annotation (s : Schema) (f : descriptor.schema.File) (options : Record) (target : List Std.U8) (number : Std.U32) (message : List Std.U8) :
    Ans (Option Record) → Prop :=
  Then (DescriptorFrames.RecordOption.Meaning options number) fun
    | none => Ok none
    | some v => Pick (Defined s f target number message) (Ok (some v)) (Refuse .InvalidExtension)

end AuthzProof.SchemaRules
