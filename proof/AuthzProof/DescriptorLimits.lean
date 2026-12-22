module
public import AuthzProof.DescriptorBounds
public import AuthzProof.Symbol
public import AuthzProof.SchemaTotalBound

/-! §4.2. Literal strings originate in length-delimited fields. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.DescriptorSize

/-- The most bytes a descriptor may have. -/
abbrev limit : Nat := 16777216

/-- A text no longer than a descriptor. -/
def Short (t : Str) : Prop := t.bytes.val.length ≤ limit

/-- A record whose values are no longer than a descriptor. -/
def Small (r : descriptor.record.Record) : Prop :=
  ∀ f ∈ r.fields.val, ∀ b, f.value = .Bytes b → b.val.length ≤ limit

/-- A record read from one value. -/
def Parsed (r : descriptor.record.Record) : Prop := Small r ∧ r.fields.val.length ≤ limit

theorem cost_le {fs : List wire.Field} : ∀ {f}, f ∈ fs →
    SchemaTotalBound.fieldCost f ≤ SchemaTotalBound.allCost fs := by
  induction fs with
  | nil => intro f h; cases h
  | cons x xs ih =>
    intro f h
    rw [SchemaTotalBound.allCost_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem count_le (fs : List wire.Field) : fs.length ≤ SchemaTotalBound.allCost fs := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [SchemaTotalBound.allCost_cons, List.length_cons]
    have : 1 ≤ SchemaTotalBound.fieldCost x := by
      unfold SchemaTotalBound.fieldCost; split <;> omega
    omega

theorem empty_small : Small { fields := alloc.vec.Vec.new wire.Field } := by
  intro f h; simp at h

theorem string_fact {r : descriptor.record.Record} {n t} (e : descriptor.record.Record.string r n = .ok (.Ok t))
    (small : Small r) : Short t := by
  obtain ⟨values,read,out⟩ := (Record.string_exact ..).mp e
  have hall := CatalogSize.readings_text_bound read (L := limit) (by
    intro f hf; exact small _ (List.mem_filter.mp hf).1)
  rw [out]
  exact CatalogSize.getLast_getD_length_le (by rfl) hall

theorem local_fact {r : descriptor.record.Record} {t} (e : descriptor.schema.local r = .ok (.Ok t))
    (small : Small r) : Short t := by
  cases (Symbol.local_iff ..).mp e with
  | checked read same check =>
    cases check with
    | valid _ =>
      unfold Short
      rw [← same]
      exact string_fact ((Record.string_exact ..).mpr read) small

end AuthzProof.DescriptorSize
