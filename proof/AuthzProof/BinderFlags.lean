module
public import AuthzProof.BinderText

/-! §4.2. A boolean flag supplies truth only when its field has one nonzero
    word. A declaration's address records the standard operation, if any. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives RequestPaths

def TrueField (f : Option request.Field) : Prop :=
  ∃ field word, f = some field ∧ field.values.val = [.Word word] ∧ word.val ≠ 0

def Flag (m : request.Message) (name : List Std.U8) : Prop :=
  TrueField (m.rows.val[0]?.bind (fun row => named row name))

theorem flag (m : request.Message) (tree : Tree m) (name : Slice Std.U8) :
    Gives Eq (request.flag m name) (fun b => b = true ↔ Flag m name.val) := by
  let row := m.rows.val[0]'tree.root
  have atRow : m.rows.val[(⟨0, by decide⟩ : Std.Usize).val]? = some row := List.getElem?_eq_getElem tree.root
  obtain ⟨_, read, rfl⟩ := Triple.total (field_spec row name) trivial
  have found : m.rows.val[0]? = some row := atRow
  unfold request.flag Flag
  rw [SchemaRules.index_known atRow, bind_ok, read, bind_ok, found, Option.bind_some]
  cases h : named row name.val with
  | none => exact (ret rfl).same fun b => by cases b <;> simp [TrueField]
  | some f =>
    by_cases one : f.values.val.length = 1
    · have eq : f.values.len = (⟨1, by decide⟩ : Std.Usize) :=
        UScalar.val_inj (f.values.len_val.trans one)
      obtain ⟨v, only⟩ : ∃ v, f.values.val = [v] := by
        rcases h : f.values.val with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp_all
      have atValue : f.values.val[(⟨0, by decide⟩ : Std.Usize).val]? = some v := by rw [only]; rfl
      simp only [eq, ite_true, SchemaRules.index_known atValue, bind_ok]
      cases v with
      | Bytes _ | Message _ =>
        exact (ret rfl).same fun b => by cases b <;> simp [TrueField, only]
      | Word n =>
        refine (ret rfl).same fun b => ?_
        have onlyWord : TrueField (some f) ↔ n.val ≠ 0 := by simp [TrueField, only]
        have nonzero : (n != (⟨0, by decide⟩ : Std.U64)) = true ↔ n.val ≠ 0 :=
          bne_iff_ne.trans (not_congr ⟨fun e => e ▸ rfl, fun e => UScalar.val_inj e⟩)
        exact ⟨fun h => Bool.eq_iff_iff.mpr (h.trans (onlyWord.trans nonzero.symm)),
          fun h => h.symm ▸ (nonzero.trans onlyWord.symm)⟩
    · have ne : f.values.len ≠ (⟨1, by decide⟩ : Std.Usize) :=
        fun e => one (f.values.len_val.symm.trans (congrArg UScalar.val e))
      simp only [ite_eq_right ne]
      have notTrue : ¬ TrueField (some f) := by
        rintro ⟨_, _, eq, shape, _⟩
        cases eq
        exact one (by rw [shape]; rfl)
      exact (ret rfl).same fun b => by cases b <;> simp [notTrue]

def Standard (d : descriptor.Method) (op : descriptor.Standard) : Prop :=
  ∃ a, d.address = some a ∧ a.operation = op

theorem standard (d : descriptor.Method) (op : descriptor.Standard) :
    Gives Eq (descriptor.Method.is_standard d op) (fun b => b = true ↔ Standard d op) := by
  unfold descriptor.Method.is_standard Standard
  cases h : d.address with
  | none => exact (ret rfl).same fun b => by cases b <;> simp
  | some a =>
    have check : ∃ b, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation op = .ok b ∧
        (b = true ↔ a.operation = op) := by
      cases a.operation <;> cases op <;> exact ⟨_, rfl, by simp [descriptor.Standard.read_discriminant]⟩
    obtain ⟨b, eq, law⟩ := check
    refine ⟨b, b, eq, rfl, fun out => ?_⟩
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun checked => Bool.eq_iff_iff.mpr (checked.trans law.symm), fun same => same.symm ▸ law⟩

#print axioms flag
#print axioms standard

end AuthzProof.Binder
