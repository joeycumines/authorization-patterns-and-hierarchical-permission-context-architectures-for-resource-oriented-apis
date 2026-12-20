module
public import AuthzProof.CombineReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives descriptor.register
open scoped Classical

private theorem zip_eq {α : Type} [DecidableEq α] (l r : Slice α)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (stop : ∀ i : Std.Usize, l.val.length ≤ i.val → body i = .ok (.done true))
    (step : ∀ (i j : Std.Usize) (x y : α), i.val < l.val.length →
      l.val[i.val]? = some x → r.val[i.val]? = some y → j.val = i.val + 1 →
      body i = .ok (if x = y then .cont j else .done false))
    (same : l.val.length = r.val.length) :
    iterate body UScalarTy.Usize.size ⟨0, by decide⟩ = .ok (decide (l = r)) := by
  suffices aux : ∀ (n : Nat) (i : Std.Usize), i.val + n = UScalarTy.Usize.size →
      iterate body n i = .ok (decide (l.val.drop i.val = r.val.drop i.val)) by
    have eq : l.val = r.val ↔ l = r := ⟨Slice.val_inj, by rintro rfl; rfl⟩
    simpa [eq] using aux _ ⟨0, by decide⟩ (by simp)
  intro n
  induction n with
  | zero => intro i; have := i.bound; omega
  | succ n ih =>
    intro i budget
    rw [iterate]
    by_cases lt : i.val < l.val.length
    · let j : Std.Usize := ⟨i.val + 1, by have := l.bound; omega⟩
      have rt : i.val < r.val.length := by omega
      rw [step i j _ _ lt (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem rt) rfl,
        List.drop_eq_getElem_cons lt, List.drop_eq_getElem_cons rt]
      by_cases eq : l.val[i.val] = r.val[i.val]
      · simp only [eq, ↓reduceIte, List.cons.injEq, true_and]
        exact ih j (by dsimp [j]; omega)
      · simp only [List.cons.injEq, eq, false_and, ite_false, decide_false]
    · rw [stop i (by omega), List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp

private theorem bytes_eq (l r : Slice Std.U8) :
    same_wire_bytes l r = .ok (decide (l = r)) := by
  unfold same_wire_bytes
  by_cases len : l.len = r.len
  · simp only [len, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine zip_eq l r (same_wire_bytes_loop.body l r) ?_ ?_ (congrArg UScalar.val len)
    · intro i over
      unfold same_wire_bytes_loop.body
      simp only [ite_eq_right (show ¬ i < l.len from Nat.not_lt.mpr over)]
    · intro i j x y lt a b next
      unfold same_wire_bytes_loop.body
      have ax : l.index_usize i = .ok x := index_known a
      have by' : r.index_usize i = .ok y := index_known b
      by_cases eq : x = y <;>
        simp [show i < l.len from lt, ax, by', advance_known i j next, eq]
  · simp [len, show l ≠ r from fun h => len (h ▸ rfl)]

private theorem wire_value_eq (a b : wire.Value) :
    same_wire_value a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [same_wire_value, bytes_eq]

private theorem wire_field_eq (a b : wire.Field) :
    same_wire_field a b = .ok (decide (a = b)) := by
  obtain ⟨n,x⟩ := a
  obtain ⟨m,y⟩ := b
  by_cases same : n = m <;> simp [same_wire_field, wire_value_eq, same]

private theorem record_eq (a b : descriptor.record.Record) :
    same_record_fields a b = .ok (decide (a = b)) := by
  obtain ⟨l⟩ := a
  obtain ⟨r⟩ := b
  simp only [same_record_fields, descriptor.record.Record.mk.injEq]
  by_cases len : alloc.vec.Vec.len l = alloc.vec.Vec.len r
  · simp only [len, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine zip_eq l r (same_record_fields_loop.body l r) ?_ ?_ (congrArg UScalar.val len)
    · intro i over
      unfold same_record_fields_loop.body
      simp only [ite_eq_right (show ¬ i < alloc.vec.Vec.len l from Nat.not_lt.mpr over)]
    · intro i j x y lt hx hy next
      unfold same_record_fields_loop.body
      by_cases eq : x = y <;>
        simp [show i < alloc.vec.Vec.len l from lt, index_known hx, index_known hy,
          advance_known i j next, wire_field_eq, eq]
  · simp [len, show l ≠ r from fun h => len (h ▸ rfl)]

theorem imported_entry_eq (a b : ImportedEntry) :
    same_imported_entry a b = .ok (decide (a = b)) := by
  obtain ⟨m,x,p,q⟩ := a
  obtain ⟨n,y,r,t⟩ := b
  unfold same_imported_entry
  simp [core.cmp.PartialEq.ne.trait_default]
  rw [textEquality m n]
  by_cases hm : m = n
  · subst n
    by_cases hp : p = r
    · subst r
      by_cases hq : q = t
      · subst t
        cases x <;> cases y <;> simp [record_eq]
      · simp [hq]
    · simp [hp]
  · simp [hm]

private theorem lookup_scan (es : Slice ImportedEntry) (entry : ImportedEntry)
    (fuel : Nat) (i : Std.Usize) (budget : i.val + fuel = UScalarTy.Usize.size) :
    ∃ z, iterate (find_entry_loop.body es entry) fuel i = .ok z ∧
      match z with
      | none => (es.val.drop i.val).find? (fun e => decide (e.method = entry.method)) = none
      | some j => ∃ e, es.val[j.val]? = some e ∧
        (es.val.drop i.val).find? (fun e => decide (e.method = entry.method)) = some e := by
  induction fuel generalizing i with
  | zero => have := i.bound; omega
  | succ n ih =>
    rw [iterate]
    unfold find_entry_loop.body
    by_cases lt : i.val < es.val.length
    · rw [ite_eq_left (show i < es.len from lt), Slice.index_usize_of_lt es i lt]
      simp only [bind_ok]
      rw [textEquality]
      by_cases hit : es.val[i.val].method = entry.method
      · refine ⟨some i, by simp [hit], es.val[i.val], List.getElem?_eq_getElem lt, ?_⟩
        rw [List.drop_eq_getElem_cons lt, List.find?_cons]
        simp [hit]
      · let j : Std.Usize := ⟨i.val+1, by have := es.bound; omega⟩
        obtain ⟨z, run, found⟩ := ih j (by dsimp [j]; omega)
        refine ⟨z, ?_, ?_⟩
        · simp only [hit, decide_false, bind_ok, Bool.false_eq_true, ite_false, advance_known i j rfl]
          exact run
        · cases z <;> simp only [List.drop_eq_getElem_cons lt, List.find?_cons, hit, decide_false] <;> exact found
    · rw [ite_eq_right (show ¬ i < es.len from lt)]
      exact ⟨none, rfl, by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]⟩

/-- Equal repeats keep the first occurrence. A difference in any field,
including the order of wire fields, conflicts with that first occurrence. -/
def MergeImport (es : Vec ImportedEntry) (entry : ImportedEntry) : Ans (Vec ImportedEntry) → Prop :=
  match es.val.find? (fun e => decide (e.method = entry.method)) with
  | none => Adds es entry Ok
  | some e => Pick (e = entry) (Ok es) (Refuse .DuplicateOption)

theorem merge_import_length {es entry w} (h : MergeImport es entry (.Ok w)) :
    w.val.length ≤ es.val.length + 1 := by
  unfold MergeImport at h
  cases hfind : es.val.find? (fun e => decide (e.method = entry.method)) <;> rw [hfind] at h
  · obtain ⟨v, eq, same⟩ := h
    cases same
    simp [eq]
  · rcases h with ⟨_, same⟩ | ⟨_, bad⟩
    · cases same; omega
    cases bad

theorem merge_service_import_gives (es : Vec ImportedEntry) (entry : ImportedEntry)
    (room : es.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (merge_service_import es entry) (MergeImport es entry) := by
  obtain ⟨z, run, found⟩ := lookup_scan es entry UScalarTy.Usize.size ⟨0, by decide⟩ (by simp)
  have lookup : find_entry (alloc.vec.Vec.deref es) entry = .ok z := run
  unfold merge_service_import MergeImport
  dsimp only
  rw [lookup]
  cases z with
  | none =>
    simp only [List.drop_zero] at found
    rw [found]
    simp only [bind_ok]
    exact known (CatalogReady.entry_same entry) (push_gives room fun _ _ => ret .ok)
  | some j =>
    obtain ⟨x, idx, hx⟩ := found
    simp only [List.drop_zero] at hx
    rw [hx]
    simp only [bind_ok, index_known idx, imported_entry_eq]
    exact pick_iff (decide_eq_true_iff) (fun _ => ret .ok) (fun _ => ret .err)

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.merge_service_import_gives
#print axioms AuthzProof.SchemaRules.merge_import_length
