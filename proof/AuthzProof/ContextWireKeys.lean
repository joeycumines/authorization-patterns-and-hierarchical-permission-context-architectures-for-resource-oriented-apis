module
public import AuthzProof.ContextWireParts
public import AuthzProof.ContextCodecOrdering

/-! §4.4. The key table of a response: positive distinct ids, and in each set
    keys in strictly rising UTF-16 order. The codec and the client run the
    same check. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

/-- Neighbours rise, so the keys are distinct as well as ordered. -/
def Rising (keys : List Str) : Prop :=
  ∀ i a b, keys[i]? = some a → keys[i + 1]? = some b → KeyCompare a.bytes.val b.bytes.val .lt

def KeyTable (sets : List context.KeySet) : Prop :=
  (∀ s ∈ sets, 0 < s.id.val ∧ Rising s.keys.val) ∧ (sets.map (·.id)).Nodup

def TableChecked (sets : List context.KeySet) : Answer Unit → Prop
  | .Ok () => KeyTable sets
  | .Err e => e = .MalformedWire ∧ ¬ KeyTable sets

theorem sole_table (sets) : Sole (TableChecked sets) := by
  intro a b h g
  cases a <;> cases b
  · rfl
  · exact (g.2 h).elim
  · exact (h.2 g).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

private theorem one_more (i : Std.Usize) {n : Nat} (h : i.val < n) (fits : n < UScalarTy.Usize.size) :
    ∃ j : Std.Usize, i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j ∧ j.val = i.val + 1 :=
  ⟨⟨i.val + 1, by omega⟩, UScalar.add_eq_ok_iff.mpr rfl, rfl⟩

theorem rising_total (keys : Slice Str) :
    ∃ b, context.codec.response_key_set_sorted keys = .ok b ∧ (b = true ↔ Rising keys.val) := by
  have fits := keys.bound
  refine total (loop_total (body := context.codec.response_key_set_sorted_loop.body keys)
    (fun i => 1 ≤ i.val ∧ ∀ j a b, j + 1 < i.val → keys.val[j]? = some a → keys.val[j + 1]? = some b →
      KeyCompare a.bytes.val b.bytes.val .lt)
    (fun i => keys.val.length - i.val) (fun b => b = true ↔ Rising keys.val) ?_ ⟨1, by decide⟩
    ⟨Nat.le_refl _, fun j a b h => absurd h (by change ¬ j + 1 < 1; omega)⟩
    (by change keys.val.length - 1 < UScalarTy.Usize.size - 1; have : 1 < UScalarTy.Usize.size := by decide
        omega)) trivial
  rintro i ⟨pos, before⟩
  refine total_iff.mpr fun _ => ?_
  unfold context.codec.response_key_set_sorted_loop.body
  by_cases more : i.val < keys.val.length
  · have h : i < Slice.len keys := by change i.val < (Slice.len keys).val; simpa using more
    have back : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val - 1, by omega⟩ :=
      UScalar.sub_eq_ok_iff.mpr (by change i.val - 1 + 1 = i.val; omega)
    have prev : i.val - 1 < keys.val.length := by omega
    obtain ⟨o, run, law⟩ := total (utf16_compare_spec keys.val[i.val - 1] keys.val[i.val]) trivial
    have left : keys.val[i.val - 1]? = some keys.val[i.val - 1] := List.getElem?_eq_getElem prev
    have right : keys.val[i.val - 1 + 1]? = some keys.val[i.val] := by
      rw [Nat.sub_add_cancel pos]; exact List.getElem?_eq_getElem more
    simp only [h, ↓reduceIte, back, bind_ok, Slice.index_usize_of_lt keys ⟨i.val - 1, by omega⟩ prev,
      Slice.index_usize_of_lt keys i more, alloc.string.String.deref, alloc.string.String.as_str, run]
    have broken : o ≠ .lt → ¬ Rising keys.val := fun ne all => ne (law.unique (all _ _ _ left right))
    cases o with
    | lt =>
      obtain ⟨j, add, next⟩ := one_more i more fits
      simp only [bind_ok, add]
      refine ⟨_, rfl, ⟨by omega, fun k a b hk ha hb => ?_⟩, by omega⟩
      by_cases last : k + 1 = i.val
      · obtain rfl : k = i.val - 1 := by omega
        cases left.symm.trans ha; cases right.symm.trans hb; exact law
      · exact before k a b (by omega) ha hb
    | eq | gt =>
      exact ⟨_, rfl, by simpa using broken (by simp)⟩
  · have h : ¬ i < Slice.len keys := by change ¬ i.val < (Slice.len keys).val; simpa using more
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ⟨fun _ k a b ha hb => before k a b ?_ ha hb, fun _ => rfl⟩⟩
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega

theorem unused_total (sets : Slice context.KeySet) (index : Std.Usize) (inside : index.val < sets.val.length) :
    ∃ b, context.codec.key_set_id_unused sets index = .ok b ∧
      (b = true ↔ ∀ j (h : j < index.val), sets.val[j].id ≠ sets.val[index.val].id) := by
  have fits := sets.bound
  refine total (loop_total (body := context.codec.key_set_id_unused_loop.body sets index)
    (fun i => i.val ≤ index.val ∧ ∀ j (h : j < index.val), j < i.val → sets.val[j].id ≠ sets.val[index.val].id)
    (fun i => index.val - i.val)
    (fun b => b = true ↔ ∀ j (h : j < index.val), sets.val[j].id ≠ sets.val[index.val].id) ?_ ⟨0, by decide⟩
    ⟨Nat.zero_le _, fun j _ h => absurd h (Nat.not_lt_zero j)⟩
    (by change index.val - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro i ⟨le, before⟩
  refine total_iff.mpr fun _ => ?_
  unfold context.codec.key_set_id_unused_loop.body
  by_cases more : i.val < index.val
  · have h : i < index := more
    have here : i.val < sets.val.length := by omega
    simp only [h, ↓reduceIte, Slice.index_usize_of_lt sets i here, Slice.index_usize_of_lt sets index inside, bind_ok]
    by_cases same : sets.val[i.val].id = sets.val[index.val].id
    · simp only [same, ↓reduceIte]
      exact ⟨_, rfl, by simpa using ⟨i.val, more, same⟩⟩
    · obtain ⟨j, add, next⟩ := one_more i here fits
      simp only [same, ↓reduceIte, add, bind_ok]
      refine ⟨_, rfl, ⟨by omega, fun k hk below => ?_⟩, by omega⟩
      by_cases last : k = i.val
      · subst last; exact same
      · exact before k hk (by omega)
  · have h : ¬ i < index := more
    simp only [h, ↓reduceIte]
    exact ⟨_, rfl, ⟨fun _ j hj => before j hj (by omega), fun _ => rfl⟩⟩

theorem table_total (sets : Slice context.KeySet) :
    Runs1 (context.codec.validate_response_key_sets sets) (TableChecked sets.val) := by
  have fits := sets.bound
  refine total (loop_total (body := context.codec.validate_response_key_sets_loop.body sets)
    (fun i => i.val ≤ sets.val.length ∧ KeyTable (sets.val.take i.val))
    (fun i => sets.val.length - i.val) (TableChecked sets.val) ?_ ⟨0, by decide⟩
    ⟨Nat.zero_le _, by change KeyTable (sets.val.take 0); simp [KeyTable]⟩
    (by change sets.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro i ⟨le, before⟩
  refine total_iff.mpr fun _ => ?_
  unfold context.codec.validate_response_key_sets_loop.body
  by_cases more : i.val < sets.val.length
  · have h : i < Slice.len sets := by change i.val < (Slice.len sets).val; simpa using more
    have mem : sets.val[i.val] ∈ sets.val := List.getElem_mem more
    simp only [h, ↓reduceIte, Slice.index_usize_of_lt sets i more, bind_ok, Vec.deref_eq]
    by_cases low : sets.val[i.val].id <= (⟨0, by decide⟩ : Std.I32)
    · simp only [low, ↓reduceIte]
      refine ⟨_, rfl, rfl, fun good => ?_⟩
      have pos := (good.1 _ mem).1
      change sets.val[i.val].id.val ≤ 0 at low
      omega
    have pos : 0 < sets.val[i.val].id.val := by
      change ¬ sets.val[i.val].id.val ≤ 0 at low; omega
    obtain ⟨b, sorted, rising⟩ := rising_total sets.val[i.val].keys
    simp only [low, ↓reduceIte, sorted, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, fun good => by simpa using rising.mpr (good.1 _ mem).2⟩
    | true =>
    obtain ⟨c, unused, fresh⟩ := unused_total sets i more
    simp only [↓reduceIte, unused, bind_ok]
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, rfl, fun good => ?_⟩
      have all := fresh.mpr fun j hj same => by
        have := (List.pairwise_iff_getElem.mp good.2) j i.val (by simp; omega) (by simpa using more) hj
        simp at this
        exact this same
      cases all
    | true =>
      obtain ⟨j, add, next⟩ := one_more i more fits
      simp only [↓reduceIte, add, bind_ok]
      refine ⟨_, rfl, ⟨by omega, ?_⟩, by omega⟩
      rw [next, List.take_succ_eq_append_getElem more]
      refine ⟨fun s hs => ?_, ?_⟩
      · rcases List.mem_append.mp hs with old | new
        · exact before.1 s old
        · cases List.mem_singleton.mp new; exact ⟨pos, rising.mp rfl⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨before.2, by simp, ?_⟩
        intro a ha b hb same
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
        obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hs
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        exact fresh.mp rfl k (by omega) (same.trans hb)
  · have h : ¬ i < Slice.len sets := by change ¬ i.val < (Slice.len sets).val; simpa using more
    simp only [h, ↓reduceIte]
    rw [List.take_of_length_le (by omega)] at before
    exact ⟨_, rfl, before⟩

theorem table_exact (sets : Slice context.KeySet) (r : Answer Unit) :
    context.codec.validate_response_key_sets sets = .ok r ↔ TableChecked sets.val r :=
  exact_of (table_total sets) (sole_table _) r

end AuthzProof.ContextWire

#print axioms AuthzProof.ContextWire.table_exact
