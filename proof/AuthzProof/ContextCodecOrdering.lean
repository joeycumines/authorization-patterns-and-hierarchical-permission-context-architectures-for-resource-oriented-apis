module
public import AuthzProof.ContextWireFraming

/-! Context keys are ordered by UTF-16. The byte comparison permutes only the
    leading bytes spanning the surrogate boundary; continuation bytes retain
    their ordinary order. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

def rank (b : Std.U8) : Nat :=
  if 238 ≤ b.val ∧ b.val ≤ 239 then b.val + 5
  else if 240 ≤ b.val ∧ b.val ≤ 244 then b.val - 2
  else b.val

theorem rank_inj {a b : Std.U8} (h : rank a = rank b) : a = b := by
  apply UScalar.val_inj
  unfold rank at h
  repeat
    first | omega | split at h

@[spec] theorem rank_spec (b : Std.U8) :
    ⦃⌜True⌝⦄ context.utf16_rank b ⦃⇓ out => ⌜out.val = rank b⌝⦄ := by
  unfold context.utf16_rank
  mvcgen <;> try solve | grind [rank, JsonText.u8_size]
  all_goals
    have ne₁ := JsonRules.val_never (n := 238) (b := ‹Std.U8›) (by assumption)
    have ne₂ := JsonRules.val_never (n := 239) (b := ‹Std.U8›) (by assumption)
    grind [rank, JsonText.u8_size]

/-- Lexicographic order after ranking the bytes. The equality constructor
    requires equal bytes, since the rank is injective. -/
inductive KeyCompare : Bytes → Bytes → Ordering → Prop
  | empty : KeyCompare [] [] .eq
  | shortLeft : KeyCompare [] (r :: rs) .lt
  | shortRight : KeyCompare (l :: ls) [] .gt
  | less (first : rank l < rank r) : KeyCompare (l :: ls) (r :: rs) .lt
  | greater (first : rank r < rank l) : KeyCompare (l :: ls) (r :: rs) .gt
  | equalHead (tail : KeyCompare ls rs k) : KeyCompare (b :: ls) (b :: rs) k

theorem KeyCompare.unique {l r a b} (h : KeyCompare l r a) (g : KeyCompare l r b) : a = b := by
  induction h generalizing b with
  | empty | shortLeft | shortRight => cases g; rfl
  | less p | greater p => cases g <;> first | rfl | omega
  | equalHead h ih => cases g <;> first | exact ih ‹_› | omega

private theorem compare_cons {l r : Bytes} {b : Std.U8} {k} :
    KeyCompare (b :: l) (b :: r) k ↔ KeyCompare l r k := by
  constructor
  · intro h; cases h with
    | less n | greater n => omega
    | equalHead rest => exact rest
  · exact .equalHead

private theorem compare_finished {a b : Bytes} {i : Nat}
    (withinA : i ≤ a.length) (withinB : i ≤ b.length)
    (atEnd : a.length ≤ i ∨ b.length ≤ i) :
    KeyCompare (a.drop i) (b.drop i)
      (if a.length < b.length then .lt else if b.length < a.length then .gt else .eq) := by
  by_cases lt : a.length < b.length
  · rw [ite_eq_left lt]
    have nilL : a.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [nilL]
    by_cases also : b.length ≤ i
    · exact False.elim (by omega)
    · rw [List.drop_eq_getElem_cons (Nat.lt_of_not_ge also)]
      exact .shortLeft
  · rw [ite_eq_right lt]
    by_cases gt : b.length < a.length
    · rw [ite_eq_left gt]
      have nilR : b.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [nilR, List.drop_eq_getElem_cons (by omega : i < a.length)]
      exact .shortRight
    · rw [ite_eq_right gt, List.drop_eq_nil_iff.mpr (show a.length ≤ i by omega),
        List.drop_eq_nil_iff.mpr (show b.length ≤ i by omega)]
      exact .empty

private def CompareStep (a b : Bytes) (i : Nat) : ControlFlow Std.Usize Ordering → Prop
  | .done order => KeyCompare (a.drop i) (b.drop i) order
  | .cont j => j.val = i + 1 ∧ j.val ≤ a.length ∧ j.val ≤ b.length ∧
      ∀ order, KeyCompare (a.drop i) (b.drop i) order ↔ KeyCompare (a.drop j.val) (b.drop j.val) order

private theorem compare_step (a b : Slice Std.U8) (i : Std.Usize) :
    ⦃⌜i.val ≤ a.val.length ∧ i.val ≤ b.val.length⌝⦄ context.utf16_compare_loop.body a b i
    ⦃⇓ flow => ⌜CompareStep a.val b.val i.val flow⌝⦄ := by
  have szA := a.bound
  unfold context.utf16_compare_loop.body
  mvcgen
  all_goals try solve | grind [CompareStep]
  all_goals simp only [CompareStep]
  all_goals solve
    | (rw [JsonRules.cons_at ‹a.val[i.val]? = some _›, JsonRules.cons_at ‹b.val[i.val]? = some _›]
       exact .less (by grind))
    | (rw [JsonRules.cons_at ‹a.val[i.val]? = some _›, JsonRules.cons_at ‹b.val[i.val]? = some _›]
       apply KeyCompare.greater
       have distinct : ∀ x y : Std.U8, (x != y) = true → rank x ≠ rank y :=
         fun _ _ ne => mt rank_inj (bne_iff_ne.mp ne)
       grind)
    | (rename_i l ha r ne hb j hj
       have same : l = r := by simpa using ne
       refine ⟨hj, by grind, by grind, fun o => ?_⟩
       rw [hj, JsonRules.cons_at ha, JsonRules.cons_at hb, same]
       exact compare_cons)
    | (have finished := compare_finished (a := a.val) (b := b.val) (i := i.val)
         (by grind) (by grind) (by grind)
       split at finished <;> (try split at finished) <;> first | exact finished | grind)

@[spec] theorem utf16_compare_spec (left right : Str) :
    ⦃⌜True⌝⦄ context.utf16_compare left right
    ⦃⇓ r => ⌜KeyCompare left.bytes.val right.bytes.val r⌝⦄ := by
  have walk : ⦃⌜True⌝⦄ context.utf16_compare_loop left.bytes right.bytes ⟨0, by decide⟩
      ⦃⇓ r => ⌜KeyCompare left.bytes.val right.bytes.val r⌝⦄ :=
    loop_total
      (fun i => i.val ≤ left.bytes.val.length ∧ i.val ≤ right.bytes.val.length ∧
        ∀ o, KeyCompare (left.bytes.val.drop i.val) (right.bytes.val.drop i.val) o ↔
             KeyCompare left.bytes.val right.bytes.val o)
      (fun i => left.bytes.val.length - i.val) _
      (by
        rintro i ⟨a, b, prior⟩
        refine total_iff.mpr fun _ => ?_
        obtain ⟨flow, eq, step⟩ := total (compare_step left.bytes right.bytes i) ⟨a,b⟩
        refine ⟨flow, eq, ?_⟩
        cases flow with
        | done order => exact (prior order).mp step
        | cont j =>
          obtain ⟨next, a', b', same⟩ := step
          exact ⟨⟨a', b', fun o => (same o).symm.trans (prior o)⟩, by omega⟩)
      _ (by simp) (by simp only [LoopBound.steps]; have := left.bytes.bound; omega)
  unfold context.utf16_compare
  simp only [core.str.Str.as_bytes_eq_ok, bind_ok]
  exact walk

theorem utf16_compare_exact (left right : Str) (order : Ordering) :
    context.utf16_compare left right = .ok order ↔ KeyCompare left.bytes.val right.bytes.val order := by
  obtain ⟨found, eq, reading⟩ := total (utf16_compare_spec left right) trivial
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ reading, reading.unique⟩

end AuthzProof.ContextWire
