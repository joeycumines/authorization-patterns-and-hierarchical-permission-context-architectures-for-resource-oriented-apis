module
public import AuthzProof.GuardsExact

/-! One segment of a mask path in one message type, and with it the whole law of the guards a write
    triggers (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsSelect
open Triple GuardRules RequestTree GuardsSplit GuardsStand GuardsWrite GuardsBack GuardsRun GuardsExact
open GuardsTotal (Members)

theorem holds_eq {ms : List Members} {i k m m'} (h : Holds ms i k m) (h' : Holds ms i k m') : m = m' := by
  obtain ⟨v, e, x⟩ := h; obtain ⟨v', e', x'⟩ := h'
  rw [e] at e'; cases e'; rw [x] at x'; exact Option.some.inj x'

section
variable {ms : List Members} {clears : Bool} {t : Str} {A : Place → Prop} {i k : Nat} {m : descriptor.WriteField} (held : Holds ms i k m)
include held

theorem naming_iff : Naming ms t i k ↔ Names t m :=
  ⟨fun ⟨_, h, n⟩ => holds_eq held h ▸ n, fun n => ⟨m, held, n⟩⟩
theorem passing_iff : Passing ms clears t A i k ↔ (Names t m ∧ m.excluded = false) ∧
    ((clears = true ∧ ∃ other, Clears ms i k other) ∨ On A m) :=
  ⟨fun ⟨_, ⟨h, n⟩, x⟩ => by cases holds_eq held h; exact ⟨n, x⟩, fun ⟨n, x⟩ => ⟨m, ⟨held, n⟩, x⟩⟩
theorem records_iff {j} : Records ms clears t A i k j ↔ (Names t m ∧ m.excluded = false) ∧
    ((clears = true ∧ Clears ms i k j) ∨ (j = k ∧ On A m)) :=
  ⟨fun ⟨_, ⟨h, n⟩, x⟩ => by cases holds_eq held h; exact ⟨n, x⟩, fun ⟨n, x⟩ => ⟨m, ⟨held, n⟩, x⟩⟩
theorem empties_iff {j} : Empties ms clears t i k j ↔ (Names t m ∧ m.excluded = false) ∧
    clears = true ∧ ∃ other, Emptied ms i k other j :=
  ⟨fun ⟨_, ⟨h, n⟩, x⟩ => by cases holds_eq held h; exact ⟨n, x⟩, fun ⟨n, x⟩ => ⟨m, ⟨held, n⟩, x⟩⟩
end

/-- What the members before the `k`th have done. -/
structure Sofar (ms : List Members) (clears : Bool) (t : Str) (A : Place → Prop) (i k : Nat)
    (w w' : guards.Written) (named writes : Bool) : Prop where
  named : named = true ↔ Before k (Naming ms t i)
  writes : writes = true ↔ Before k (Passing ms clears t A i)
  grew : Grew (fun i' j => i' = i ∧ Before k fun a => Records ms clears t A i a j) (fun j => Before k fun a => Empties ms clears t i a j) w w'

theorem Sofar.more {ms clears t A i k w w' w'' named writes named' writes' m} (h : Sofar ms clears t A i k w w' named writes)
    (held : Holds ms i k m) (n : named' = true ↔ named = true ∨ Names t m)
    (p : writes' = true ↔ writes = true ∨ (Names t m ∧ m.excluded = false) ∧ ((clears = true ∧ ∃ other, Clears ms i k other) ∨ On A m))
    (g : Grew (fun i' j => i' = i ∧ (Names t m ∧ m.excluded = false) ∧ ((clears = true ∧ Clears ms i k j) ∨ (j = k ∧ On A m)))
      (fun j => (Names t m ∧ m.excluded = false) ∧ clears = true ∧ ∃ other, Emptied ms i k other j) w' w'') :
    Sofar ms clears t A i (k + 1) w w'' named' writes' where
  named := by rw [n, h.named, before_more, naming_iff held]
  writes := by rw [p, h.writes, before_more, passing_iff held]
  grew := (h.grew.trans g).same (fun i' j => by rw [← and_or_left, before_more, records_iff held])
    fun j => by rw [before_more, empties_iff held]

theorem writes_in_any (sh : descriptor.Shape) (clears : Bool) : Stepwise sh clears := by
  intro i t after w
  have one := names_any
  have two := clear_siblings_any sh
  have three := continues_any
  have four := add_field_any
  have walk := fun (v : Members) (here : sh.messages.val[i.val]? = some v) => loop_partial
    (body := fun (s : guards.Written × Bool × Bool × Std.Usize) =>
      guards.Shape.writes_in_loop.body sh i t after clears s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => Sofar sh.messages.val clears t (At after) i.val s.2.2.2.val w s.1 s.2.1 s.2.2.1)
    (fun r => (r.2.1 = true ↔ ∃ k, Naming sh.messages.val t i.val k) ∧
      (r.2.2 = true ↔ ∃ k, Passing sh.messages.val clears t (At after) i.val k) ∧
      Grew (fun i' j => i' = i.val ∧ ∃ k, Records sh.messages.val clears t (At after) i.val k j)
        (fun j => ∃ k, Empties sh.messages.val clears t i.val k j) w r.1)
    (by
      rintro ⟨w', named, writes, k⟩ sofar
      dsimp only at sofar ⊢
      have at_i : ∀ v', sh.messages.val[i.val]? = some v' → v' = v := fun v' e => by rw [here] at e; exact (Option.some.inj e).symm
      have onward : ∀ (k' : Std.Usize) m named' writes' w'', k'.val = k.val + 1 → v.val[k.val]? = some m → _ → _ → _ →
          Sofar sh.messages.val clears t (At after) i.val k'.val w w'' named' writes' := fun k' m named' writes' w'' e at_k n p g =>
        e ▸ sofar.more (m := m) ⟨v, here, at_k⟩ n p g
      have all : ¬ k.val < v.val.length → ∀ P : Nat → Prop, (∀ a, P a → ∃ m, Holds sh.messages.val i.val a m) → (Before k.val P ↔ ∃ a, P a) := by
        intro over P inside
        refine ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, ?_, h⟩⟩
        obtain ⟨_, _, e, x⟩ := inside a h
        rw [here] at e; cases e
        have := (List.getElem?_eq_some_iff.mp x).1; omega
      unfold guards.Shape.writes_in_loop.body
      values [one, two, three, four]
      all_goals obtain rfl := at_i _ ‹_›
      all_goals first
        | (refine onward _ _ _ _ _ ‹_ = k.val + 1› (by assumption) ?_ ?_ ⟨fun i' j => ?_, fun j => ?_⟩ <;>
            grind [Grew.fields, Grew.whole])
        | (have cleared := (‹_ ∧ Grew ..›).2
           have added := ‹Grew _ (fun _ => False) _ _›
           refine onward _ _ _ _ _ ‹_ = k.val + 1› (by assumption) ?_ ?_ ((cleared.trans added).same (fun i' j => ?_) fun j => ?_) <;> grind)
        | (have over := all (by
             intro less
             exact ‹¬ k < _› ((Primitives.uscalar_lt_iff ..).mpr (by simpa +zetaDelta using less)))
           refine ⟨sofar.named.trans (over _ fun _ ⟨m, h, _⟩ => ⟨m, h⟩), sofar.writes.trans (over _ fun _ ⟨m, h, _⟩ => ⟨m, h.1⟩),
             sofar.grew.same (fun i' j => and_congr_right fun _ => over _ fun _ ⟨m, h, _⟩ => ⟨m, h.1⟩) fun j => over _ fun _ ⟨m, h, _⟩ => ⟨m, h.1⟩⟩))
    (w, false, false, ⟨0, by decide⟩)
    ⟨by simp [before_zero], by simp [before_zero], .none (fun _ _ h => before_zero h.2) (fun _ => before_zero) _⟩
  unfold guards.Shape.writes_in guards.Shape.writes_in_loop
  by_cases here : ∃ v, sh.messages.val[i.val]? = some v
  · obtain ⟨v, here⟩ := here
    have all := walk v here
    values [all]
    all_goals
      obtain ⟨n, p, g⟩ := ‹_ ∧ _ ∧ Grew ..›
      refine ⟨?_, g⟩
      simp_all [Back]
    rw [← Bool.not_eq_true, n, not_exists]
  · have none := loop_partial
      (body := fun (s : guards.Written × Bool × Bool × Std.Usize) =>
        guards.Shape.writes_in_loop.body sh i t after clears s.1 s.2.1 s.2.2.1 s.2.2.2)
      (fun _ => True) (fun _ => False)
      (by
        rintro ⟨w', named, writes, k⟩ _
        unfold guards.Shape.writes_in_loop.body
        values
        all_goals exact (here ⟨_, ‹_›⟩).elim)
      (w, false, false, ⟨0, by decide⟩) trivial
    values [none]
    all_goals contradiction

/-- **Exactness.** A write over a grounded shape triggers the guards on the fields it writes, and no others. -/
theorem select_exact (wr : descriptor.Writer) (shared : Option (alloc.vec.Vec Str)) (s : guards.Selection)
    (good : GuardsTotal.Grounded wr.shape.messages.val) (short : ∀ m ∈ shared, GuardsTotal.Short m.val)
    (fits : GuardsTotal.Fitting s) :
    ∃ b r, guards.Writer.read_batch_mask wr shared = .ok b ∧ guards.Writer.select wr s b = .ok r ∧
      Triggered wr (s.asked shared) r :=
  GuardsExact.select_exact wr (writes_in_any wr.shape) shared s good short fits

/-- **Both directions.** Over a grounded shape a write has one right answer, and that is what `select` returns. -/
theorem select_iff (wr : descriptor.Writer) (shared : Option (alloc.vec.Vec Str)) (s : guards.Selection)
    (good : GuardsTotal.Grounded wr.shape.messages.val) (short : ∀ m ∈ shared, GuardsTotal.Short m.val)
    (fits : GuardsTotal.Fitting s) {b} (read : guards.Writer.read_batch_mask wr shared = .ok b) (r : guards.Writes) :
    guards.Writer.select wr s b = .ok r ↔ Triggered wr (s.asked shared) r := by
  obtain ⟨b', r', read', e, h⟩ := select_exact wr shared s good short fits
  cases read.symm.trans read'
  exact ⟨fun h' => by rw [e] at h'; cases h'; exact h, fun h' => by rw [e, h.unique h']⟩

#print axioms select_exact
#print axioms select_iff

end AuthzProof.GuardsSelect
