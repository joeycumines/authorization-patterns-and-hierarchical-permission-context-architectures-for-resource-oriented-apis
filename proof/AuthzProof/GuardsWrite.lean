module
public import AuthzProof.GuardsStand

/-! What one mask path writes (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsWrite
open Triple GuardRules RequestTree GuardsSplit GuardsStand
open GuardsTotal (Members)

/-- What is recorded grew by exactly these fields and these whole messages. -/
structure Grew (F : Nat → Nat → Prop) (W : Nat → Prop) (a b : guards.Written) : Prop where
  fields : ∀ i j : Std.Usize, (i, j) ∈ b.fields.val ↔ (i, j) ∈ a.fields.val ∨ F i.val j.val
  whole : ∀ i : Std.Usize, i ∈ b.whole.val ↔ i ∈ a.whole.val ∨ W i.val

theorem Grew.same {F W a b G V} (h : Grew F W a b) (f : ∀ i j, F i j ↔ G i j) (w : ∀ i, W i ↔ V i) : Grew G V a b :=
  ⟨fun i j => (h.fields i j).trans (or_congr_right (f ..)), fun i => (h.whole i).trans (or_congr_right (w _))⟩
theorem Grew.none {F : Nat → Nat → Prop} {W : Nat → Prop} (f : ∀ i j, ¬ F i j) (w : ∀ i, ¬ W i) (a) : Grew F W a a :=
  ⟨fun i j => by simp [f], fun i => by simp [w]⟩
theorem Grew.trans {F W G V a b c} (h : Grew F W a b) (g : Grew G V b c) :
    Grew (fun i j => F i j ∨ G i j) (fun i => W i ∨ V i) a c :=
  ⟨fun i j => by rw [g.fields, h.fields, or_assoc], fun i => by rw [g.whole, h.whole, or_assoc]⟩

/-- Something holds of a place before the `k`th. -/
def Before (k : Nat) (P : Nat → Prop) : Prop := ∃ a < k, P a
theorem before_zero {P} : ¬ Before 0 P := by rintro ⟨_, h, _⟩; omega
theorem before_more {k P} : Before (k + 1) P ↔ Before k P ∨ P k := by
  constructor
  · rintro ⟨a, lt, h⟩
    by_cases e : a = k
    · exact .inr (e ▸ h)
    · exact .inl ⟨a, by omega, h⟩
  · rintro (⟨a, lt, h⟩ | h)
    · exact ⟨a, by omega, h⟩
    · exact ⟨k, by omega, h⟩

/-! ## Recording -/

theorem add_field_any (w : guards.Written) (i j : Std.Usize) :
    ⦃⌜True⌝⦄ guards.Written.add_field w i j
    ⦃⇓? r => ⌜Grew (fun i' j' => i' = i.val ∧ j' = j.val) (fun _ => False) w r⌝⦄ := by
  have walk := loop_partial
    (body := fun it => guards.Written.add_field_loop.body w.fields i j it)
    (fun it => (i, j) ∈ w.fields.val ↔ (i, j) ∈ it.remaining)
    (fun r => ∀ x, x ∈ r.val ↔ x ∈ w.fields.val ∨ x = (i, j))
    (by
      intro it inv
      unfold guards.Written.add_field_loop.body
      values <;> grind)
    ⟨w.fields.deref.val⟩ Iff.rfl
  unfold guards.Written.add_field guards.Written.add_field_loop
  values [walk]
  refine ⟨fun a b => ?_, fun a => by simp⟩
  have := ‹∀ x, _› (a, b)
  rw [this, Prod.mk.injEq]
  exact or_congr_right (and_congr ⟨congrArg _, UScalar.val_inj⟩ ⟨congrArg _, UScalar.val_inj⟩)

theorem add_member_any (w : guards.Written) (i j : Std.Usize) (x : descriptor.WriteField) (writable : x.excluded = false) :
    ⦃⌜True⌝⦄ guards.Written.add_member w i j x
    ⦃⇓? r => ⌜Grew (fun i' j' => i' = i.val ∧ j' = j.val) (fun k => ∃ c, x.child = some c ∧ c.val = k) w r⌝⦄ := by
  have one := add_field_any
  have two := insert_index_any
  unfold guards.Written.add_member
  values [one, two]
  · exact absurd ‹_› (by simp [writable])
  · have none := ‹x.child = _›
    exact Grew.same ‹_› (fun _ _ => Iff.rfl) fun k => by simp [none]
  · have child := ‹x.child = _›
    have grew := ‹Grew _ _ _ _›
    refine ⟨grew.fields, fun k => ?_⟩
    have put := ‹∀ y : Std.Usize, y ∈ _ ↔ _›
    rw [put k, grew.whole, or_false, child]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro rfl; exact ⟨_, rfl, rfl⟩
    · rintro ⟨c, e, h⟩; cases e; exact (UScalar.val_inj h).symm

theorem in_oneof_any (x : descriptor.WriteField) (g : Str) :
    ⦃⌜True⌝⦄ guards.in_oneof x g ⦃⇓? r => ⌜r = true ↔ x.oneof = some g⌝⦄ := by
  unfold guards.in_oneof
  values
  all_goals simp_all

/-! ## Fields of a oneof -/

theorem clears_iff {ms : List Members} {i at_ other : Nat} {v : Members} {m o : descriptor.WriteField} {g : Str}
    (here : ms[i]? = some v) (named : v.val[at_]? = some m) (group : m.oneof = some g) (there : v.val[other]? = some o) :
    Clears ms i at_ other ↔ other ≠ at_ ∧ o.excluded = false ∧ o.oneof = some g := by
  constructor
  · rintro ⟨ne, m', o', g', ⟨_, e, h⟩, ⟨_, e', h'⟩, a, b, c⟩
    rw [here] at e e'; cases e; cases e'
    rw [named] at h; rw [there] at h'; cases h; cases h'
    rw [group] at a; cases a
    exact ⟨ne, c, b⟩
  · rintro ⟨ne, c, b⟩
    exact ⟨ne, m, o, g, ⟨v, here, named⟩, ⟨v, here, there⟩, group, b, c⟩

theorem clears_inside {ms : List Members} {i at_ other : Nat} {v : Members} (here : ms[i]? = some v)
    (h : Clears ms i at_ other) : other < v.val.length := by
  obtain ⟨_, _, _, _, _, ⟨_, e, h⟩, _⟩ := h
  rw [here] at e; cases e
  exact (List.getElem?_eq_some_iff.mp h).1

theorem ungrouped {ms : List Members} {i at_ other : Nat} {v : Members} {m : descriptor.WriteField}
    (here : ms[i]? = some v) (named : v.val[at_]? = some m) (none : m.oneof = none) : ¬ Clears ms i at_ other := by
  rintro ⟨_, m', _, g, ⟨_, e, h⟩, _, group, _⟩
  rw [here] at e; cases e
  rw [named] at h; cases h
  rw [none] at group; cases group

/-- The messages that fields cleared by setting `at_` hold. -/
def Emptied (ms : List Members) (i at_ other j : Nat) : Prop :=
  Clears ms i at_ other ∧ ∃ o c, Holds ms i other o ∧ o.child = some c ∧ c.val = j

theorem clear_siblings_any (sh : descriptor.Shape) (i at_ : Std.Usize) (w : guards.Written) :
    ⦃⌜True⌝⦄ guards.Shape.clear_siblings sh i at_ w
    ⦃⇓? r => ⌜(r.1 = true ↔ ∃ other, Clears sh.messages.val i.val at_.val other) ∧
      Grew (fun i' j => i' = i.val ∧ Clears sh.messages.val i.val at_.val j)
        (fun j => ∃ other, Emptied sh.messages.val i.val at_.val other j) w r.2⌝⦄ := by
  have one := add_member_any
  have two := in_oneof_any
  have walk := fun (g : Str) (h : ∃ v m, sh.messages.val[i.val]? = some v ∧ v.val[at_.val]? = some m ∧ m.oneof = some g) => loop_partial
    (body := fun (s : guards.Written × Bool × Std.Usize) =>
      guards.Shape.clear_siblings_loop.body sh.messages i at_ g s.1 s.2.1 s.2.2)
    (fun s => (s.2.1 = true ↔ Before s.2.2.val fun other => Clears sh.messages.val i.val at_.val other) ∧
      Grew (fun i' j => i' = i.val ∧ Before s.2.2.val fun other => other = j ∧ Clears sh.messages.val i.val at_.val other)
        (fun j => Before s.2.2.val fun other => Emptied sh.messages.val i.val at_.val other j) w s.1)
    (fun r => (r.1 = true ↔ ∃ other, Clears sh.messages.val i.val at_.val other) ∧
      Grew (fun i' j => i' = i.val ∧ Clears sh.messages.val i.val at_.val j)
        (fun j => ∃ other, Emptied sh.messages.val i.val at_.val other j) w r.2)
    (by
      rintro ⟨w', cleared, k⟩ ⟨flag, grew⟩
      obtain ⟨v, m, here, named, group⟩ := h
      dsimp only at flag grew ⊢
      have clears := fun other o => clears_iff (other := other) (o := o) here named group
      have stay : ∀ k' : Std.Usize, k'.val = k.val + 1 → ¬ Clears sh.messages.val i.val at_.val k.val →
          (cleared = true ↔ Before k'.val fun other => Clears sh.messages.val i.val at_.val other) ∧
          Grew (fun i' j => i' = i.val ∧ Before k'.val fun other => other = j ∧ Clears sh.messages.val i.val at_.val other)
            (fun j => Before k'.val fun other => Emptied sh.messages.val i.val at_.val other j) w w' := by
        intro k' e no
        rw [e]
        exact ⟨by rw [flag, before_more]; simp [no], grew.same (fun i' j => by rw [before_more]; simp [no])
          fun j => by rw [before_more]; simp [Emptied, no]⟩
      have more : ∀ (k' : Std.Usize) o w'', k'.val = k.val + 1 → Clears sh.messages.val i.val at_.val k.val → v.val[k.val]? = some o →
          Grew (fun i' j' => i' = i.val ∧ j' = k.val) (fun j => ∃ c, o.child = some c ∧ c.val = j) w' w'' →
          (Before k'.val fun other => Clears sh.messages.val i.val at_.val other) ∧
          Grew (fun i' j => i' = i.val ∧ Before k'.val fun other => other = j ∧ Clears sh.messages.val i.val at_.val other)
            (fun j => Before k'.val fun other => Emptied sh.messages.val i.val at_.val other j) w w'' := by
        intro k' o w'' e yes there g
        rw [e]
        refine ⟨before_more.mpr (.inr yes), (grew.trans g).same (fun i' j => ?_) fun j => ?_⟩
        · rw [before_more, and_or_left]; simp [yes, eq_comm]
        · rw [before_more]
          refine or_congr_right ⟨fun ⟨c, h, e⟩ => ⟨yes, o, c, ⟨v, here, there⟩, h, e⟩, ?_⟩
          rintro ⟨_, o', c, ⟨v', h, h'⟩, x⟩
          rw [here] at h; cases h; rw [there] at h'; cases h'
          exact ⟨c, x⟩
      have done : ¬ k.val < v.val.length → ∀ P : Nat → Prop, (∀ a, P a → a < v.val.length) → (Before k.val P ↔ ∃ a, P a) :=
        fun over P inside => ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, by have := inside a h; omega, h⟩⟩
      have inside := fun a => clears_inside (other := a) (at_ := at_.val) here
      have at_k : ∀ v', sh.messages.val[i.val]? = some v' → v' = v := fun v' e => by rw [here] at e; exact (Option.some.inj e).symm
      unfold guards.Shape.clear_siblings_loop.body
      values [one, two]
      all_goals obtain rfl := at_k _ ‹_›
      · exact stay _ ‹_› (by rw [clears _ _ ‹_›]; simp [*])
      · simpa using ‹¬ _ = true›
      · have other : k.val ≠ at_.val := fun e => by simp [UScalar.val_inj e] at *
        obtain ⟨a, b⟩ := more _ _ _ ‹_› ((clears _ _ ‹_›).mpr ⟨other, by simpa using ‹¬ descriptor.WriteField.excluded _ = true›, (‹_ ↔ _›).mp ‹_›⟩) ‹_› ‹_›
        exact ⟨by simpa using a, b⟩
      · exact stay _ ‹_› (by rw [clears _ _ ‹_›]; exact fun h => ‹¬ _ = true› (‹(_ = true) ↔ descriptor.WriteField.oneof _ = _›.mpr h.2.2))
      · exact stay _ ‹_› (by rw [clears _ _ ‹_›]; exact fun h => h.1 (congrArg UScalar.val (by simpa using ‹¬ (k != at_) = true›)))
      · have done := done (by
          have := ‹¬ k < _›; rw [Primitives.uscalar_lt_iff] at this; simpa +zetaDelta using this)
        refine ⟨flag.trans (done _ inside), grew.same (fun i' j => and_congr_right fun _ => ?_) fun j => done _ fun a h => inside a h.1⟩
        rw [done _ fun a h => inside a h.2]; simp)
    (w, false, ⟨0, by decide⟩)
    ⟨by simp [before_zero], .none (fun _ _ h => before_zero h.2) (fun _ => before_zero) _⟩
  unfold guards.Shape.clear_siblings guards.Shape.clear_siblings_loop
  values [walk]
  · have never := fun other => ungrouped (other := other) ‹_› ‹_› ‹_›
    exact ⟨by simp [never], .none (fun _ j h => never j h.2) (fun _ ⟨_, h⟩ => never _ h.1) _⟩
  · exact fun h => ⟨_, _, ‹_›, h, ‹_›⟩

end AuthzProof.GuardsWrite
