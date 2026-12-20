module
public import AuthzProof.GuardsWrite

/-! Walking a mask path back from its end: what each field it names records, and how that adds up to
    what the path writes (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsBack
open Triple GuardRules RequestTree GuardsSplit GuardsStand GuardsWrite
open GuardsTotal (Members)

/-- The rest of a path writes something through this field, given the places `A` it can write from. -/
def On (A : Place → Prop) (m : guards.Member) : Prop := m.child = none ∨ ∃ c, m.child = some c ∧ A (into m c)

section
variable (ms : List Members) (clears : Bool) (t : name.Text) (A : Place → Prop)

/-- The segment sets field `k` of message type `i`. -/
def Sets (i k : Nat) (m : guards.Member) : Prop := Holds ms i k m ∧ Names t m ∧ m.output_only = false

def Naming (i k : Nat) : Prop := ∃ m, Holds ms i k m ∧ Names t m
def Passing (i k : Nat) : Prop :=
  ∃ m, Sets ms t i k m ∧ ((clears = true ∧ ∃ other, Clears ms i k other) ∨ On A m)
def Records (i k j : Nat) : Prop := ∃ m, Sets ms t i k m ∧ ((clears = true ∧ Clears ms i k j) ∨ (j = k ∧ On A m))
def Empties (i k j : Nat) : Prop := ∃ m, Sets ms t i k m ∧ clears = true ∧ ∃ other, Emptied ms i k other j

/-- The places from which the segment, and then the rest of the path, write something. -/
def Back : Place → Prop
  | .message i => (∃ k, Passing ms clears t A i k) ∨ ¬ ∃ k, Naming ms t i k
  | .element i => A (.message i)
end

theorem Holds.eq {ms i k a b} (h : Holds ms i k a) (g : Holds ms i k b) : a = b := by
  obtain ⟨v, e, h⟩ := h; obtain ⟨v', e', g⟩ := g
  rw [e] at e'; cases e'; rw [h] at g; exact Option.some.inj g

theorem writes_nil {ms clears p} : Writes ms clears [] p := .ends
theorem writes_element {ms clears t rest i} : Writes ms clears (t :: rest) (.element i) ↔ Writes ms clears rest (.message i) :=
  ⟨fun h => by cases h; assumption, .key⟩

/-- Stepping back is right wherever the path stands, if it was right one segment later. -/
theorem back_iff {ms clears t rest before} {A : Place → Prop}
    (right : ∀ q, A q ↔ Stands ms (before ++ [t]) q ∧ Writes ms clears rest q) {p} (here : Stands ms before p) :
    Back ms clears t A p ↔ Writes ms clears (t :: rest) p := by
  cases p with
  | element i => rw [writes_element, Back, right]; exact and_iff_right (.next here .key)
  | message i =>
    have into_iff : ∀ {k m c}, Holds ms i k m → Names t m → m.child = some c → (A (into m c) ↔ Writes ms clears rest (into m c)) :=
      fun h n e => (right _).trans (and_iff_right (.next here (.field h n e)))
    constructor
    · rintro (⟨k, m, ⟨h, n, w⟩, ⟨c, other, o⟩ | none | ⟨c, e, a⟩⟩ | none)
      · exact .sibling c h n w o
      · exact .leaf h n w none
      · exact .through h n w e ((into_iff h n e).mp a)
      · exact .unknown fun k m h n => none ⟨k, m, h, n⟩
    · intro h
      cases h with
      | unknown none => exact .inr fun ⟨k, m, h, n⟩ => none k m h n
      | sibling c h n w o => exact .inl ⟨_, _, ⟨h, n, w⟩, .inl ⟨c, _, o⟩⟩
      | leaf h n w e => exact .inl ⟨_, _, ⟨h, n, w⟩, .inr (.inl e)⟩
      | through h n w e r => exact .inl ⟨_, _, ⟨h, n, w⟩, .inr (.inr ⟨_, e, (into_iff h n e).mpr r⟩)⟩

/-! ## What the segments from some point on record -/

/-- Split so that the first segment after `before` is the one that records. -/
def From (ts : List name.Text) (n : Nat) (P : List name.Text → name.Text → List name.Text → Prop) : Prop :=
  ∃ before t after, ts = before ++ t :: after ∧ n ≤ before.length ∧ P before t after

theorem from_end {ts P} : ¬ From ts ts.length P := by
  rintro ⟨b, t, a, e, le, _⟩
  rw [e] at le; simp at le; omega

theorem from_back {ts : List name.Text} {n t P} (at_n : ts[n]? = some t) :
    From ts n P ↔ From ts (n + 1) P ∨ P (ts.take n) t (ts.drop (n + 1)) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp at_n
  have split : ts = ts.take n ++ t :: ts.drop (n + 1) := by rw [← e, List.getElem_cons_drop, List.take_append_drop]
  constructor
  · rintro ⟨b, u, a, h, le, p⟩
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact .inl ⟨b, u, a, h, lt, p⟩
    · refine .inr ?_
      have : t = u ∧ ts.take b.length = b ∧ ts.drop (b.length + 1) = a := by
        subst h; simp at at_n; refine ⟨at_n.symm, by simp, ?_⟩
        rw [List.drop_append]; simp
      rw [this.1, this.2.1, this.2.2]; exact p
  · rintro (⟨b, u, a, h, le, p⟩ | p)
    · exact ⟨b, u, a, h, by omega, p⟩
    · exact ⟨_, _, _, split, by simp; omega, p⟩

section
variable (ms : List Members) (clears : Bool)
def FieldAt (i j : Nat) (before : List name.Text) (t : name.Text) (after : List name.Text) : Prop :=
  Stands ms before (.message i) ∧ ∃ k, Records ms clears t (fun q => Writes ms clears after q) i k j
def EmptyAt (j : Nat) (before : List name.Text) (t : name.Text) (_ : List name.Text) : Prop :=
  ∃ i, Stands ms before (.message i) ∧ ∃ k, Empties ms clears t i k j
end

theorem fields_all {ms clears ts i j} : From ts 0 (FieldAt ms clears i j) ↔ Named ms clears ts i j ∨ Cleared ms clears ts i j := by
  constructor
  · rintro ⟨b, t, a, e, _, s, k, m, ⟨h, n, w⟩, ⟨c, o⟩ | ⟨rfl, on⟩⟩
    · exact .inr ⟨c, b, t, a, k, m, e, s, h, n, w, o⟩
    · exact .inl ⟨b, t, a, m, e, s, h, n, w, on⟩
  · rintro (⟨b, t, a, m, e, s, h, n, w, on⟩ | ⟨c, b, t, a, k, m, e, s, h, n, w, o⟩)
    · exact ⟨b, t, a, e, Nat.zero_le _, s, j, m, ⟨h, n, w⟩, .inr ⟨rfl, on⟩⟩
    · exact ⟨b, t, a, e, Nat.zero_le _, s, k, m, ⟨h, n, w⟩, .inl ⟨c, o⟩⟩

theorem empties_all {ms clears ts j} : From ts 0 (EmptyAt ms clears j) ↔
    ∃ k at_ m c, Cleared ms clears ts k at_ ∧ Holds ms k at_ m ∧ m.child = some c ∧ c.val = j := by
  constructor
  · rintro ⟨b, t, a, e, _, i, s, k, m, ⟨h, n, w⟩, c, other, o, x, y, g, z, v⟩
    exact ⟨i, other, x, y, ⟨c, b, t, a, k, m, e, s, h, n, w, o⟩, g, z, v⟩
  · rintro ⟨i, other, x, y, ⟨c, b, t, a, k, m, e, s, h, n, w, o⟩, g, z, v⟩
    exact ⟨b, t, a, e, Nat.zero_le _, i, s, k, m, ⟨h, n, w⟩, c, other, o, x, y, g, z, v⟩

/-- Only places the path reaches matter to what a field records. -/
theorem records_same {ms clears t rest before i k j} {A : Place → Prop}
    (right : ∀ q, A q ↔ Stands ms (before ++ [t]) q ∧ Writes ms clears rest q) (here : Stands ms before (.message i)) :
    Records ms clears t A i k j ↔ Records ms clears t (fun q => Writes ms clears rest q) i k j := by
  refine exists_congr fun m => and_congr_right fun ⟨h, n, _⟩ => or_congr_right (and_congr_right fun _ => or_congr_right ?_)
  exact exists_congr fun c => and_congr_right fun e => (right _).trans (and_iff_right (.next here (.field h n e)))

end AuthzProof.GuardsBack
