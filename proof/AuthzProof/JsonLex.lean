module
public import AuthzProof.JsonGrammar
public import AuthzProof.Json
public import AuthzProof.Follow

/-! The parser steps over exactly the spaces and digits of the grammar, and reads the signs and exponent of a number by it. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRules
open Triple

private theorem at_any (bytes : Slice Std.U8) (i : Std.Usize) :
    ⦃⌜True⌝⦄ Slice.index_usize bytes i ⦃⇓? b => ⌜bytes.val[i.val]? = some b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨inside, rfl⟩ := Slice.index_usize_eq_ok_iff.mp e
    exact List.getElem?_eq_getElem inside

private theorem add_any (a b : Std.Usize) :
    ⦃⌜True⌝⦄ (a + b : Result Std.Usize) ⦃⇓? c => ⌜c.val = a.val + b.val⌝⦄ :=
  partial_iff.mpr fun _ _ e => UScalar.add_eq_ok_iff.mp e

/-! ## Places in the text -/

theorem cons_at {l : Bytes} {i : Nat} {b} (h : l[i]? = some b) : l.drop i = b :: l.drop (i + 1) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h; exact List.drop_eq_getElem_cons lt

theorem digits_le (l : Bytes) : (digits l).length ≤ l.length := (List.dropWhile_suffix _).length_le
theorem trim_le (l : Bytes) : (trim l).length ≤ l.length := (List.dropWhile_suffix _).length_le

theorem digits_hit {b l} (h : Digit b) : digits (b :: l) = digits l := by simp [digits, h]
theorem digits_miss {b l} (h : ¬ Digit b) : digits (b :: l) = b :: l := by simp [digits, h]
theorem trim_hit {b l} (h : Space b) : trim (b :: l) = trim l := by simp [trim, h]
theorem trim_miss {b l} (h : ¬ Space b) : trim (b :: l) = b :: l := by simp [trim, h]

/-- `j` is where the reading that started at `i` stopped. -/
structure Went (l : Bytes) (i j : Nat) (rest : Bytes) : Prop where
  on : i ≤ j
  inside : i ≤ l.length → j ≤ l.length
  left : l.drop j = rest

theorem Went.same {l i j rest} (w : Went l i j rest) (h : i ≤ l.length) : j = i ↔ rest = l.drop i := by
  constructor
  · rintro rfl; exact w.left.symm
  · intro e
    have := congrArg List.length (w.left.trans e)
    have := w.on; have := w.inside h
    simp at *; omega

theorem digits_any (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜True⌝⦄ json.scan_number_loop0 bytes start ⦃⇓? r => ⌜Went bytes.val start.val r.val (digits (bytes.val.drop start.val))⌝⦄ := by
  refine loop_partial (body := fun i => json.scan_number_loop0.body bytes i)
    (fun i => Went bytes.val start.val i.val (bytes.val.drop i.val) ∧
      digits (bytes.val.drop start.val) = digits (bytes.val.drop i.val)) _ ?_ start
    ⟨⟨Nat.le_refl _, id, rfl⟩, rfl⟩
  rintro i ⟨⟨on, inside, _⟩, same⟩
  unfold json.scan_number_loop0.body
  mvcgen [-Triple.slice_index_spec, -Triple.add_spec, at_any, add_any]
  · rename_i lt b lo hi h j hj _
    rw [cons_at h, digits_hit ⟨lo, hi⟩, ← hj] at same
    have lt : i.val < bytes.val.length := ShapeBound.below.mp lt
    exact ⟨⟨by omega, fun _ => by omega, rfl⟩, same⟩
  · rename_i lt b lo hi h _
    exact ⟨on, inside, by rw [same, cons_at h, digits_miss fun d => hi d.2]⟩
  · rename_i lt b lo h _
    exact ⟨on, inside, by rw [same, cons_at h, digits_miss fun d => lo d.1]⟩
  · rename_i lt _
    have lt : ¬ i.val < bytes.val.length := mt ShapeBound.below.mpr lt
    exact ⟨on, inside, by rw [same, List.drop_eq_nil_iff.mpr (by omega)]; rfl⟩

theorem space_any (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜True⌝⦄ json.skip_space bytes start ⦃⇓? r => ⌜Went bytes.val start.val r.val (trim (bytes.val.drop start.val))⌝⦄ := by
  have space : ∀ b, ⦃⌜True⌝⦄ json.is_space b ⦃⇓? r => ⌜r = true ↔ Space b⌝⦄ := fun b => partial_iff.mpr fun _ r e => by
    obtain ⟨_, e', h⟩ := Json.is_space_exact b
    cases e.symm.trans e'; exact h
  unfold json.skip_space
  refine loop_partial (body := fun i => json.skip_space_loop.body bytes i)
    (fun i => Went bytes.val start.val i.val (bytes.val.drop i.val) ∧
      trim (bytes.val.drop start.val) = trim (bytes.val.drop i.val)) _ ?_ start
    ⟨⟨Nat.le_refl _, id, rfl⟩, rfl⟩
  rintro i ⟨⟨on, inside, _⟩, same⟩
  unfold json.skip_space_loop.body
  mvcgen [-Triple.slice_index_spec, -Triple.add_spec, at_any, add_any, space]
  · rename_i lt b h r yes hr j hj _
    rw [cons_at h, trim_hit (hr.mp yes), ← hj] at same
    have lt : i.val < bytes.val.length := ShapeBound.below.mp lt
    exact ⟨⟨by omega, fun _ => by omega, rfl⟩, same⟩
  · rename_i lt b h r no hr _
    exact ⟨on, inside, by rw [same, cons_at h, trim_miss fun d => no (hr.mpr d)]⟩
  · rename_i lt _
    have lt : ¬ i.val < bytes.val.length := mt ShapeBound.below.mpr lt
    exact ⟨on, inside, by rw [same, List.drop_eq_nil_iff.mpr (by omega)]; rfl⟩

/-! ## Numbers -/

/-- Nothing can be read. -/
def Never (P : Bytes → Prop) : Prop := ∀ rest, ¬ P rest

section
variable {l : Bytes}

theorem Sign.unique {P a b} (h : Sign P l a) (k : Sign P l b) : a = b := by
  cases h <;> cases k <;> first | rfl | (rename_i n p; exact (n _ _ rfl p).elim) | (rename_i p n; exact (n _ _ rfl p).elim)
theorem Whole.unique {a b} (h : Whole l a) (k : Whole l b) : a = b := by
  cases h <;> cases k <;> first | rfl | contradiction
theorem Fraction.unique {a b} (h : Fraction l a) (k : Fraction l b) : a = b := by
  cases h <;> cases k <;> first | rfl | (rename_i n p _; exact (n _ _ rfl p).elim) | (rename_i p _ n; exact (n _ _ rfl p).elim)
theorem Exponent.unique {a b} (h : Exponent l a) (k : Exponent l b) : a = b := by
  cases h with
  | none n => cases k with
    | none => rfl
    | some e => rcases e with e | e <;> exact ((n _ _ rfl).elim (by omega))
  | some e s => cases k with
    | none n => rcases e with e | e <;> exact ((n _ _ rfl).elim (by omega))
    | some _ s' => rw [s.unique s']
end

/-! The parts of a number, between places in the text. -/

def SignAt (l : Bytes) (i j : Nat) : Prop := Sign (fun b => b.val = 45) (l.drop i) (l.drop j)
def WholeAt (l : Bytes) (i j : Nat) : Prop := Whole (l.drop i) (l.drop j)
def FractionAt (l : Bytes) (i j : Nat) : Prop := Fraction (l.drop i) (l.drop j)
def MarkAt (l : Bytes) (i j : Nat) : Prop := Sign (fun b => b.val = 43 ∨ b.val = 45) (l.drop i) (l.drop j)
def ExponentAt (l : Bytes) (i j : Nat) : Prop := Exponent (l.drop i) (l.drop j)
def NumberAt (l : Bytes) (i j : Nat) : Prop := Number (l.drop i) (l.drop j)
def NoWhole (l : Bytes) (i : Nat) : Prop := Never (Whole (l.drop i))
def NoFraction (l : Bytes) (i : Nat) : Prop := Never (Fraction (l.drop i))
def NoExponent (l : Bytes) (i : Nat) : Prop := Never (Exponent (l.drop i))
def NoNumber (l : Bytes) (i : Nat) : Prop := Never (Number (l.drop i))
def DigitsAt (l : Bytes) (i j : Nat) : Prop := i ≤ j ∧ (i ≤ l.length → j ≤ l.length) ∧ l.drop j = digits (l.drop i)

section
variable {l : Bytes} {i j k m n : Nat} {b : Std.U8}

theorem off_end (h : ¬ i < l.length) : l.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
theorem head_at (h : l[i]? = some b) {c t} (e : l.drop i = c :: t) : c = b := by rw [cons_at h] at e; cases e; rfl

theorem sign_out (h : ¬ i < l.length) : SignAt l i i := .none fun _ _ e => by rw [off_end h] at e; cases e
theorem sign_none (h : l[i]? = some b) (n : b.val ≠ 45) : SignAt l i i := .none fun _ _ e => head_at h e ▸ n
theorem sign_some (h : l[i]? = some b) (n : b.val = 45) (e : j = i + 1) : SignAt l i j := by
  subst e; rw [SignAt, cons_at h]; exact .some n
theorem mark_out (h : ¬ i < l.length) : MarkAt l i i := .none fun _ _ e => by rw [off_end h] at e; cases e
theorem mark_none (h : l[i]? = some b) (n : b.val ≠ 43) (n' : b.val ≠ 45) : MarkAt l i i :=
  .none fun _ _ e => head_at h e ▸ (by omega)
theorem mark_some (h : l[i]? = some b) (n : b.val = 43 ∨ b.val = 45) (e : j = i + 1) : MarkAt l i j := by
  subst e; rw [MarkAt, cons_at h]; exact .some n

theorem whole_out (h : ¬ i < l.length) : NoWhole l i := by intro r w; rw [off_end h] at w; cases w
theorem whole_bad (h : l[i]? = some b) (n : ¬ (48 ≤ b.val ∧ b.val ≤ 57)) : NoWhole l i := by
  intro r w; rw [cons_at h] at w
  cases w with
  | zero z => exact n (by omega)
  | more d => exact n d
theorem whole_long {c} (h : l[i]? = some b) (z : b.val = 48) (e : j = i + 1) (g : l[j]? = some c)
    (d : 48 ≤ c.val ∧ c.val ≤ 57) : NoWhole l i := by
  subst e; intro r w; rw [cons_at h] at w
  cases w with
  | zero _ no => exact no _ _ (cons_at g) d
  | more _ no => exact no z
theorem whole_end (h : l[i]? = some b) (z : b.val = 48) (e : j = i + 1) (g : ¬ j < l.length) : WholeAt l i j := by
  subst e; rw [WholeAt, cons_at h]; exact .zero z fun _ _ e => by rw [off_end g] at e; cases e
theorem whole_zero {c} (h : l[i]? = some b) (z : b.val = 48) (e : j = i + 1) (g : l[j]? = some c)
    (d : ¬ (48 ≤ c.val ∧ c.val ≤ 57)) : WholeAt l i j := by
  subst e; rw [WholeAt, cons_at h]; exact .zero z fun _ _ e => head_at g e ▸ d
theorem whole_more (h : l[i]? = some b) (d : 49 ≤ b.val ∧ b.val ≤ 57) (e : j = i + 1) (g : DigitsAt l j k) : WholeAt l i k := by
  subst e; rw [WholeAt, cons_at h, g.2.2]; exact .more ⟨by omega, d.2⟩ (by omega)

theorem fraction_out (h : ¬ i < l.length) : FractionAt l i i := .none fun _ _ e => by rw [off_end h] at e; cases e
theorem fraction_none (h : l[i]? = some b) (n : b.val ≠ 46) : FractionAt l i i := .none fun _ _ e => head_at h e ▸ n
theorem moved (g : DigitsAt l j k) (inside : j ≤ l.length) (ne : k ≠ j) : digits (l.drop j) ≠ l.drop j := by
  rw [← g.2.2]; intro e
  have := congrArg List.length e
  have := g.1; have := g.2.1 inside
  simp at *; omega
theorem fraction_some (h : l[i]? = some b) (n : b.val = 46) (e : j = i + 1) (g : DigitsAt l j k) (ne : k ≠ j) : FractionAt l i k := by
  have := (List.getElem?_eq_some_iff.mp h).1
  have m := moved g (by omega) ne
  subst e; rw [FractionAt, cons_at h, g.2.2]; exact .some n m
theorem fraction_bad (h : l[i]? = some b) (n : b.val = 46) (e : j = i + 1) (g : DigitsAt l j j) : NoFraction l i := by
  subst e; intro r w; rw [cons_at h] at w
  cases w with
  | none no => exact no _ _ rfl n
  | some _ ne => exact ne g.2.2.symm

theorem exponent_out (h : ¬ i < l.length) : ExponentAt l i i := .none fun _ _ e => by rw [off_end h] at e; cases e
theorem exponent_none (h : l[i]? = some b) (n : b.val ≠ 101) (n' : b.val ≠ 69) : ExponentAt l i i :=
  .none fun _ _ e => head_at h e ▸ ⟨n, n'⟩
theorem exponent_some (h : l[i]? = some b) (n : b.val = 101 ∨ b.val = 69) (e : j = i + 1) (s : MarkAt l j k) (inside : k ≤ l.length)
    (g : DigitsAt l k m) (ne : m ≠ k) : ExponentAt l i m := by
  have q := moved g inside ne
  subst e; rw [ExponentAt, cons_at h, g.2.2]; exact .some n s q
theorem exponent_bad (h : l[i]? = some b) (n : b.val = 101 ∨ b.val = 69) (e : j = i + 1) (s : MarkAt l j k)
    (g : DigitsAt l k k) : NoExponent l i := by
  subst e; intro r w; rw [cons_at h] at w
  cases w with
  | none no => have := no _ _ rfl; omega
  | some _ s' ne => rw [← s.unique s'] at ne; exact ne g.2.2.symm

theorem number_at (a : SignAt l i j) (b : WholeAt l j k) (c : FractionAt l k m) (d : ExponentAt l m n) : NumberAt l i n :=
  ⟨_, _, _, a, b, c, d⟩
theorem no_whole (a : SignAt l i j) (b : NoWhole l j) : NoNumber l i := by
  rintro r ⟨_, _, _, a', b', _⟩; cases a.unique a'; exact b _ b'
theorem no_fraction (a : SignAt l i j) (b : WholeAt l j k) (c : NoFraction l k) : NoNumber l i := by
  rintro r ⟨_, _, _, a', b', c', _⟩; cases a.unique a'; cases b.unique b'; exact c _ c'
theorem no_exponent (a : SignAt l i j) (b : WholeAt l j k) (c : FractionAt l k m) (d : NoExponent l m) : NoNumber l i := by
  rintro r ⟨_, _, _, a', b', c', d'⟩; cases a.unique a'; cases b.unique b'; cases c.unique c'; exact d _ d'
end

/-- A function that steps over digits. The translation holds one copy of the loop for each way to reach it. -/
abbrev Steps (f : Slice Std.U8 → Std.Usize → Result Std.Usize) : Prop :=
  ∀ bytes start, ⦃⌜True⌝⦄ f bytes start ⦃⇓? r => ⌜DigitsAt bytes.val start.val r.val⌝⦄

theorem steps : Steps json.scan_number_loop0 := fun bytes start =>
  partial_iff.mpr fun _ _ e => have w := of_ok (digits_any bytes start) trivial e; ⟨w.on, w.inside, w.left⟩

/-- What scanning a number must report. -/
def Scanned (l : Bytes) (start : Nat) : core.result.Result Std.Usize json.Error → Prop
  | .Ok j => start < j.val ∧ j.val ≤ l.length ∧ NumberAt l start j.val
  | .Err _ => NoNumber l start

/-- Every result of `x` satisfies `Q`. -/
def Meets {α : Type} (Q : α → Prop) (x : Result α) : Prop := ∀ r, x = .ok r → Q r

namespace Meets
variable {α β : Type} {Q : α → Prop} {bytes : Slice Std.U8} {i : Std.Usize}
theorem ok {r} (h : Q r) : Meets Q (.ok r) := fun _ e => by cases e; exact h
theorem pass {a : β} {k : β → Result α} (h : Meets Q (k a)) : Meets Q (.ok a >>= k) := by rwa [bind_ok]
theorem read {k : Std.U8 → Result α} (h : ∀ b, bytes.val[i.val]? = some b → Meets Q (k b)) :
    Meets Q (Slice.index_usize bytes i >>= k) := fun r e => by
  obtain ⟨b, e', e⟩ := Follow.passed e
  exact h b (of_ok (at_any _ _) trivial e') r e
theorem next {one : 1 < UScalarTy.Usize.size} {k : Std.Usize → Result α} (h : ∀ j, j.val = i.val + 1 → Meets Q (k j)) :
    Meets Q (i + (⟨1, one⟩ : Std.Usize) >>= k) := fun r e => by
  obtain ⟨j, e', e⟩ := Follow.passed e
  exact h j (of_ok (add_any _ _) trivial e') r e
theorem step {f} (hf : Steps f) {k : Std.Usize → Result α} (h : ∀ j, DigitsAt bytes.val i.val j.val → Meets Q (k j)) :
    Meets Q (f bytes i >>= k) := fun r e => by
  obtain ⟨j, e', e⟩ := Follow.passed e
  exact h j (of_ok (hf bytes i) trivial e') r e
theorem cases {p : Prop} [Decidable p] {x y : Result α} (h : p → Meets Q x) (g : ¬ p → Meets Q y) : Meets Q (if p then x else y) := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem cases_bind {p : Prop} [Decidable p] {x y : Result β} {k : β → Result α} (h : p → Meets Q (x >>= k))
    (g : ¬ p → Meets Q (y >>= k)) : Meets Q ((if p then x else y) >>= k) := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem assoc {γ : Type} {x : Result γ} {k : γ → Result β} {k' : β → Result α} (h : Meets Q (x >>= fun a => k a >>= k')) :
    Meets Q ((x >>= k) >>= k') := by rwa [bind_assoc]
end Meets

/-- Walk through a function, one operation at a time. -/
macro "walk" : tactic => `(tactic| repeat' with_reducible first
  | refine Meets.cases (fun _ => ?_) (fun _ => ?_)
  | refine Meets.cases_bind (fun _ => ?_) (fun _ => ?_)
  | refine Meets.assoc ?_
  | refine Meets.pass ?_
  | refine Meets.read (fun _ _ => ?_)
  | refine Meets.next (fun _ _ => ?_)
  | refine Meets.step steps (fun _ _ => ?_)
  | refine Meets.ok ?_
  | split)

theorem val_of {b : Std.U8} {n h} (e : b = ⟨n, h⟩) : b.val = n := by rw [e]
theorem val_not {b : Std.U8} {n h} (e : ¬ b = ⟨n, h⟩) : b.val ≠ n := fun h => e (by cases b; cases h; rfl)
theorem val_never {b : Std.U8} {n} (e : ∀ h, b = ⟨n, h⟩ → False) : b.val ≠ n := fun h => e (h ▸ b.bound) (by cases b; cases h; rfl)

/-- The optional sign of an exponent. -/
theorem mark_block {α : Type} {Q : α → Prop} {bytes : Slice Std.U8} {q : Std.Usize} {k : Std.Usize → Result α}
    (go : ∀ j, MarkAt bytes.val q.val j.val → q.val ≤ j.val → (q.val ≤ bytes.val.length → j.val ≤ bytes.val.length) → Meets Q (k j)) :
    Meets Q (do
      let i8 := Slice.len bytes
      let at5 ←
        if q < i8
        then do
          let i9 ← Slice.index_usize bytes q
          let b1 ← match i9 with
            | (UScalar.mk (43) _) => .ok true
            | (UScalar.mk (45) _) => .ok true
            | _ => .ok false
          if b1
          then q + (⟨1, by decide⟩ : Std.Usize)
          else .ok q
        else .ok q
      k at5) := by
  walk
  all_goals first
    | exact absurd rfl ‹¬ true = true›
    | exact absurd ‹false = true› Bool.false_ne_true
    | (rename_i lt _ _ h _ j e
       have lt : q.val < bytes.val.length := ShapeBound.below.mp lt
       exact go j (mark_some h (by simp) e) (by omega) (by omega))
    | exact go q (mark_none (by assumption) (val_never (by assumption)) (val_never (by assumption))) (Nat.le_refl _) id
    | (rename_i lt; exact go q (mark_out (mt ShapeBound.below.mpr lt)) (Nat.le_refl _) id)

/-- From an `e` on. The translation holds a copy of this for each way to reach it, each with its own loop `f`. -/
theorem exponent_tail {bytes : Slice Std.U8} {start p j k : Std.Usize} {b : Std.U8} {f} (hf : Steps f)
    (sign : SignAt bytes.val start.val j.val) (whole : WholeAt bytes.val j.val k.val) (fraction : FractionAt bytes.val k.val p.val)
    (on : start.val ≤ p.val) (h : bytes.val[p.val]? = some b) (e : b.val = 101 ∨ b.val = 69) :
    Meets (Scanned bytes.val start.val) (do
      let at4 ← p + (⟨1, by decide⟩ : Std.Usize)
      let i8 := Slice.len bytes
      let at5 ←
        if at4 < i8
        then do
          let i9 ← Slice.index_usize bytes at4
          let b1 ← match i9 with
            | (UScalar.mk (43) _) => .ok true
            | (UScalar.mk (45) _) => .ok true
            | _ => .ok false
          if b1
          then at4 + (⟨1, by decide⟩ : Std.Usize)
          else .ok at4
        else .ok at4
      let at6 ← f bytes at5
      if at6 = at5
      then .ok (core.result.Result.Err json.Error.InvalidNumber)
      else .ok (core.result.Result.Ok at6)) := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  refine Meets.next fun q hq => ?_
  refine mark_block (k := fun at5 => do
    let at6 ← f bytes at5
    if at6 = at5 then .ok (core.result.Result.Err json.Error.InvalidNumber) else .ok (core.result.Result.Ok at6))
    fun m mark le inside => ?_
  refine Meets.step hf fun n ds => ?_
  refine Meets.cases (fun same => Meets.ok ?_) (fun ne => Meets.ok ?_)
  · subst same; exact no_exponent sign whole fraction (exponent_bad h e hq mark ds)
  · have ne : n.val ≠ m.val := fun e => ne (by cases n; cases m; cases e; rfl)
    have := ds.1; have := ds.2.1 (by omega)
    exact ⟨by omega, by omega, number_at sign whole fraction (exponent_some h e hq mark (by omega) ds ne)⟩

/-- The optional minus of a number. -/
theorem sign_block {α : Type} {Q : α → Prop} {bytes : Slice Std.U8} {q : Std.Usize} {k : Std.Usize → Result α}
    (go : ∀ j, SignAt bytes.val q.val j.val → q.val ≤ j.val → Meets Q (k j)) :
    Meets Q (do
      let i := Slice.len bytes
      let j ←
        if q < i
        then do
          let i1 ← Slice.index_usize bytes q
          if i1 = (⟨45, by decide⟩ : Std.U8)
          then q + (⟨1, by decide⟩ : Std.Usize)
          else .ok q
        else .ok q
      k j) := by
  walk
  · rename_i h e j hj; exact go j (sign_some h (val_of e) hj) (by omega)
  · rename_i h e; exact go q (sign_none h (val_not e)) (Nat.le_refl _)
  · rename_i lt; exact go q (sign_out (mt ShapeBound.below.mpr lt)) (Nat.le_refl _)

end AuthzProof.JsonRules
