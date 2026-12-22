module
public import Std.Tactic.Do
public import AuthzProof.ShapeBound
public import AuthzProof.Primitives
public import AuthzProof.Utf8
public import AuthzProof.Prefix

/-! Verification conditions for the translated code.

    `⦃⌜P⌝⦄ f x ⦃⇓ r => ⌜Q r⌝⦄` says that under `P` the call returns a value
    satisfying `Q`: it does not panic, overflow or run out of loop steps.
    `⇓?` says only that any value it does return satisfies `Q`.

    `vcgen` walks a translated body with the rules below and leaves the
    arithmetic and the invariants. Nothing here restates an algorithm: each
    rule is a fact about the translation's own operations. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

namespace AuthzProof.Triple

/-- A failure and an exhausted budget are both the exceptional outcome. -/
def outcome {α : Type u} : Aeneas.Bounded.Result α → Except PUnit α
  | .ok a => .ok a
  | _ => .error ⟨⟩

abbrev Shape : PostShape.{u} := .except PUnit .pure

instance : WP Aeneas.Bounded.Result.{u} Shape.{u} where
  wp x := wp (outcome x)

instance : WPMonad Aeneas.Bounded.Result.{u} Shape.{u} where
  wp_pure _ := by rfl
  wp_bind x f := by cases x <;> rfl

variable {α β σ : Type}

/-! ## Between triples and equations -/

theorem total_iff {r : Aeneas.Bounded.Result α} {P : Prop} {Q : α → Prop} :
    (⦃⌜P⌝⦄ r ⦃⇓ a => ⌜Q a⌝⦄) ↔ (P → ∃ a, r = .ok a ∧ Q a) := by
  constructor
  · intro h p
    cases r with
    | ok a => exact ⟨a, rfl, h p⟩
    | fail e => exact (h p).elim
    | exhausted => exact (h p).elim
  · intro h p
    obtain ⟨a, rfl, q⟩ := h p
    exact q

theorem partial_iff {r : Aeneas.Bounded.Result α} {P : Prop} {Q : α → Prop} :
    (⦃⌜P⌝⦄ r ⦃⇓? a => ⌜Q a⌝⦄) ↔ (P → ∀ a, r = .ok a → Q a) := by
  constructor
  · rintro h p a rfl
    exact h p
  · intro h p
    cases r with
    | ok a => exact h p a rfl
    | fail e => exact trivial
    | exhausted => exact trivial

theorem total {r : Aeneas.Bounded.Result α} {P : Prop} {Q : α → Prop}
    (h : ⦃⌜P⌝⦄ r ⦃⇓ a => ⌜Q a⌝⦄) (p : P) : ∃ a, r = .ok a ∧ Q a := total_iff.mp h p

theorem of_ok {r : Aeneas.Bounded.Result α} {P : Prop} {Q : α → Prop}
    (h : ⦃⌜P⌝⦄ r ⦃⇓? a => ⌜Q a⌝⦄) (p : P) {a : α} (e : r = .ok a) : Q a :=
  partial_iff.mp h p a e

theorem eq_triple {r : Aeneas.Bounded.Result α} {a : α} (h : r = .ok a) :
    ⦃⌜True⌝⦄ r ⦃⇓ b => ⌜b = a⌝⦄ := total_iff.mpr fun _ => ⟨a, h, rfl⟩

/-! ## Loops -/

/-- A loop whose rank falls at every step, and starts within its budget,
    returns a value. -/
theorem loop_total [LoopBound σ] {body : σ → Aeneas.Bounded.Result (ControlFlow σ β)}
    (I : σ → Prop) (rank : σ → Nat) (Q : β → Prop)
    (step : ∀ s, I s → ⦃⌜True⌝⦄ body s
      ⦃⇓ flow => ⌜match flow with
        | .cont t => I t ∧ rank t < rank s
        | .done b => Q b⌝⦄)
    (s : σ) (start : I s) (fits : rank s < LoopBound.steps s) :
    ⦃⌜True⌝⦄ loop body s ⦃⇓ b => ⌜Q b⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  have run : ∀ n s, I s → rank s < n → ∃ m b, m ≤ n ∧ Runs body s m (.ok b) ∧ Q b := by
    intro n
    induction n with
    | zero => intro s _ h; omega
    | succ n ih =>
      intro s hs hn
      obtain ⟨flow, eq, post⟩ := total (step s hs) trivial
      cases flow with
      | done b => exact ⟨1, b, by omega, .done eq, post⟩
      | cont t =>
        obtain ⟨m, b, hm, run, q⟩ := ih t post.1 (by have := post.2; omega)
        exact ⟨m + 1, b, by omega, .cont eq run, q⟩
  obtain ⟨m, b, hm, run, q⟩ := run _ s start fits
  exact ⟨b, run.iterate_eq hm, q⟩

/-- What every step keeps holds of whatever a loop returns. -/
theorem loop_partial [LoopBound σ] {body : σ → Aeneas.Bounded.Result (ControlFlow σ β)}
    (I : σ → Prop) (Q : β → Prop)
    (step : ∀ s, I s → ⦃⌜True⌝⦄ body s
      ⦃⇓? flow => ⌜match flow with
        | .cont t => I t
        | .done b => Q b⌝⦄)
    (s : σ) (start : I s) :
    ⦃⌜True⌝⦄ loop body s ⦃⇓? b => ⌜Q b⌝⦄ :=
  partial_iff.mpr fun _ _b h =>
    ShapeBound.loop_invariant I Q
      (fun x _y hx e => of_ok (step x hx) trivial e)
      (fun x _r hx e => of_ok (step x hx) trivial e) start h

/-! ## Values -/

@[spec] theorem ok_spec (a : α) {Q : PostCond α Shape} :
    ⦃Q.1 a⦄ (Aeneas.Bounded.Result.ok a) ⦃Q⦄ := fun h => h

@[spec] theorem lift_spec (a : α) {Q : PostCond α Shape} :
    ⦃Q.1 a⦄ (Aeneas.Bounded.lift a) ⦃Q⦄ := fun h => h

@[spec] theorem branch_spec {ε : Type} (r : core.result.Result α ε) {Q : PostCond _ Shape} :
    ⦃Q.1 (match r with | .Ok a => .Continue a | .Err e => .Break (.Err e))⦄
    core.result.Result.Insts.CoreOpsTry.branch r ⦃Q⦄ := by
  cases r <;> exact fun h => h

@[spec] theorem residual_spec {ε : Type} (r : core.result.Result Never ε) {Q : PostCond _ Shape} :
    ⦃Q.1 (match r with | .Err e => .Err e)⦄
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame ε) r ⦃Q⦄ := by
  cases r with
  | Ok n => cases n
  | Err e => exact fun h => h

/-! ## Scalars -/

variable {t : UScalarTy}

@[spec] theorem add_spec (a b : UScalar t) :
    ⦃⌜a.val + b.val < t.size⌝⦄ (a + b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓ c => ⌜c.val = a.val + b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, UScalar.add_of_lt a b h, rfl⟩

@[spec] theorem mul_spec (a b : UScalar t) :
    ⦃⌜a.val * b.val < t.size⌝⦄ (a * b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓ c => ⌜c.val = a.val * b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, UScalar.mul_of_lt a b h, rfl⟩

@[spec] theorem sub_spec (a b : UScalar t) :
    ⦃⌜b.val ≤ a.val⌝⦄ (a - b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓ c => ⌜c.val = a.val - b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, UScalar.sub_of_le a b h, rfl⟩

@[spec] theorem div_spec (a b : UScalar t) :
    ⦃⌜b.val ≠ 0⌝⦄ (a / b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓ c => ⌜c.val = a.val / b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, UScalar.div_of_ne_zero a b h, rfl⟩

@[spec] theorem mod_spec (a b : UScalar t) :
    ⦃⌜b.val ≠ 0⌝⦄ (a % b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓ c => ⌜c.val = a.val % b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, UScalar.mod_of_ne_zero a b h, rfl⟩

/-! ## Slices and vectors -/

@[spec] theorem slice_index_spec (s : Slice α) (i : Std.Usize) :
    ⦃⌜i.val < s.val.length⌝⦄ Slice.index_usize s i ⦃⇓ x => ⌜s.val[i.val]? = some x⌝⦄ :=
  total_iff.mpr fun h => ⟨s.val[i.val], Slice.index_usize_of_lt s i h, List.getElem?_eq_getElem h⟩

@[spec] theorem vec_index_spec (v : alloc.vec.Vec α) (i : Std.Usize) :
    ⦃⌜i.val < v.val.length⌝⦄
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
    ⦃⇓ x => ⌜v.val[i.val]? = some x⌝⦄ := by
  rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq]
  exact slice_index_spec v i

/-- A mutable borrow of one element: the rest is untouched when it ends. -/
@[spec] theorem vec_index_mut_spec (v : alloc.vec.Vec α) (i : Std.Usize) :
    ⦃⌜i.val < v.val.length⌝⦄
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i
    ⦃⇓ r => ⌜v.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set i.val y⌝⦄ :=
  total_iff.mpr fun h =>
    ⟨_, Slice.index_mut_usize_of_lt v i h, List.getElem?_eq_getElem h, Slice.set_val v i⟩

@[spec] theorem push_spec (v : alloc.vec.Vec α) (x : α) :
    ⦃⌜v.val.length + 1 < UScalarTy.Usize.size⌝⦄ alloc.vec.Vec.push v x
    ⦃⇓ w => ⌜w.val = v.val ++ [x]⌝⦄ :=
  total_iff.mpr fun h => ⟨_, alloc.vec.Vec.push_of_lt v x h, rfl⟩

@[spec] theorem pop_spec (v : alloc.vec.Vec α) :
    ⦃⌜True⌝⦄ alloc.vec.Vec.pop v
    ⦃⇓ r => ⌜r.1 = v.val.getLast? ∧ r.2.val = v.val.dropLast⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  rcases List.eq_nil_or_concat v.val with h | ⟨xs, x, h⟩
  · have : v = alloc.vec.Vec.new α := Slice.val_inj h
    subst this
    exact ⟨_, alloc.vec.Vec.pop_empty α, rfl, rfl⟩
  · refine ⟨_, alloc.vec.Vec.pop_eq v, ?_⟩
    simp [h]

@[spec] theorem vec_is_empty_spec (v : alloc.vec.Vec α) {Q : PostCond _ Shape} :
    ⦃Q.1 v.val.isEmpty⦄ alloc.vec.Vec.is_empty v ⦃Q⦄ := by
  rw [alloc.vec.Vec.is_empty,alloc.vec.Vec.len_val]
  cases v.val <;> exact fun h => h

@[spec] theorem slice_is_empty_spec (v : Slice α) {Q : PostCond _ Shape} :
    ⦃Q.1 v.val.isEmpty⦄ core.slice.Slice.is_empty v ⦃Q⦄ := fun h => h

@[spec] theorem iter_spec (s : Slice α) {Q : PostCond _ Shape} :
    ⦃Q.1 ⟨s.val⟩⦄ core.slice.Slice.iter s ⦃Q⦄ := fun h => h

@[spec] theorem into_iter_spec (s : Slice α) {Q : PostCond _ Shape} :
    ⦃Q.1 ⟨s.val⟩⦄ SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s ⦃Q⦄ :=
  fun h => h

/-- The next element, or the end. -/
@[spec] theorem next_spec (it : core.slice.iter.Iter α) :
    ⦃⌜True⌝⦄ core.slice.iter.IteratorSliceIter.next it
    ⦃⇓ r => ⌜(r.1 = none → it.remaining = []) ∧
      ∀ x, r.1 = some x → it.remaining = x :: r.2.remaining⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  rcases it with ⟨_ | ⟨x, xs⟩⟩
  · exact ⟨_, core.slice.iter.IteratorSliceIter.next_nil, by simp, by simp⟩
  · exact ⟨_, core.slice.iter.IteratorSliceIter.next_cons x xs, by simp, by simp⟩

@[spec] theorem split_at_spec (s : Slice α) (i : Std.Usize) :
    ⦃⌜i.val ≤ s.val.length⌝⦄ core.slice.Slice.split_at s i
    ⦃⇓ r => ⌜r.1.val = s.val.take i.val ∧ r.2.val = s.val.drop i.val⌝⦄ := by
  refine total_iff.mpr fun h => ?_
  rw [core.slice.Slice.split_at, dite_eq_left (by simpa using h)]
  exact ⟨_, rfl, rfl, suffix_eq_drop _ _⟩

@[spec] theorem extend_u8_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) :
    ⦃⌜v.val.length + s.val.length < UScalarTy.Usize.size⌝⦄
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    ⦃⇓ w => ⌜w.val = v.val ++ s.val⌝⦄ :=
  total_iff.mpr fun h =>
    ⟨⟨v.val ++ s.val, by simpa using h⟩,
      alloc.vec.Vec.extend_from_slice_of_identity (fun _ _ => rfl) h rfl, rfl⟩

@[spec] theorem to_vec_u8_spec (s : Slice Std.U8) {Q : PostCond _ Shape} :
    ⦃Q.1 s⦄ alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃Q⦄ := by
  rw [alloc.slice.Slice.to_vec_eq_self_iff.mpr fun _ _ => rfl]
  exact fun h => h

/-! ## Text -/

@[spec] theorem text_clone_spec (a : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 a⦄ alloc.string.String.clone a ⦃Q⦄ := by
  rw [textClone]; exact fun h => h

@[spec] theorem text_bytes_spec (a : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 a.bytes⦄ alloc.string.String.as_bytes a ⦃Q⦄ := fun h => h

@[spec] theorem deref_spec (a : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 a⦄ alloc.string.String.deref a ⦃Q⦄ := fun h => h

@[spec] theorem as_str_spec (a : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 a⦄ alloc.string.String.as_str a ⦃Q⦄ := fun h => h

@[spec] theorem text_from_spec (s : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 s⦄ alloc.string.String.from_str s ⦃Q⦄ := fun h => h

@[spec] theorem text_eq_spec (a b : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 (decide (a = b))⦄ alloc.string.String.eq a b ⦃Q⦄ := by
  rw [textEquality a b]; exact fun h => h

/-- A parsed text has the bytes it was parsed from. -/
@[spec] theorem text_parse_spec (s : Slice Std.U8) :
    ⦃⌜True⌝⦄ core.str.converts.from_utf8 s
    ⦃⇓ r => ⌜match r with
      | .Ok t => t.bytes.val = s.val ∧ Utf8Valid s.val
      | .Err _ => ¬ Utf8Valid s.val⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  rcases core.str.converts.from_utf8_spec s with ⟨h,valid⟩ | ⟨_,h,_⟩
  · exact ⟨_,h,rfl,valid⟩
  · refine ⟨_,h,?_⟩
    intro good
    rw [(StringBytes.success s ⟨s⟩).mpr ⟨good,rfl⟩] at h; cases h

@[spec] theorem text_is_empty_spec (a : Str) {Q : PostCond _ Shape} :
    ⦃Q.1 (decide (a.bytes.val = []))⦄ alloc.string.String.is_empty a ⦃Q⦄ := by
  rw [textIsEmpty]; exact fun h => h

attribute [grind =] alloc.vec.Vec.new_val alloc.vec.Vec.deref_eq alloc.vec.Vec.len_val Slice.len_val
attribute [grind =] Primitives.uscalar_lt_iff Primitives.uscalar_le_iff
@[grind =] theorem is_some_eq (x : Option α) : core.option.Option.is_some x = x.isSome := rfl
@[grind =] theorem is_none_eq (x : Option α) : core.option.Option.is_none x = x.isNone := rfl
attribute [grind →] Slice.val_inj UScalar.val_inj

end AuthzProof.Triple
