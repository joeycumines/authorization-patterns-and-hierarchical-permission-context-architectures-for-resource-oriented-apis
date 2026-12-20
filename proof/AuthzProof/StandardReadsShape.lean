module
public import AuthzProof.GuardReads
public import AuthzProof.Text

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- Resource plurals capitalize only a lowercase ASCII initial (`src/name.rs`, `Text::title`:
    the first byte becomes `byte - 32` exactly when the buffer is empty and `b'a' <= byte <= b'z'`). -/
def Titled (raw title : List Std.U8) : Prop :=
  match raw with
  | [] => title = []
  | x :: xs => ∃ y : Std.U8, title = y :: xs ∧
      (if 97 ≤ x.val ∧ x.val ≤ 122 then y.val + 32 = x.val else y = x)

private theorem one_elem_bound {α : Type} (y : α) : [y].length < UScalarTy.Usize.size := by
  rw [List.length_singleton]; decide

private abbrev titleBody (x : core.slice.iter.Iter Std.U8 × Vec Std.U8) :=
  name.Text.title_loop.body x.1 x.2

private theorem title_tail (v : Vec Std.U8) (xs : List Std.U8)
    (nonempty : 0 < v.val.length) (room : v.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ w, iterate titleBody (xs.length + 1) (⟨xs⟩, v) = .ok w ∧ w.val = v.val ++ xs := by
  induction xs generalizing v with
  | nil => exact ⟨v, rfl, by simp⟩
  | cons x xs ih =>
    simp only [List.length_cons] at room
    let next : Vec Std.U8 := ⟨v.val ++ [x], by simp; omega⟩
    have push : alloc.vec.Vec.push v x = .ok next := alloc.vec.Vec.push_of_lt v x (by omega)
    have turn : titleBody (⟨x :: xs⟩, v) = .ok (.cont (⟨xs⟩, next)) := by
      have empty : alloc.vec.Vec.is_empty v = .ok false :=
        alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr nonempty
      simp [titleBody, name.Text.title_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
        empty, push]
    obtain ⟨w, run, eq⟩ := ih next (by simp [next]) (by simp [next]; omega)
    exact ⟨w, (iterate_step turn).trans run, by simp [eq, next]⟩

theorem title_exact (t : Text) :
    ∃ u, name.Text.title t = .ok u ∧ Titled t.val u.val ∧ u.val.length = t.val.length := by
  obtain ⟨xs, bound⟩ := t
  cases xs with
  | nil =>
    have turn : titleBody (⟨[]⟩, alloc.vec.Vec.new Std.U8) =
        .ok (.done (alloc.vec.Vec.new Std.U8)) := by
      simp [titleBody, name.Text.title_loop.body, core.slice.iter.IteratorSliceIter.next_nil]
    have loop : name.Text.title_loop ⟨[]⟩ (alloc.vec.Vec.new Std.U8) =
        .ok (alloc.vec.Vec.new Std.U8) := iterate_done (n := 0) turn
    have hiter : ∀ s : Slice Std.U8,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = .ok ⟨s.val⟩ :=
      fun s => rfl
    refine ⟨alloc.vec.Vec.new Std.U8, ?_, rfl, rfl⟩
    unfold name.Text.title
    simp only [textAsBytes, bind_ok, hiter, loop]
  | cons x xs =>
    let v := alloc.vec.Vec.new Std.U8
    have push (y : Std.U8) : alloc.vec.Vec.push v y = .ok ⟨[y], one_elem_bound y⟩ :=
      alloc.vec.Vec.push_of_lt v y (by decide)
    have first : ∃ y : Std.U8,
        titleBody (⟨x :: xs⟩, v) = .ok (.cont (⟨xs⟩, ⟨[y], one_elem_bound y⟩)) ∧
        (if 97 ≤ x.val ∧ x.val ≤ 122 then y.val + 32 = x.val else y = x) := by
      have empty : alloc.vec.Vec.is_empty v = .ok true := rfl
      simp only [titleBody, name.Text.title_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
        bind_ok, empty, ite_true]
      by_cases lower : (⟨97, by decide⟩ : Std.U8) ≤ x
      · rw [ite_eq_left lower]
        change 97 ≤ x.val at lower
        by_cases upper : x ≤ (⟨122, by decide⟩ : Std.U8)
        · rw [ite_eq_left upper]
          change x.val ≤ 122 at upper
          let y : Std.U8 := ⟨x.val - 32, by have := x.bound; omega⟩
          have sub : x - (⟨32, by decide⟩ : Std.U8) = Result.ok y :=
            UScalar.sub_eq_ok_iff.mpr (by change x.val - 32 + 32 = x.val; omega)
          exact ⟨y, by rw [sub, bind_ok, push]; rfl, by simp [lower, upper, y]; omega⟩
        · rw [ite_eq_right upper]
          change ¬ x.val ≤ 122 at upper
          exact ⟨x, by rw [push]; rfl, by simp [upper]⟩
      · rw [ite_eq_right lower]
        change ¬ 97 ≤ x.val at lower
        exact ⟨x, by rw [push]; rfl, by simp [lower]⟩
    obtain ⟨y, turn, eq⟩ := first
    obtain ⟨w, run, value⟩ := title_tail ⟨[y], one_elem_bound y⟩ xs (by simp)
      (by simpa [Nat.add_comm] using bound)
    have loop : name.Text.title_loop ⟨x :: xs⟩ v = .ok w := (iterate_step turn).trans run
    exact ⟨w, by unfold name.Text.title; rw [textAsBytes, bind_ok]; change (name.Text.title_loop _ v >>= _) = _; rw [loop]; rfl,
      ⟨y, value, eq⟩, by simp [value]⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.title_exact
