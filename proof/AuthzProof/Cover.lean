module
public import AuthzProof.Laws

/-! §3.4: matching is by whole segments, not a string prefix or sort order.
The equality used by policy is equality of the original spelling. Prefix
comparison walks the segments. Neither operation assumes prior validation. -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter
namespace AuthzProof

theorem stringNe (a b : Str) :
    core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString a b =
      .ok (!decide (a = b)) := by
  change (alloc.string.String.eq a b >>= _) = _
  rw [textEquality]
  rfl

theorem nameEquality (a b : name.Name) :
    name.Name.Insts.CoreCmpPartialEqName.eq a b = .ok (decide (a.path = b.path)) :=
  textEquality a.path b.path

-- Every continuation consumes one left element and advances the right index.
-- Testing the end of the iterator uses the final unit of the generated `length + 1` budget.
theorem indexedPrefixRuns {α : Type} [DecidableEq α] (right : Slice α)
    (body : Iter α × Std.Usize → Result (ControlFlow (Iter α × Std.Usize) Bool))
    (empty : ∀ i, body (⟨[]⟩, i) = .ok (.done true))
    (different : ∀ x xs i (h : i.val < right.val.length), x ≠ right.val[i.val] →
      body (⟨x :: xs⟩, i) = .ok (.done false))
    (same : ∀ x xs i (h : i.val < right.val.length), x = right.val[i.val] →
      ∃ j : Std.Usize, j.val = i.val + 1 ∧ body (⟨x :: xs⟩, i) = .ok (.cont (⟨xs⟩, j)))
    (xs : List α) (i : Std.Usize) (fits : i.val + xs.length ≤ right.val.length) :
    ∃ n b, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, i) n (.ok b) ∧
      (b = true ↔ xs <+: right.val.drop i.val) := by
  induction xs generalizing i with
  | nil => exact ⟨1, true, Nat.le_refl _, .done (empty i), by simp⟩
  | cons x xs ih =>
    have hi : i.val < right.val.length := by simp only [List.length_cons] at fits; omega
    by_cases head : x = right.val[i.val]
    · obtain ⟨j, hj, step⟩ := same x xs i hi head
      obtain ⟨n, b, bound, run, meaning⟩ := ih j (by simp only [List.length_cons] at fits; omega)
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont step run, ?_⟩
      rw [meaning, List.drop_eq_getElem_cons hi, List.cons_prefix_cons, head, hj, eq_self, true_and]
    · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done (different x xs i hi head), ?_⟩
      rw [List.drop_eq_getElem_cons hi, List.cons_prefix_cons]
      simp [head]

theorem nameSegments (value : name.Name) :
    name.Name.impl.segments value = .ok value.segments := rfl

private theorem coversLoop (xs : List Str) (right : Vec Str) (i : Std.Usize)
    (fits : i.val + xs.length ≤ right.val.length) :
    ∃ b, name.Name.covers_loop ⟨xs⟩ right i = .ok b ∧
      (b = true ↔ xs <+: right.val.drop i.val) := by
  let body := fun (it, pos) => name.Name.covers_loop.body right it pos
  obtain ⟨n, b, hn, run, meaning⟩ := indexedPrefixRuns right body (fun _ => rfl)
    (by
      intro x tail pos h different
      simp [body, name.Name.covers_loop.body, Vec.index_usize_eq,
        Slice.index_usize_of_lt right pos h, stringNe, different])
    (by
      intro x tail pos h same
      have safe : pos.val + 1 < UScalarTy.Usize.size := by have := right.bound; omega
      have inc := UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize) safe
      refine ⟨⟨pos.val + 1, safe⟩, rfl, ?_⟩
      simp [body, name.Name.covers_loop.body, Vec.index_usize_eq,
        Slice.index_usize_of_lt right pos h, same, stringNe, inc])
    xs i fits
  exact ⟨b, run.iterate_eq hn, meaning⟩

theorem prefixTest : PrefixTest := by
  intro scope target
  by_cases longer : target.segments.val.length < scope.segments.val.length
  · have noCover : ¬ Covers scope target :=
      fun h => Nat.not_le_of_gt longer h.length_le
    refine ⟨false, ?_, by simp [noCover]⟩
    have lt : target.segments.len < scope.segments.len := by
      change target.segments.len.val < scope.segments.len.val
      simpa using longer
    exact ite_eq_left lt
  · obtain ⟨b, exec, meaning⟩ :=
      coversLoop scope.segments.val target.segments ⟨0, by decide⟩
        (by simpa using Nat.le_of_not_gt longer)
    refine ⟨b, ?_, ?_⟩
    · unfold name.Name.covers
      have ge : ¬target.segments.len < scope.segments.len := by
        change ¬target.segments.len.val < scope.segments.len.val
        simpa using longer
      simp only [ite_eq_right ge]
      simpa only [nameSegments, core.slice.iter.into_iter_eq_ok, bind_ok] using exec
    · simpa [Covers] using meaning


theorem textClone (value : Str) : alloc.string.String.clone value = .ok value := rfl

theorem nameClone (value : name.Name) :
    name.Name.Insts.CoreCloneClone.clone value = .ok value := by
  have copy : alloc.vec.CloneVec.clone alloc.string.CloneString value.segments =
      .ok value.segments :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun _ _ => rfl)
  simp only [name.Name.Insts.CoreCloneClone.clone, textClone, copy, bind_ok]

end AuthzProof
