module
public import AuthzProof.Laws

/-! §3.4. This check is about one already separated segment; pattern tokens
    and declared wildcard positions have additional rules. -/
public section
open Aeneas.Bounded authz
namespace AuthzProof

private def Ordinary (b : Std.U8) : Prop :=
  b.val ≠ 37 ∧ b.val ≠ 47 ∧ b.val ≠ 92

private theorem byte_step (x : Std.U8) (xs : List Std.U8) :
    (Ordinary x ∧ name.valid_segment_loop0.body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) ∨
    (¬ Ordinary x ∧ name.valid_segment_loop0.body ⟨x :: xs⟩ = .ok (.done false)) := by
  rcases x with ⟨n, h⟩
  simp only [Ordinary, name.valid_segment_loop0.body, core.slice.iter.IteratorSliceIter.next,
    bind_ok]
  split <;> simp_all [show UScalarTy.U8.size = 256 by decide]

private theorem scan (xs : List Std.U8) :
    ∃ b, name.valid_segment_loop0 ⟨xs⟩ = .ok b ∧ (b = true ↔ ∀ x ∈ xs, Ordinary x) := by
  induction xs with
  | nil => exact ⟨true, rfl, by simp⟩
  | cons x xs ih =>
    unfold name.valid_segment_loop0 loop
    change ∃ b, iterate _ (xs.length + 1 + 1) _ = .ok b ∧ _
    rw [iterate]
    rcases byte_step x xs with ⟨valid, step⟩ | ⟨bad, step⟩
    · obtain ⟨b, eq, spec⟩ := ih
      refine ⟨b, ?_, by simp [valid, spec]⟩
      rw [step]
      exact eq
    · exact ⟨false, by rw [step], by simp [bad]⟩

private theorem single (x : Std.U8) (h : [x].length < UScalarTy.Usize.size) :
    ∃ b, name.valid_segment ⟨[x], h⟩ = .ok b ∧ (b = true ↔ Segment [x]) := by
  obtain ⟨b, eq, spec⟩ := scan [x]
  rcases x with ⟨n, hn⟩
  have idx : Slice.index_usize ⟨[⟨n, hn⟩], h⟩ ⟨0, by decide⟩ =
    .ok (⟨n, hn⟩ : Std.U8) := rfl
  simp only [name.valid_segment, Slice.len, List.length_cons, List.length_nil, idx, bind_ok]
  split
  · exact ⟨false, rfl, by simp [Segment]; grind⟩
  · exact ⟨false, rfl, by simp [Segment]; grind⟩
  · refine ⟨b, eq, ?_⟩
    rw [spec]
    rename_i _ notDot notDash
    have a : n ≠ 46 := fun hn => notDot (by decide) (UScalar.val_inj hn)
    have b : n ≠ 45 := fun hn => notDash (by decide) (UScalar.val_inj hn)
    simp [Ordinary, Segment, a, b]

private theorem double (x y : Std.U8) (h : [x,y].length < UScalarTy.Usize.size) :
    ∃ b, name.valid_segment ⟨[x,y], h⟩ = .ok b ∧ (b = true ↔ Segment [x,y]) := by
  obtain ⟨b, eq, spec⟩ := scan [x,y]
  let dot : Std.U8 := ⟨46, by decide⟩
  have ix : Slice.index_usize ⟨[x,y], h⟩ ⟨0, by decide⟩ = .ok x := rfl
  have iy : Slice.index_usize ⟨[x,y], h⟩ ⟨1, by decide⟩ = .ok y := rfl
  simp only [name.valid_segment, Slice.len, List.length_cons, List.length_nil, ix, iy, bind_ok]
  by_cases hx : x = dot
  · rw [ite_eq_left hx]
    by_cases hy : y = dot
    · rw [ite_eq_left hy]
      exact ⟨false, rfl, by simp [Segment, hx, hy, dot]⟩
    · rw [ite_eq_right hy]
      have not_dot : y.val ≠ 46 := fun e => hy (UScalar.val_inj e)
      exact ⟨b, eq, by simp [spec, Ordinary, Segment, not_dot]⟩
  · rw [ite_eq_right hx]
    have not_dot : x.val ≠ 46 := fun e => hx (UScalar.val_inj e)
    exact ⟨b, eq, by simp [spec, Ordinary, Segment, not_dot]⟩

theorem segmentTest : SegmentTest := by
  rintro @⟨xs, h, view⟩
  cases Subsingleton.elim view (instReverseView xs)
  match xs, h with
  | [], h => exact ⟨false, rfl, by simp [Segment]⟩
  | [x], h => exact single x h
  | [x, y], h => exact double x y h
  | x :: y :: z :: tail, h =>
    obtain ⟨b, eq, spec⟩ := scan (x :: y :: z :: tail)
    exact ⟨b, eq, by simpa [Segment, Ordinary] using spec⟩

-- §3.4's lexical rejection list and the UTF-8 wire check are distinct.
-- The same octets are refused by Name.parse in Reduction.parse_surrogate.
example : name.valid_segment
    ⟨[⟨237, by decide⟩, ⟨160, by decide⟩, ⟨128, by decide⟩], by decide⟩ = .ok true := rfl

end AuthzProof
