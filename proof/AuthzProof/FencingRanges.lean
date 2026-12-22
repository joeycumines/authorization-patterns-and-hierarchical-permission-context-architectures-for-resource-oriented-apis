module
public import AuthzProof.FencingLex

/-! A reference token has four fields, separated by exactly three ASCII
colons. The range scan returns the field locations, or aborts at the
fourth colon. Empty fields remain visible to the field validators. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete

abbrev Colon : Std.U8 := ⟨58, by decide⟩

def Colons (start : Nat) (xs : List Std.U8) : List Nat :=
  (xs.zipIdx start).filterMap fun (byte, i) => if byte = Colon then some i else none

theorem colons_cons (start : Nat) (b : Std.U8) (bs : List Std.U8) :
    Colons start (b::bs) =
      if b = Colon then start :: Colons (start + 1) bs else Colons (start + 1) bs := by
  simp only [Colons, List.zipIdx_cons, List.filterMap_cons]
  by_cases eq : b = Colon <;> simp [eq]

theorem colons_bounds {start xs i} (h : i ∈ Colons start xs) :
    start ≤ i ∧ i < start + xs.length ∧ xs[i - start]? = some Colon := by
  induction xs generalizing start with
  | nil => simp [Colons] at h
  | cons b bs ih =>
    rw [colons_cons] at h
    by_cases sep : b = Colon
    · simp only [sep, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · simp [sep]
      obtain ⟨lo, hi, atI⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [show i - start = (i - (start + 1)) + 1 by omega]
      exact atI
    · rw [ite_eq_right sep] at h
      obtain ⟨lo, hi, atI⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [show i - start = (i - (start + 1)) + 1 by omega]
      exact atI

theorem colons_sorted (start : Nat) (xs : List Std.U8) :
    (Colons start xs).Pairwise (· < ·) := by
  induction xs generalizing start with
  | nil => simp [Colons]
  | cons b bs ih =>
    rw [colons_cons]
    by_cases sep : b = Colon
    · simp only [sep, ite_true, List.pairwise_cons]
      exact ⟨fun _ h => (colons_bounds h).1, ih _⟩
    · exact (ite_eq_right sep) ▸ ih (start+1)

def Locations (first last : Nat) (separators : List Nat) : List (Nat × Nat) :=
  List.zip (first :: separators.map (· + 1)) (separators ++ [last])

theorem locations_cons (first last atColon : Nat) (separators : List Nat) :
    Locations first last (atColon :: separators) =
      (first, atColon) :: Locations (atColon + 1) last separators := rfl

private abbrev rangesBody (bytes : Slice Std.U8)
    (x : Slice (Std.Usize × Std.Usize) × Std.Usize × Std.Usize) :=
  freshness.parse_token_ranges_loop.body bytes x.1 x.2.1 x.2.2

def RangePairs (pairs : List (Std.Usize × Std.Usize)) : List (Nat × Nat) :=
  pairs.map fun (first, last) => (first.val, last.val)

private theorem range_stop (bytes : Slice Std.U8) (ranges : Slice (Std.Usize × Std.Usize))
    (first i : Std.Usize) (atEnd : i.val = bytes.val.length) (small : ranges.val.length ≤ 3) :
    ∃ out, rangesBody bytes (ranges, first, i) = .ok (.done out) ∧
      RangePairs out.val = RangePairs ranges.val ++ [(first.val, bytes.val.length)] := by
  let last := Slice.len bytes
  let out : Slice (Std.Usize × Std.Usize) := ⟨ranges.val ++ [(first, last)], by
    simp only [List.length_append, List.length_singleton]; exact Nat.lt_of_le_of_lt (by omega : _ ≤ 4) (by decide)⟩
  have push : alloc.vec.Vec.push ranges (first, last) = .ok out :=
    alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  have endReached : ¬ i < Slice.len bytes := by change ¬ i.val < (Slice.len bytes).val; simp [atEnd]
  exact ⟨out, by simp [rangesBody, freshness.parse_token_ranges_loop.body, endReached, push, last],
    by simp [out, RangePairs, last]⟩

private theorem range_scan (bytes : Slice Std.U8) (left : List Std.U8)
    (ranges : Slice (Std.Usize × Std.Usize)) (first i : Std.Usize)
    (remainder : bytes.val.drop i.val = left)
    (pos : i.val + left.length = bytes.val.length) (small : ranges.val.length ≤ 3) :
    ∃ out fuel, fuel ≤ left.length + 1 ∧
      Runs (rangesBody bytes) (ranges, first, i) fuel (.ok out) ∧
      RangePairs out.val =
        if ranges.val.length + (Colons i.val left).length > 3 then []
        else RangePairs ranges.val ++ Locations first.val bytes.val.length (Colons i.val left) := by
  induction left generalizing ranges first i with
  | nil =>
    have stop := range_stop bytes ranges first i (by simpa using pos) small
    obtain ⟨out, run, eq⟩ := stop
    exact ⟨out, 1, by simp, .done run, by simp [eq, Colons, Locations, Nat.not_lt_of_ge small]⟩
  | cons b bs ih =>
    rw [List.length_cons] at pos
    have hi : i.val < bytes.val.length := by omega
    have more : i < Slice.len bytes := by change i.val < (Slice.len bytes).val; simpa using hi
    have nextRoom : i.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt hi bytes.bound
    let next : Std.Usize := ⟨i.val + 1, nextRoom⟩
    have inc := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) nextRoom
    have tail : bytes.val.drop next.val = bs := by
      have eq := congrArg List.tail remainder
      rw [List.tail_drop] at eq
      exact eq
    have nextPos : next.val + bs.length = bytes.val.length := by dsimp [next]; omega
    have read : Slice.index_usize bytes i = .ok b := by
      rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at remainder
      rw [Slice.index_usize_of_lt bytes i hi, remainder.1]
    rw [colons_cons]
    by_cases colon : b = Colon
    · simp only [colon, ite_true, List.length_cons]
      have capacity : alloc.vec.Vec.len ranges = (⟨3, by decide⟩ : Std.Usize) ↔ ranges.val.length = 3 :=
        ⟨fun eq => by simpa using congrArg UScalar.val eq, fun eq => UScalar.val_inj (by simpa using eq)⟩
      by_cases full : ranges.val.length = 3
      · have stop : rangesBody bytes (ranges, first, i) = .ok (.done (alloc.vec.Vec.new _)) := by
          simp [rangesBody, freshness.parse_token_ranges_loop.body, more, read, colon, capacity.mpr full]
        exact ⟨_, 1, by simp, .done stop, by simp [full, RangePairs, alloc.vec.Vec.new]⟩
      let grown : Slice (Std.Usize × Std.Usize) := ⟨ranges.val ++ [(first, i)], by
        simp only [List.length_append, List.length_singleton]; exact Nat.lt_of_le_of_lt (by omega : _ ≤ 4) (by decide)⟩
      have push : alloc.vec.Vec.push ranges (first, i) = .ok grown := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have go : rangesBody bytes (ranges, first, i) = .ok (.cont (grown, next, next)) := by
        simp [rangesBody, freshness.parse_token_ranges_loop.body, more, read, colon, mt capacity.mp full, push, inc, next]
      obtain ⟨out, fuel, bound, run, law⟩ := ih grown next next tail nextPos (by simp [grown]; omega)
      refine ⟨out, fuel + 1, by simp; omega, .cont go run, ?_⟩
      rw [law]
      simp only [grown, RangePairs, List.length_append, List.length_singleton, List.map_append, List.map_cons,
        List.map_nil, locations_cons, next, List.append_assoc, List.singleton_append]
      have same : ranges.val.length + 1 + (Colons (i.val + 1) bs).length =
          ranges.val.length + ((Colons (i.val + 1) bs).length + 1) := by omega
      rw [same]
    · rw [ite_eq_right colon]
      have go : rangesBody bytes (ranges, first, i) = .ok (.cont (ranges, first, next)) := by
        simp [rangesBody, freshness.parse_token_ranges_loop.body, more, read, colon, inc, next]
      obtain ⟨out, fuel, bound, run, law⟩ := ih ranges first next tail nextPos small
      exact ⟨out, fuel + 1, by simp; omega, .cont go run, law⟩

theorem parse_token_ranges_exact (bytes : Slice Std.U8) :
    ∃ ranges, freshness.parse_token_ranges bytes = .ok ranges ∧
      RangePairs ranges.val =
        if (Colons 0 bytes.val).length > 3 then [] else Locations 0 bytes.val.length (Colons 0 bytes.val) := by
  let z : Std.Usize := ⟨0, by decide⟩
  let e : Slice (Std.Usize × Std.Usize) := alloc.vec.Vec.new _
  obtain ⟨out, fuel, bound, run, law⟩ := range_scan bytes bytes.val e z z rfl (by simp [z]) (by simp [e])
  have fits : fuel ≤ LoopBound.steps (e, z, z) := by
    change fuel ≤ UScalarTy.Usize.size - 0
    have := bytes.bound
    omega
  exact ⟨out, run.iterate_eq fits, by simpa [e, z, RangePairs, alloc.vec.Vec.new] using law⟩

#print axioms parse_token_ranges_exact
end AuthzProof.FreshnessComplete
