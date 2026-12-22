module
public import AuthzProof.Client
public import AuthzProof.PolicyGeometry

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Client
open Grants

/-- A forward scan, with one final test at the end. The proof certifies
each generated transition and the exact index interval it searched. -/
theorem indexed_any (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (limit start : Std.Usize) (P : Nat → Prop)
    (stop : ∀ i, limit.val ≤ i.val → body i = .ok (.done false))
    (turn : ∀ i (lt : i.val < limit.val), (P i.val ∧ body i = .ok (.done true)) ∨
      (¬ P i.val ∧ body i = .ok (.cont ⟨i.val+1,Nat.lt_of_le_of_lt lt limit.bound⟩))) :
    Tests (loop body start) (∃ j, start.val ≤ j ∧ j < limit.val ∧ P j) := by
  have scan (n : Nat) (i : Std.Usize) (left : limit.val - i.val = n) :
      ∃ fuel b, fuel ≤ n+1 ∧ Runs body i fuel (.ok b) ∧
        (b = true ↔ ∃ j, i.val ≤ j ∧ j < limit.val ∧ P j) := by
    induction n generalizing i with
    | zero =>
      have atEnd : limit.val ≤ i.val := by omega
      refine ⟨1,false,by decide,.done (stop i atEnd),?_⟩
      simp
      intro j ge lt
      omega
    | succ n ih =>
      have lt : i.val < limit.val := by omega
      rcases turn i lt with ⟨found,done⟩ | ⟨absent,go⟩
      · exact ⟨1,true,by omega,.done done,⟨fun _ => ⟨i.val,by omega,lt,found⟩,fun _ => rfl⟩⟩
      let next : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt limit.bound⟩
      obtain ⟨fuel,b,bound,run,spec⟩ := ih next (by change limit.val - (i.val+1) = n; omega)
      refine ⟨fuel+1,b,by omega,.cont go run,spec.trans ?_⟩
      constructor
      · rintro ⟨j,ge,endAt,h⟩
        exact ⟨j,Nat.le_trans (Nat.le_succ _) ge,endAt,h⟩
      · rintro ⟨j,ge,endAt,h⟩
        have neq : j ≠ i.val := fun eq => absent (eq ▸ h)
        exact ⟨j,show i.val + 1 ≤ j by omega,endAt,h⟩
  obtain ⟨fuel,b,bound,run,spec⟩ := scan _ start rfl
  have fits : fuel ≤ UScalarTy.Usize.size - start.val := by
    have := limit.bound
    have := start.bound
    omega
  exact ⟨b,run.iterate_eq fits,spec⟩

theorem any_zero (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (limit : Std.Usize) (P : Nat → Prop)
    (stop : ∀ i, limit.val ≤ i.val → body i = .ok (.done false))
    (turn : ∀ i (lt : i.val < limit.val), (P i.val ∧ body i = .ok (.done true)) ∨
      (¬ P i.val ∧ body i = .ok (.cont ⟨i.val+1,Nat.lt_of_le_of_lt lt limit.bound⟩))) :
    Tests (loop body ZeroIndex) (∃ j, j < limit.val ∧ P j) :=
  (indexed_any body limit ZeroIndex P stop turn).same (by simp)

theorem indexed_lt {i j : Std.Usize} : i < j ↔ i.val < j.val := Iff.rfl

theorem slice_read (s : Slice α) (i : Std.Usize) (lt : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val] := Slice.index_usize_of_lt s i lt

theorem vec_read (s : Slice α) (i : Std.Usize) (lt : i.val < s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i = .ok s.val[i.val] := by
  rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt s i lt]

#print axioms indexed_any
end AuthzProof.Client
