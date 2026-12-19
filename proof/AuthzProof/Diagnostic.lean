module
public import AuthzProof.ServerScans
public import AuthzProof.Primitives

/-! Totality and output-size bound for `Text::diagnostic` on the bounded
    vector model, under the capacity premise that twice the input plus two
    fits in the machine word (all wire-reachable spellings satisfy much
    stronger bounds). -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.Diagnostic
open AuthzProof
open AuthzProof.Primitives

private abbrev DiagState := core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8
private abbrev DiagResult := Result (ControlFlow DiagState (alloc.vec.Vec Std.U8))

private def diagCont (rest : List Std.U8) (out1 : alloc.vec.Vec Std.U8) : DiagResult :=
  Result.ok (ControlFlow.cont ((⟨rest⟩ : core.slice.iter.Iter Std.U8), out1))

private def diagDone (out : alloc.vec.Vec Std.U8) : DiagResult :=
  Result.ok (ControlFlow.done out)

private theorem diag_push_branch (rest : List Std.U8) (out : alloc.vec.Vec Std.U8)
    (byte : Std.U8) (room : out.val.length + 2 < UScalarTy.Usize.size) :
    ∃ out1, (do
      let out1 ← alloc.vec.Vec.push out byte
      diagCont rest out1) = diagCont rest out1 ∧
      out1.val.length ≤ out.val.length + 2 := by
  have hroom : out.val.length + 1 < UScalarTy.Usize.size := by omega
  let out1 : alloc.vec.Vec Std.U8 := ⟨out.val ++ [byte], by
    simp only [List.length_append, List.length_singleton]; omega⟩
  have hpush : alloc.vec.Vec.push out byte = .ok out1 :=
    alloc.vec.Vec.push_of_lt out byte hroom
  refine ⟨out1, ?_, ?_⟩
  · simp only [hpush, bind_ok]
  · show (out.val ++ [byte]).length ≤ out.val.length + 2
    simp

private theorem diag_extend_branch (rest : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (n : Std.Usize) (xs : List Std.U8)
    (h : xs.length = n.val) (h2 : xs.length = 2)
    (room : out.val.length + 2 < UScalarTy.Usize.size) :
    ∃ out1, (do
      let s ← lift (Array.to_slice (Array.make n xs h))
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      diagCont rest out1) = diagCont rest out1 ∧
      out1.val.length ≤ out.val.length + 2 := by
  let s : Slice Std.U8 := Array.to_slice (Array.make n xs h)
  have hsv : s.val = xs := by
    simpa [s] using array_make_to_slice n xs h
  have hslen : s.val.length = 2 := by rw [hsv]; exact h2
  obtain ⟨out1, hext, hval⟩ := AuthzProof.Text.extend out s (by
    show out.val.length + s.val.length < UScalarTy.Usize.size
    rw [hslen]; exact room)
  refine ⟨out1, ?_, ?_⟩
  · simp only [lift]
    change (do
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      diagCont rest out1) = diagCont rest out1
    rw [hext]
    simp only [bind_ok]
  · rw [hval]; simp [hslen]

private theorem diag_step (b : Std.U8) (rest : List Std.U8)
    (out : alloc.vec.Vec Std.U8)
    (room : out.val.length + 2 < UScalarTy.Usize.size) :
    name.Text.diagnostic_loop.body ⟨b :: rest⟩ out = diagDone out ∨
    ∃ out1, name.Text.diagnostic_loop.body ⟨b :: rest⟩ out =
        diagCont rest out1 ∧
      out1.val.length ≤ out.val.length + 2 := by
  simp only [name.Text.diagnostic_loop.body, IteratorSliceIter.next_cons, bind_ok,
    diagDone, diagCont]
  repeat' split
  all_goals
    first
    | (left; rfl)
    | (right; exact diag_push_branch rest out _ room)
    | (right; exact diag_extend_branch rest out (⟨2, by decide⟩ : Std.Usize)
        [(⟨92, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8)]
        (by decide) (by decide) room)
    | (right; exact diag_extend_branch rest out (⟨2, by decide⟩ : Std.Usize)
        [(⟨92, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8)]
        (by decide) (by decide) room)
    | (right; exact diag_extend_branch rest out (⟨2, by decide⟩ : Std.Usize)
        [(⟨92, by decide⟩ : Std.U8), (⟨39, by decide⟩ : Std.U8)]
        (by decide) (by decide) room)
    | (right; exact diag_extend_branch rest out (⟨2, by decide⟩ : Std.Usize)
        [(⟨92, by decide⟩ : Std.U8), (⟨92, by decide⟩ : Std.U8)]
        (by decide) (by decide) room)

private theorem diag_loop_runs (input : List Std.U8) (out : alloc.vec.Vec Std.U8)
    (room : out.val.length + 2 * input.length + 2 < UScalarTy.Usize.size) :
    ∃ n out', n ≤ input.length + 1 ∧
      Runs (fun state : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8 =>
          name.Text.diagnostic_loop.body state.1 state.2)
        (⟨input⟩, out) n (.ok out') ∧
      out'.val.length ≤ out.val.length + 2 * input.length := by
  induction input generalizing out with
  | nil =>
    refine ⟨1, out, Nat.le_refl _, .done ?_, ?_⟩
    · simp [name.Text.diagnostic_loop.body, IteratorSliceIter.next_nil]
    · simp
  | cons b rest ih =>
    have room2 : out.val.length + 2 < UScalarTy.Usize.size := by
      simp only [List.length_cons] at room
      omega
    rcases diag_step b rest out room2 with hdone | ⟨out1, hcont, hlen⟩
    · refine ⟨1, out, Nat.succ_le_succ (Nat.zero_le _), .done hdone, ?_⟩
      simp only [List.length_cons]
      simp
    · have roomRest : out1.val.length + 2 * rest.length + 2 <
          UScalarTy.Usize.size := by
        simp only [List.length_cons] at room
        omega
      obtain ⟨n, out', bound, run, hout⟩ := ih out1 roomRest
      refine ⟨n + 1, out', Nat.succ_le_succ bound, .cont hcont run, ?_⟩
      simp only [List.length_cons]
      omega

theorem diagnostic_total (value : name.Text)
    (room : value.val.length * 2 + 2 < UScalarTy.Usize.size) :
    ∃ out : name.Text, name.Text.diagnostic value = .ok out ∧
      out.val.length ≤ value.val.length * 2 := by
  have room0 : (alloc.vec.Vec.new Std.U8).val.length + 2 * value.val.length + 2 <
      UScalarTy.Usize.size := by
    have hmul : 2 * value.val.length = value.val.length * 2 := Nat.mul_comm _ _
    simpa [alloc.vec.Vec.new_val, hmul] using room
  obtain ⟨n, out, bound, run, hlen⟩ :=
    diag_loop_runs value.val (alloc.vec.Vec.new Std.U8) room0
  have loopEq : name.Text.diagnostic_loop ⟨value.val⟩ (alloc.vec.Vec.new Std.U8) =
      .ok out := by
    unfold name.Text.diagnostic_loop loop
    exact run.iterate_eq bound
  refine ⟨out, ?_, ?_⟩
  · simp only [name.Text.diagnostic, name.Text.as_bytes, alloc.vec.Vec.deref_eq,
      core.slice.iter.into_iter_eq_ok, bind_ok, loopEq]
  · have hmul : 2 * value.val.length = value.val.length * 2 := Nat.mul_comm _ _
    simpa [alloc.vec.Vec.new_val, hmul] using hlen

def atomTextLen : domain.Atom → Nat
  | .Literal value => value.val.length
  | .Id _ => 1

def atomPart : domain.Atom → name.Text
  | .Literal value => value
  | .Id _ => (Str.ofBytes [45]).bytes

private theorem atomPart_len (atom : domain.Atom) :
    (atomPart atom).val.length = atomTextLen atom := by
  cases atom with
  | Literal value => rfl
  | Id label => rfl


end AuthzProof.Diagnostic
