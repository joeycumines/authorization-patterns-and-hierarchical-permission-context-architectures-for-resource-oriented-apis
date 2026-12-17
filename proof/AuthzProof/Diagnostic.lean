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

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem pattern_diag_runs (pattern : domain.Pattern) :
    ∀ (rest : List domain.Atom) (i : Std.Usize) (joined : name.Text),
      i.val + rest.length = pattern.atoms.val.length →
      pattern.atoms.val.drop i.val = rest →
      joined.val.length + (rest.map atomTextLen).sum + rest.length <
        UScalarTy.Usize.size →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun state : name.Text × Std.Usize =>
          server.pattern_diagnostic_loop.body pattern state.1 state.2)
          (joined, i) n (.ok out) ∧
        out.val.length ≤ joined.val.length + (rest.map atomTextLen).sum +
          rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro i joined hfit hdrop hroom
    have hnot : ¬ i < alloc.vec.Vec.len pattern.atoms := by
      show ¬ i.val < pattern.atoms.val.length
      simp at hfit
      omega
    refine ⟨1, joined, Nat.le_refl _, .done ?_, by simp⟩
    simp [server.pattern_diagnostic_loop.body, hnot]
  | cons atom rest ih =>
    intro i joined hfit hdrop hroom
    have hlt : i.val < pattern.atoms.val.length := by simp at hfit; omega
    have hcond : i < alloc.vec.Vec.len pattern.atoms := hlt
    have hhead := drop_head_eq hlt hdrop
    have hgetAtom : pattern.atoms.val[i.val] = atom := hhead.1
    have htail : pattern.atoms.val.drop (i.val + 1) = rest := hhead.2
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice domain.Atom) pattern.atoms i =
        .ok atom := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hgetAtom⟩
    have hpartLen := atomPart_len atom
    have hbound : i.val + 1 < UScalarTy.Usize.size := by
      have := pattern.atoms.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hbound⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt i _ hbound
    have hfitNext : next.val + rest.length = pattern.atoms.val.length := by
      show i.val + 1 + rest.length = pattern.atoms.val.length
      simp at hfit; omega
    have hdropNext : pattern.atoms.val.drop next.val = rest := by
      show pattern.atoms.val.drop (i.val + 1) = rest
      exact htail
    have hsumRoom : joined.val.length + (atomTextLen atom +
        (rest.map atomTextLen).sum) + (rest.length + 1) < UScalarTy.Usize.size := by
      simpa [List.map_cons, List.sum_cons, List.length_cons] using hroom
    by_cases hpos : (⟨0, by decide⟩ : Std.Usize) < i
    · have hjoinRoom : joined.val.length + (Str.ofBytes [47]).bytes.val.length +
          (atomPart atom).val.length < UScalarTy.Usize.size := by
        have hlenSep : (Str.ofBytes [47]).bytes.val.length = 1 := rfl
        rw [hlenSep, hpartLen]
        omega
      obtain ⟨joined1, hjoin, hval⟩ :=
        AuthzProof.Text.join joined (Str.ofBytes [47]) (atomPart atom) hjoinRoom
      have hjlen : joined1.val.length = joined.val.length + 1 + atomTextLen atom := by
        rw [hval]
        have hlenSep : (Str.ofBytes [47]).bytes.val.length = 1 := rfl
        simp [List.length_append, hlenSep, hpartLen]
        omega
      have hroomNext : joined1.val.length + (rest.map atomTextLen).sum +
          rest.length < UScalarTy.Usize.size := by
        omega
      obtain ⟨n, out, bound, run, hout⟩ := ih next joined1 hfitNext hdropNext hroomNext
      refine ⟨n + 1, out, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.pattern_diagnostic_loop.body pattern joined i =
            .ok (.cont (joined1, next)) := by
          cases atom with
          | Literal value =>
            have hjoin' : joined.join (Str.ofBytes [47]) value = .ok joined1 := by
              simpa [atomPart] using hjoin
            simp [server.pattern_diagnostic_loop.body, hcond, hidx, textClone,
              hpos, hjoin', hnext]
          | Id label =>
            have hjoin' : joined.join (Str.ofBytes [47]) (Str.ofBytes [45]).bytes =
                .ok joined1 := by
              simpa [atomPart] using hjoin
            simp [server.pattern_diagnostic_loop.body, hcond, hidx, textFrom,
              hpos, hjoin', hnext]
        exact .cont hstep run
      · have : out.val.length ≤ joined1.val.length + (rest.map atomTextLen).sum +
            rest.length := hout
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    · have hroomNext : (atomPart atom).val.length + (rest.map atomTextLen).sum +
          rest.length < UScalarTy.Usize.size := by
        rw [hpartLen]
        omega
      obtain ⟨n, out, bound, run, hout⟩ :=
        ih next (atomPart atom) hfitNext hdropNext hroomNext
      refine ⟨n + 1, out, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.pattern_diagnostic_loop.body pattern joined i =
            .ok (.cont (atomPart atom, next)) := by
          cases atom with
          | Literal value =>
            simp [server.pattern_diagnostic_loop.body, hcond, hidx, textClone,
              hpos, hnext, atomPart]
          | Id label =>
            simp [server.pattern_diagnostic_loop.body, hcond, hidx, textFrom,
              hpos, hnext, atomPart]
        exact .cont hstep run
      · have : out.val.length ≤ (atomPart atom).val.length +
            (rest.map atomTextLen).sum + rest.length := hout
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega

theorem pattern_diagnostic_total (pattern : domain.Pattern)
    (room : (pattern.atoms.val.map atomTextLen).sum + pattern.atoms.val.length <
      UScalarTy.Usize.size) :
    ∃ out : name.Text, server.pattern_diagnostic pattern = .ok out ∧
      out.val.length ≤ (pattern.atoms.val.map atomTextLen).sum +
        pattern.atoms.val.length := by
  let empty : name.Text := (Str.ofBytes []).bytes
  have hemp : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) =
      .ok empty := textFrom _
  have hemplen : empty.val.length = 0 := rfl
  have hroom : empty.val.length + (pattern.atoms.val.map atomTextLen).sum +
      pattern.atoms.val.length < UScalarTy.Usize.size := by
    rw [hemplen]; simp [room]
  obtain ⟨n, out, bound, run, hout⟩ :=
    pattern_diag_runs pattern pattern.atoms.val (⟨0, by decide⟩ : Std.Usize) empty
      (by simp) (by simp) hroom
  have steps : n ≤ LoopBound.steps (empty, (⟨0, by decide⟩ : Std.Usize)) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := pattern.atoms.bound
    have hbound : n ≤ pattern.atoms.val.length + 1 := bound
    omega
  have loopEq : server.pattern_diagnostic_loop pattern empty
      (⟨0, by decide⟩ : Std.Usize) = .ok out := by
    unfold server.pattern_diagnostic_loop loop
    exact run.iterate_eq steps
  refine ⟨out, ?_, ?_⟩
  · simp only [server.pattern_diagnostic, hemp, bind_ok, loopEq]
  · have := hout
    rw [hemplen] at this
    simpa using this

end AuthzProof.Diagnostic
