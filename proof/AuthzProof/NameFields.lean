module
public import AuthzProof.Segments

/-! §3.4. Splitting an unnormalised path does not skip empty components,
including the last one. The cursor may be in the middle of a scalar, but
every split the program actually requests is at a scalar boundary. -/

@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.NameFields

abbrev Bytes := List Std.U8
def octets (s : Str) : Bytes := s.bytes.val

private theorem cut {s : Str} {i : Std.Usize}
    (valid : Utf8Valid s.bytes.val) (boundary : Utf8Boundary s.bytes.val i.val) :
    ∃ l r, core.str.Str.split_at s i = .ok (l, r) ∧
      l.bytes.val = s.bytes.val.take i.val ∧ r.bytes.val = s.bytes.val.drop i.val :=
  (core.str.Str.split_spec s i valid).elim And.right (fun h => (h.1 boundary).elim)

private theorem afterSlash {xs : Bytes} (valid : Utf8Valid (Slash :: xs)) : Utf8Valid xs := by
  generalize eq : Slash :: xs = input at valid
  cases valid with
  | nil => cases eq
  | cons unit tail =>
    cases unit with
    | ascii h => exact (List.cons.inj eq).2.symm ▸ tail
    | two h _ | three h _ _ _ _ | four h _ _ _ _ =>
      have first := (List.cons.inj eq).1
      rw [← first] at h
      exact False.elim (by have small : Slash.val = 47 := rfl; omega)

private abbrev State := core.slice.iter.Iter Std.U8 × Vec Str × Std.Usize × Std.Usize
private abbrev step (s : Str) : State → Result (ControlFlow State (Vec Str × Std.Usize)) :=
  fun (it, out, start, pos) => name.parts_loop.body s it out start pos

set_option maxHeartbeats 1200000

private theorem run (s : Str) (valid : Utf8Valid s.bytes.val)
    (room : s.bytes.val.length + 1 < UScalarTy.Usize.size)
    (xs cur : Bytes) (out : Vec Str) (start pos : Std.Usize)
    (split : s.bytes.val.drop start.val = cur ++ xs)
    (boundary : Utf8Boundary s.bytes.val start.val)
    (atField : pos.val = start.val + cur.length)
    (clean : Slash ∉ cur) (count : out.val.length ≤ start.val) :
    ∃ n parts last final, n ≤ xs.length + 1 ∧
      Runs (step s) (⟨xs⟩,out,start,pos) n (.ok (parts,last)) ∧
      Utf8Boundary s.bytes.val last.val ∧ parts.val.length + 1 < UScalarTy.Usize.size ∧
      final = s.bytes.val.drop last.val ∧
      parts.val.map octets ++ [final] = out.val.map octets ++ (cur ++ xs).splitOn Slash := by
  induction xs generalizing cur out start pos with
  | nil =>
    refine ⟨1, out, start, _, Nat.le_refl _, .done rfl, boundary, ?_, rfl, ?_⟩
    · have := boundary.1; omega
    · simp [split, List.splitOn_eq_singleton clean]
  | cons b xs ih =>
    have len := congrArg List.length split
    simp only [List.length_drop, List.length_append, List.length_cons] at len
    have safe : pos.val + 1 < UScalarTy.Usize.size := by omega
    let next : Std.Usize := ⟨pos.val + 1, safe⟩
    have inc : pos + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_eq_ok_iff.mpr rfl
    by_cases sep : b = Slash
    · subst b
      obtain ⟨_, tail, left, _, suffix⟩ := cut (s := s) (i := start) valid boundary
      have eq := suffix.trans split
      have text : Utf8Valid tail.bytes.val := suffix.symm ▸ boundary.2.2
      let size : Std.Usize := ⟨cur.length, by omega⟩
      have minus : pos - start = Result.ok size := by
        apply UScalar.sub_eq_ok_iff.mpr
        dsimp [size]; omega
      have atSlash : Utf8Boundary tail.bytes.val size.val :=
        (text.boundary_iff _).mpr (by simp [eq, size, Slash])
      obtain ⟨part, _, right, before, _⟩ := cut (s := tail) (i := size) text atSlash
      have bytes : octets part = cur := by simpa [octets, eq, size] using before
      have rest : s.bytes.val.drop next.val = xs := by
        have offset : next.val = start.val + (cur.length + 1) := by simp [next, atField, Nat.add_assoc]
        rw [offset, ← List.drop_drop, split, ← List.drop_drop, List.drop_append_length]
        rfl
      have after : Utf8Valid xs := by
        apply afterSlash
        simpa [eq,size] using atSlash.2.2
      have following : Utf8Boundary s.bytes.val next.val :=
        (valid.boundary_iff _).mpr ⟨by dsimp [next]; omega, by
          rw [rest]
          exact ((after.boundary_iff 0).mp ⟨Nat.zero_le _,.nil,after⟩).2⟩
      let grown : Vec Str := ⟨out.val ++ [part], by simp; omega⟩
      have push : out.push part = .ok grown := Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨n, parts, last, final, bound, exec, cut', fit, result, fields⟩ :=
        ih [] grown next next (by simpa using rest) following rfl (by simp)
          (by simp [grown, next]; omega)
      refine ⟨n+1, parts, last, final, Nat.succ_le_succ bound, .cont ?_ exec, cut', fit, result, ?_⟩
      · simp only [step, name.parts_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
          bind_ok, Slash, ↓reduceIte, left, minus, right, alloc.string.String.from_str, push, inc]
      · rw [fields, List.splitOn_append_cons_self_of_not_mem clean]
        simp [grown, bytes]
    · obtain ⟨n, parts, last, final, bound, exec, cut', fit, result, fields⟩ :=
        ih (cur ++ [b]) out start next (by simpa using split) boundary
          (by simp [next,atField,Nat.add_assoc]) (by simp [clean, Ne.symm sep]) count
      refine ⟨n+1, parts, last, final, Nat.succ_le_succ bound, .cont ?_ exec, cut', fit, result, ?_⟩
      · unfold Slash at sep
        simp only [step, name.parts_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
          bind_ok, ite_eq_right sep, inc]
      · simpa using fields

theorem split (s : Str) (valid : Utf8Valid s.bytes.val)
    (room : s.bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, name.parts s = .ok out ∧ out.val.map octets = s.bytes.val.splitOn Slash := by
  obtain ⟨n, parts, last, final, bound, steps, boundary, fit, rfl, fields⟩ :=
    run s valid room s.bytes.val [] (Vec.new Str) ⟨0,by decide⟩ ⟨0,by decide⟩
      rfl (by exact ⟨Nat.zero_le _,.nil,valid⟩) rfl (by simp) (Nat.zero_le _)
  have loop : name.parts_loop ⟨s.bytes.val⟩ s (Vec.new Str) ⟨0, by decide⟩ ⟨0,by decide⟩ =
      .ok (parts, last) := steps.iterate_eq bound
  obtain ⟨_, tail, cut', _, suffix⟩ := cut (s := s) (i := last) valid boundary
  refine ⟨⟨parts.val ++ [tail],by simpa using fit⟩, ?_, ?_⟩
  · simp only [name.parts, core.str.Str.as_bytes, core.slice.iter.into_iter_eq_ok,
      bind_ok, loop, cut', alloc.string.String.from_str, Vec.push_of_lt _ _ fit]
  · simpa [octets, suffix] using fields

end AuthzProof.NameFields
