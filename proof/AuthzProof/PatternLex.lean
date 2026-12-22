module
public import AuthzProof.Spelling
public import AuthzProof.Gives

/-! §4.2. Braces must enclose a whole, nonempty identifier.
Literals and placeholder labels share the segment and metacharacter rules. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
namespace AuthzProof.PatternLex

private theorem returned {x : Result α} {f : α → Result β} {y} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp

def TokenBytes (bytes : List Std.U8) : Prop :=
  Segment bytes ∧ ∀ b ∈ bytes, b.val ≠ 123 ∧ b.val ≠ 125 ∧ b.val ≠ 42

theorem token_exact (s : Str) :
    ∃ b, domain.token s = .ok b ∧ (b = true ↔ TokenBytes s.bytes.val) := by
  obtain ⟨b,e,spec⟩ := segmentTest s.bytes
  unfold domain.token
  rw [core.str.Str.as_bytes_eq_ok,bind_ok,e,bind_ok]
  cases b with
  | false => exact ⟨false,rfl,by simp [TokenBytes,← spec]⟩
  | true =>
    simp only [ite_true,into_iter_eq_ok,bind_ok,TokenBytes,spec.mp rfl,true_and]
    apply Scan.all domain.token_loop.body _ rfl _ s.bytes.val
    rintro ⟨n,h⟩ tail
    simp only [domain.token_loop.body,IteratorSliceIter.next_cons,bind_ok]
    split <;> simp_all [show UScalarTy.U8.size = 256 by decide]

abbrev left : Std.U8 := ⟨123,by decide⟩
abbrev right : Std.U8 := ⟨125,by decide⟩

def Enclosed (s t : Str) : Prop :=
  s.bytes.val = left :: (t.bytes.val ++ [right]) ∧ TokenBytes t.bytes.val

def VariableMeaning (s : Str) : core.result.Result Str domain.PatternError → Prop
  | .Ok t => Enclosed s t
  | .Err err => err = .InvalidSegment ∧ ¬ ∃ t, Enclosed s t

theorem enclosed_unique {s a b} (h : Enclosed s a) (g : Enclosed s b) : a = b :=
  NameParse.str_ext (List.append_cancel_right (List.cons.inj (h.1.symm.trans g.1)).2)

private theorem no_variable {s : Str}
    (bad : ¬ ∃ t, Enclosed s t)
    (run : domain.variable s = .ok (.Err .InvalidSegment)) :
    Gives Eq (domain.variable s) (VariableMeaning s) := by
  refine ⟨_,_,run,rfl,?_⟩
  intro a
  cases a with
  | Ok t => simp [VariableMeaning,show ¬ Enclosed s t from fun h => bad ⟨t,h⟩]
  | Err e => simp [VariableMeaning,bad]

private theorem tail_valid {b : Std.U8} {xs} (h : Utf8Valid (b :: xs)) (ascii : b.val < 128) :
    Utf8Valid xs := by
  generalize eq : b :: xs = bs at h
  cases h with
  | nil => cases eq
  | cons unit rest =>
    cases unit with
    | ascii _ => exact (List.cons.inj eq).2.symm ▸ rest
    | two h _ | three h _ _ _ _ | four h _ _ _ _ =>
      rw [← (List.cons.inj eq).1] at h
      omega

private theorem braced {s : Str} {xs : List Std.U8}
    (valid : Utf8Valid s.bytes.val) (eq : s.bytes.val = left :: (xs ++ [right])) :
    ∃ t : Str, t.bytes.val = xs ∧
      (do
        let (_, rest) ← core.str.Str.split_at s ⟨1,by decide⟩
        let n ← core.str.Str.len rest
        let i ← n - (⟨1,by decide⟩ : Std.Usize)
        let (inner,_) ← core.str.Str.split_at rest i
        Result.ok inner) = Result.ok t := by
  have hb : Utf8Boundary s.bytes.val 1 := by
    rw [eq]
    exact ⟨by simp,.cons (.ascii (by decide)) .nil,tail_valid (eq ▸ valid) (by decide)⟩
  obtain ⟨_,rest,split,_,suffix⟩ := (core.str.Str.split_spec s ⟨1,by decide⟩ valid).elim
    And.right (fun h => (h.1 hb).elim)
  have tail : rest.bytes.val = xs ++ [right] := by simpa [eq] using suffix
  have vr : Utf8Valid rest.bytes.val := by rw [suffix]; exact hb.2.2
  have len : rest.bytes.len.val = xs.length + 1 := by simp [tail]
  have room : 1 ≤ rest.bytes.len.val := by omega
  have minus := UScalar.sub_of_le rest.bytes.len (⟨1,by decide⟩ : Std.Usize) room
  generalize hi : (⟨rest.bytes.len.val - 1, _⟩ : Std.Usize) = i at minus
  have index : i.val = xs.length := by rw [← hi]; simp [tail]
  have cut : Utf8Boundary rest.bytes.val i.val := by
    rw [vr.boundary_iff,index,tail]
    simp [right]
  obtain ⟨inner,_,split',first,_⟩ := (core.str.Str.split_spec rest i vr).elim
    And.right (fun h => (h.1 cut).elim)
  refine ⟨inner,by simpa [tail,index] using first,?_⟩
  simp only [split,bind_ok,core.str.Str.len,minus,split']

private theorem endpoints {s : Str} (enough : 3 ≤ s.bytes.val.length) :
    ∃ b xs z, s.bytes.val = b :: (xs ++ [z]) := by
  cases h : s.bytes.val with
  | nil => simp [h] at enough
  | cons b rest =>
    have ne : rest ≠ [] := by rintro rfl; simp [h] at enough
    exact ⟨b,rest.dropLast,rest.getLast ne,congrArg (b :: ·) (List.dropLast_concat_getLast ne).symm⟩

theorem variable_gives (s : Str) (valid : Utf8Valid s.bytes.val) :
    Gives Eq (domain.variable s) (VariableMeaning s) := by
  by_cases few : s.bytes.len < (⟨3,by decide⟩ : Std.Usize)
  · apply no_variable
    · rintro ⟨t,eq,h⟩
      have pos := List.length_pos_iff.mpr h.1.1
      change s.bytes.len.val < 3 at few
      simp [eq] at few
      omega
    · simp [domain.variable,few]
  have enough : 3 ≤ s.bytes.val.length := by
    change ¬ s.bytes.len.val < 3 at few
    simpa using few
  obtain ⟨b,xs,z,eq⟩ := endpoints (s := s) enough
  have first : s.bytes.index_usize ⟨0,by decide⟩ = .ok b := by
    rw [Slice.index_usize_of_lt _ _ (by simp [eq])]
    simp [eq]
  by_cases openBrace : b = left
  case neg =>
    apply no_variable
    · rintro ⟨_,spelled,_⟩
      exact openBrace (List.cons.inj (eq.symm.trans spelled)).1
    · simp only [domain.variable,core.str.Str.as_bytes_eq_ok,bind_ok,ite_eq_right few,first,
        bne_iff_ne.mpr openBrace,ite_true]
  subst b
  have len : s.bytes.len.val = xs.length + 2 := by simp [eq]
  have minus := UScalar.sub_of_le s.bytes.len (⟨1,by decide⟩ : Std.Usize)
    (by change 1 ≤ s.bytes.len.val; omega)
  generalize hi : (⟨s.bytes.len.val - 1, _⟩ : Std.Usize) = i at minus
  have index : i.val = xs.length + 1 := by rw [← hi]; simp [eq]
  have last : s.bytes.index_usize i = .ok z := by
    rw [Slice.index_usize_of_lt _ _ (by simp [eq,index])]
    simp [eq,index]
  by_cases closeBrace : z = right
  case neg =>
    apply no_variable
    · rintro ⟨_,spelled,_⟩
      have e := congrArg List.getLast? (List.cons.inj (eq.symm.trans spelled)).2
      exact closeBrace (by simpa using e)
    · simp only [domain.variable,core.str.Str.as_bytes_eq_ok,bind_ok,ite_eq_right few,first,
        bne_self_eq_false,Bool.false_eq_true,ite_false,minus,last,bne_iff_ne.mpr closeBrace,ite_true]
  subst z
  obtain ⟨t,inner,run⟩ := braced valid eq
  have exec : domain.variable s = (do
      let ok ← domain.token t
      if ok then Result.ok (.Ok t) else Result.ok (.Err .InvalidSegment)) := by
    simp only [domain.variable,core.str.Str.as_bytes_eq_ok,bind_ok,ite_eq_right few,first,
      bne_self_eq_false,Bool.false_eq_true,ite_false,minus,last]
    obtain ⟨⟨_,rest⟩,split,run⟩ := returned.mp run
    obtain ⟨_,length,run⟩ := returned.mp run
    obtain ⟨_,dec,run⟩ := returned.mp run
    obtain ⟨⟨x,_⟩,cut,run⟩ := returned.mp run
    have same : x = t := Result.ok.inj run
    simp only [split,bind_ok,length,dec,cut,same]
  obtain ⟨test,ran,meaning⟩ := token_exact t
  rw [ran,bind_ok] at exec
  cases test with
  | false =>
    refine no_variable ?_ exec
    rintro ⟨u,h,token⟩
    have same := List.append_cancel_right (List.cons.inj (eq.symm.trans h)).2
    exact Bool.false_ne_true (meaning.mpr (by rw [inner,same]; exact token))
  | true =>
    have good : Enclosed s t := ⟨by rw [inner,eq],meaning.mp rfl⟩
    refine ⟨_,_,exec,rfl,?_⟩
    intro a
    cases a with
    | Ok u => exact ⟨fun h => congrArg _ (enclosed_unique h good),
        fun e => (core.result.Result.Ok.inj e).symm ▸ good⟩
    | Err err => simp [VariableMeaning,show ∃ u, Enclosed s u from ⟨_,good⟩]

#print axioms variable_gives
end AuthzProof.PatternLex
