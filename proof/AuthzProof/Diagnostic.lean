module
public import AuthzProof.NameFields
public import AuthzProof.NameParse
public import AuthzProof.Text
public import AuthzProof.Gives

/-! §4.3. Echo spelling, including malformed names, without interpolation
    or partial UTF-8 scalars. The budget is measured in *output* bytes at
    the start of a scalar, not in characters of the unescaped input. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Diagnostic

abbrev Bytes := List Std.U8

def Escape (b : Std.U8) : Option Str :=
  match b.val with
  | 10 => some (Str.ofBytes [92,110])
  | 13 => some (Str.ofBytes [92,114])
  | 39 => some (Str.ofBytes [92,39])
  | 92 => some (Str.ofBytes [92,92])
  | n => if n < 32 ∨ n = 127 then some (Str.ofBytes [63]) else none

def Piece (b : Std.U8) : Bytes :=
  match Escape b with
  | some s => s.bytes.val
  | none => [b]

def Stop (n : Nat) (b : Std.U8) : Prop := 65536 ≤ n ∧ ¬ Utf8Continuation b

inductive Render : Nat → Bytes → Bytes → Prop
  | nil {n} : Render n [] []
  | stop {n b xs} : Stop n b → Render n (b::xs) []
  | more {n b xs ys} : ¬ Stop n b → Render (n + (Piece b).length) xs ys →
      Render n (b::xs) (Piece b ++ ys)

theorem Render.unique {n xs ys zs} (h : Render n xs ys) (g : Render n xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases g; rfl
  | stop no => cases g <;> first | rfl | contradiction
  | more go _ ih =>
    cases g with
    | stop h => contradiction
    | more _ next => rw [ih next]

theorem escape (b : Std.U8) : name.escape b = .ok (Escape b) := by
  obtain ⟨n,h⟩ := b
  have lo : (⟨0,by decide⟩ : Std.U8) ≤ ⟨n,h⟩ := Nat.zero_le _
  have hi : (⟨n,h⟩ : Std.U8) ≤ ⟨31,by decide⟩ ↔ n < 32 := by
    change n ≤ 31 ↔ n < 32
    omega
  have bound : UScalarTy.U8.size = 256 := by decide
  simp only [name.escape,Escape,lo,ite_true,hi]
  grind

theorem escaped {b s} (h : Escape b = some s) :
    b.val < 128 ∧ s.bytes.val.length ≤ 2 ∧ Utf8Valid s.bytes.val := by
  unfold Escape at h
  split at h <;> try split at h
  all_goals cases h <;> exact ⟨by omega,by decide,Utf8Valid.of_ascii (by decide)⟩

theorem Render.bound {n xs ys} (h : Render n xs ys) : ys.length ≤ 2 * xs.length := by
  induction h with
  | nil | stop => simp
  | @more n b xs ys _ _ ih =>
    have small : (Piece b).length ≤ 2 := by
      cases e : Escape b with
      | none => simp [Piece,e]
      | some s => simpa only [Piece,e] using (escaped e).2.1
    rw [List.length_append,List.length_cons]
    omega

private theorem after_ascii {b : Std.U8} {xs} (small : b.val < 128)
    (h : Utf8Valid (b :: xs)) : Utf8Valid xs := by
  generalize eq : b :: xs = bytes at h
  cases h with
  | nil => cases eq
  | cons scalar valid =>
    cases scalar with
    | ascii _ => exact (List.cons.inj eq).2.symm ▸ valid
    | two h _ | three h _ _ _ _ | four h _ _ _ _ =>
      rw [← (List.cons.inj eq).1] at h
      omega

private abbrev State := core.slice.iter.Iter Std.U8 × Str × Std.Usize × Std.Usize
private abbrev End := Str × Std.Usize × Std.Usize
private abbrev step (s : Str) (st : State) :=
  name.diagnostic_loop.body s st.1 st.2.1 st.2.2.1 st.2.2.2

private def Flushed (s : Str) (st : End) (result : Str) : Prop :=
  ∃ l tail chunk rest size, core.str.Str.split_at s st.2.1 = .ok (l,tail) ∧
    st.2.2 - st.2.1 = Result.ok size ∧ core.str.Str.split_at tail size = .ok (chunk,rest) ∧
    alloc.string.String.push_str st.1 chunk = .ok result

private theorem flush (s : Str) (valid : Utf8Valid s.bytes.val)
    (out : Str) (start pos : Std.Usize) (cur xs : Bytes)
    (split : s.bytes.val.drop start.val = cur ++ xs)
    (bound : Utf8Boundary s.bytes.val start.val)
    (index : pos.val = start.val + cur.length)
    (room : out.bytes.val.length + cur.length < UScalarTy.Usize.size)
    (next : xs.head?.any (fun b => 128 ≤ b.val && b.val < 192) = false) :
    ∃ text, Flushed s (out,start,pos) text ∧ text.bytes.val = out.bytes.val ++ cur ∧ Utf8Valid xs := by
  obtain ⟨l,tail,cut,_,suffix⟩ := (core.str.Str.split_spec s start valid).elim
    And.right (fun h => (h.1 bound).elim)
  have text : Utf8Valid tail.bytes.val := suffix.symm ▸ bound.2.2
  have eq := suffix.trans split
  let size : Std.Usize := ⟨cur.length,by omega⟩
  have minus : pos - start = Result.ok size := UScalar.sub_eq_ok_iff.mpr (by dsimp [size];omega)
  have boundary : Utf8Boundary tail.bytes.val size.val :=
    (text.boundary_iff _).mpr (by simp [eq,size,next])
  obtain ⟨chunk,rest,run,first,_⟩ := (core.str.Str.split_spec tail size text).elim
    And.right (fun h => (h.1 boundary).elim)
  have part : chunk.bytes.val = cur := by simpa [size,eq] using first
  obtain ⟨joined,add,bytes⟩ := Text.append out chunk (by rw [part];exact room)
  exact ⟨joined,⟨l,tail,chunk,rest,size,cut,minus,run,add⟩,bytes.trans (by rw [part]),
    by simpa [eq,size] using boundary.2.2⟩

private theorem before {b : Std.U8} (h : ¬ Utf8Continuation b) (xs : Bytes) :
    (b::xs).head?.any (fun x => 128 ≤ x.val && x.val < 192) = false := by
  simp [Utf8Continuation] at h
  simp; omega

set_option maxHeartbeats 1800000 in
private theorem run (s : Str) (valid : Utf8Valid s.bytes.val)
    (xs cur : Bytes) (out : Str) (start pos : Std.Usize)
    (split : s.bytes.val.drop start.val = cur ++ xs)
    (bound : Utf8Boundary s.bytes.val start.val)
    (index : pos.val = start.val + cur.length)
    (room : out.bytes.val.length + cur.length + 2 * xs.length < UScalarTy.Usize.size) :
    ∃ n st result rest, n ≤ xs.length + 1 ∧
      Runs (step s) (⟨xs⟩,out,start,pos) n (.ok st) ∧ Flushed s st result ∧
      result.bytes.val = out.bytes.val ++ cur ++ rest ∧
      Render (out.bytes.val.length + cur.length) xs rest := by
  induction xs generalizing cur out start pos with
  | nil =>
    obtain ⟨text,done,eq,_⟩ := flush s valid out start pos cur [] split bound index (by omega) rfl
    exact ⟨1,_,text,[],Nat.le_refl _,.done rfl,done,by simpa using eq,.nil⟩
  | cons b xs ih =>
    have len := congrArg List.length split
    simp only [List.length_append,List.length_drop,List.length_cons] at len room
    have lim := s.bytes.bound
    let next : Std.Usize := ⟨pos.val+1,by omega⟩
    let size : Std.Usize := ⟨cur.length,by omega⟩
    let total : Std.Usize := ⟨out.bytes.val.length + cur.length,by omega⟩
    have inc : pos + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    have sub : pos - start = Result.ok size := UScalar.sub_eq_ok_iff.mpr (by dsimp [size];omega)
    have add : out.bytes.len + size = Result.ok total := UScalar.add_eq_ok_iff.mpr (by
      simp only [total,size,Slice.len_val])
    have full : total ≥ (⟨65536,by decide⟩ : Std.Usize) ↔ 65536 ≤ out.bytes.val.length + cur.length := Iff.rfl
    have ascii : b < (⟨128,by decide⟩ : Std.U8) ↔ b.val < 128 := Iff.rfl
    have lead : b ≥ (⟨192,by decide⟩ : Std.U8) ↔ 192 ≤ b.val := Iff.rfl
    by_cases stop : Stop (out.bytes.val.length + cur.length) b
    · obtain ⟨text,done,eq,_⟩ := flush s valid out start pos cur (b::xs) split bound index
        (by omega) (before stop.2 xs)
      refine ⟨1,_,text,[],by omega,.done ?_,done,by simpa using eq,.stop stop⟩
      simp only [step,name.diagnostic_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        bind_ok,alloc.string.String.len,core.str.Str.len,sub,add,full,stop.1,ite_true,ascii,lead]
      unfold Stop Utf8Continuation at stop
      split <;> first | rfl | rw [ite_eq_left (by omega)]
    cases e : Escape b with
    | none =>
      obtain ⟨n,st,result,rest,budget,exec,done,eq,render⟩ :=
        ih (cur ++ [b]) out start next (by simpa using split) bound
          (by simp [next,index,Nat.add_assoc]) (by simp;omega)
      have piece : Piece b = [b] := by rw [Piece,e]
      refine ⟨n+1,st,result,Piece b ++ rest,Nat.succ_le_succ budget,.cont ?_ exec,done,
        by simpa [piece] using eq,.more stop (by simpa [piece,Nat.add_assoc] using render)⟩
      simp only [step,name.diagnostic_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        bind_ok,alloc.string.String.len,core.str.Str.len,sub,add,full,ascii,lead,escape,e,inc]
      unfold Stop Utf8Continuation at stop
      repeat' split
      all_goals first | rfl | exfalso;omega
    | some replacement =>
      obtain ⟨small,limit,_⟩ := escaped e
      obtain ⟨middle,done,eq,validTail⟩ := flush s valid out start pos cur (b::xs) split bound index
        (by omega) (before (by unfold Utf8Continuation;omega) xs)
      obtain ⟨l,tail,chunk,after,offset,cut,minus,part,push⟩ := done
      have offset_eq : offset = size := Result.ok.inj (minus.symm.trans sub)
      subst offset
      obtain ⟨updated,pushed,bytes⟩ := Text.append middle replacement
        (by rw [eq,List.length_append];omega)
      have restOf : s.bytes.val.drop next.val = xs := by
        have offset : next.val = start.val + (cur.length + 1) := by simp [next,index,Nat.add_assoc]
        rw [offset,← List.drop_drop,split,← List.drop_drop,List.drop_append_length];rfl
      have afterText := after_ascii small validTail
      have following : Utf8Boundary s.bytes.val next.val :=
        (valid.boundary_iff _).mpr ⟨by dsimp [next];omega,by rw [restOf];exact
          ((afterText.boundary_iff 0).mp ⟨Nat.zero_le _,.nil,afterText⟩).2⟩
      obtain ⟨n,st,result,rest,budget,exec,last,word,render⟩ :=
        ih [] updated next next (by simpa using restOf) following rfl
          (by rw [bytes,eq];simp only [List.length_append,List.length_nil];omega)
      have piece : Piece b = replacement.bytes.val := by rw [Piece,e]
      refine ⟨n+1,st,result,Piece b ++ rest,Nat.succ_le_succ budget,.cont ?_ exec,last,
        by simp [word,bytes,eq,piece],.more stop (by simpa [piece,bytes,eq,Nat.add_assoc] using render)⟩
      have low : ¬ 65536 ≤ out.bytes.val.length + cur.length := by
        unfold Stop Utf8Continuation at stop
        omega
      simp only [step,name.diagnostic_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        bind_ok,alloc.string.String.len,core.str.Str.len,sub,add,full,low,ite_false,escape,e,inc,cut,part,
        push,pushed]

theorem diagnostic (s : Str) (valid : Utf8Valid s.bytes.val)
    (room : 2 * s.bytes.val.length < UScalarTy.Usize.size) :
    Gives Eq (name.diagnostic s) (fun out => Render 0 s.bytes.val out.bytes.val) := by
  let empty : Str := ⟨alloc.vec.Vec.new _⟩
  obtain ⟨n,⟨out,start,pos⟩,result,rest,budget,exec,done,eq,render⟩ :=
    run s valid s.bytes.val [] empty ⟨0,by decide⟩ ⟨0,by decide⟩ rfl
      ⟨Nat.zero_le _,.nil,valid⟩ rfl (by simpa [empty] using room)
  have scan : name.diagnostic_loop ⟨s.bytes.val⟩ s empty ⟨0,by decide⟩ ⟨0,by decide⟩ =
      .ok (out,start,pos) := exec.iterate_eq budget
  obtain ⟨l,tail,chunk,after,size,cut,sub,part,push⟩ := done
  have bytes : result.bytes.val = rest := eq
  have spec : Render 0 s.bytes.val result.bytes.val := bytes.symm ▸ render
  refine ⟨result,_,?_,rfl,fun x => ⟨fun h => NameParse.str_ext (h.unique spec),fun e => e.symm ▸ spec⟩⟩
  have init : alloc.string.String.new = .ok empty := rfl
  simp only [name.diagnostic,init,core.str.Str.as_bytes,core.slice.iter.into_iter_eq_ok,
    bind_ok,scan,cut,sub,part,push]

#print axioms diagnostic
end AuthzProof.Diagnostic
