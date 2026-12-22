module
public import AuthzProof.NameFields

/-! §4.2. The binder consumes dotted paths from the catalog. `[]` marks
    expansion, and is not part of the field name used in a decoded row.
    Splits are on ASCII punctuation, never inside a UTF-8 scalar. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.RequestSegments
open NameFields (Bytes octets)

def dot : Std.U8 := ⟨46,by decide⟩

def Marked (bytes : Bytes) : Prop :=
  2 ≤ bytes.length ∧ bytes[bytes.length - 2]? = some ⟨91,by decide⟩ ∧
    bytes[bytes.length - 2 + 1]? = some ⟨93,by decide⟩

open Classical in
noncomputable def label (bytes : Bytes) :=
  if Marked bytes then bytes.take (bytes.length - 2) else bytes

private theorem cut {s : Str} {i : Std.Usize}
    (valid : Utf8Valid s.bytes.val) (boundary : Utf8Boundary s.bytes.val i.val) :
    ∃ l r, core.str.Str.split_at s i = .ok (l,r) ∧
      l.bytes.val = s.bytes.val.take i.val ∧ r.bytes.val = s.bytes.val.drop i.val :=
  (core.str.Str.split_spec s i valid).elim And.right (fun h => (h.1 boundary).elim)

theorem identifier (s : Str) (text : Utf8Valid s.bytes.val) :
    ∃ t, request.field_identifier s = .ok t ∧ t.bytes.val = label s.bytes.val ∧
      Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ s.bytes.val.length := by
  let part := s.bytes
  let n := part.len
  have len : n.val = part.val.length := part.len_val
  have plain (no : ¬ Marked part.val) : s.bytes.val = label s.bytes.val ∧
      Utf8Valid s.bytes.val ∧ s.bytes.val.length ≤ s.bytes.val.length :=
    ⟨by rw [label,ite_eq_right no],text,Nat.le_refl _⟩
  rw [request.field_identifier,core.str.Str.as_bytes,bind_ok]
  dsimp only
  by_cases fits : n ≥ (⟨2,by decide⟩ : Std.Usize)
  case neg =>
    have lt : ¬ 2 ≤ n.val := fits
    rw [ite_eq_right fits]
    exact ⟨s,rfl,plain (fun h => lt (len ▸ h.1))⟩
  have ge : 2 ≤ n.val := fits
  let i : Std.Usize := ⟨n.val-2,Nat.lt_of_le_of_lt (Nat.sub_le ..) n.bound⟩
  let j : Std.Usize := ⟨n.val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) n.bound⟩
  have lt : i.val < part.val.length := by dsimp [i];omega
  have last : j.val < part.val.length := by dsimp [j];omega
  have marked : Marked part.val ↔
      part.val[i.val] = ⟨91,by decide⟩ ∧ part.val[j.val] = ⟨93,by decide⟩ := by
    unfold Marked
    rw [and_iff_right (by omega),show part.val.length - 2 = i.val by dsimp [i];omega,
      show i.val + 1 = j.val by dsimp [i,j];omega,List.getElem?_eq_getElem lt,
      List.getElem?_eq_getElem last,Option.some.injEq,Option.some.injEq]
  have two : n - (⟨2,by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_of_le _ _ ge
  have one : n - (⟨1,by decide⟩ : Std.Usize) = Result.ok j :=
    UScalar.sub_of_le _ _ (by change 1 ≤ n.val;omega)
  rw [ite_eq_left fits,two,bind_ok,Slice.index_usize_of_lt part i lt,bind_ok]
  by_cases left : part.val[i.val] = ⟨91,by decide⟩
  case neg =>
    rw [ite_eq_right left]
    exact ⟨s,rfl,plain (fun h => left (marked.mp h).1)⟩
  rw [ite_eq_left left,one,bind_ok,Slice.index_usize_of_lt part j last,bind_ok]
  by_cases right : part.val[j.val] = ⟨93,by decide⟩
  case neg =>
    rw [ite_eq_right right]
    exact ⟨s,rfl,plain (fun h => right (marked.mp h).2)⟩
  have boundary : Utf8Boundary part.val i.val :=
    (text.boundary_iff _).mpr ⟨Nat.le_of_lt lt,by rw [List.drop_eq_getElem_cons lt,left];rfl⟩
  obtain ⟨t,_,run,eq,_⟩ := cut (s := s) (i := i) text boundary
  rw [ite_eq_left right,bind_ok,run,bind_ok]
  simp only [alloc.string.String.from_str]
  refine ⟨t,rfl,?_,eq.symm ▸ boundary.2.1,by rw [eq,List.length_take];omega⟩
  rw [eq,label,ite_eq_left (marked.mpr ⟨left,right⟩)]
  simp [i,n,part]

private theorem after_dot {xs : Bytes} (h : Utf8Valid (dot::xs)) : Utf8Valid xs := by
  generalize eq : dot::xs = bytes at h
  cases h with
  | nil => cases eq
  | cons scalar valid =>
    cases scalar with
    | ascii _ => exact (List.cons.inj eq).2.symm ▸ valid
    | two h _ | three h _ _ _ _ | four h _ _ _ _ =>
      rw [← (List.cons.inj eq).1] at h
      have small : dot.val = 46 := rfl
      omega

private abbrev State := core.slice.iter.Iter Std.U8 × Std.Usize × Std.Usize × Vec Str
private abbrev step (path : Str) (st : State) :=
  request.split_segments_loop.body path st.1 st.2.1 st.2.2.1 st.2.2.2

private theorem run (s : Str) (valid : Utf8Valid s.bytes.val)
    (room : s.bytes.val.length + 1 < UScalarTy.Usize.size)
    (xs cur : Bytes) (out : Vec Str) (start pos : Std.Usize)
    (suffix : s.bytes.val.drop start.val = cur ++ xs)
    (boundary : Utf8Boundary s.bytes.val start.val)
    (atField : pos.val = start.val + cur.length)
    (clean : dot ∉ cur) (count : out.val.length ≤ start.val)
    (utf : ∀ t ∈ out.val, Utf8Valid t.bytes.val) :
    ∃ n last parts, n ≤ xs.length + 1 ∧
      Runs (step s) (⟨xs⟩,start,pos,out) n (.ok (last,parts)) ∧
      Utf8Boundary s.bytes.val last.val ∧ parts.val.length ≤ s.bytes.val.length ∧
      (∀ t ∈ parts.val, Utf8Valid t.bytes.val) ∧
      parts.val.map octets ++ [label (s.bytes.val.drop last.val)] =
        out.val.map octets ++ ((cur ++ xs).splitOn dot).map label := by
  induction xs generalizing cur out start pos with
  | nil =>
    exact ⟨1,_,out,Nat.le_refl _,.done rfl,boundary,Nat.le_trans count boundary.1,utf,
      by simp [suffix,List.splitOn_eq_singleton clean]⟩
  | cons b xs ih =>
    have len := congrArg List.length suffix
    simp only [List.length_drop,List.length_append,List.length_cons] at len
    let next : Std.Usize := ⟨pos.val+1,by omega⟩
    have inc : pos + (⟨1,by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_eq_ok_iff.mpr rfl
    by_cases sep : b = dot
    · subst b
      obtain ⟨_,tail,left,_,after⟩ := cut (s := s) (i := start) valid boundary
      have eq := after.trans suffix
      have text : Utf8Valid tail.bytes.val := after.symm ▸ boundary.2.2
      let size : Std.Usize := ⟨cur.length,by omega⟩
      have minus : pos - start = Result.ok size := UScalar.sub_eq_ok_iff.mpr (by dsimp [size];omega)
      have atDot : Utf8Boundary tail.bytes.val size.val :=
        (text.boundary_iff _).mpr (by simp [eq,size,dot])
      obtain ⟨part,_,right,before,_⟩ := cut (s := tail) (i := size) text atDot
      obtain ⟨name,read,spelling,good,_⟩ := identifier part (before.symm ▸ atDot.2.1)
      have bytes : octets name = label cur := by simpa [octets,before,eq,size] using spelling
      have rest : s.bytes.val.drop next.val = xs := by
        have nextAt : next.val = start.val + (cur.length + 1) := by simp [next,atField,Nat.add_assoc]
        rw [nextAt,← List.drop_drop,suffix,← List.drop_drop,List.drop_append_length];rfl
      have remaining : Utf8Valid xs := by apply after_dot;simpa [eq,size] using atDot.2.2
      have following : Utf8Boundary s.bytes.val next.val :=
        (valid.boundary_iff _).mpr ⟨by dsimp [next];omega,by
          rw [rest]; exact ((remaining.boundary_iff 0).mp ⟨Nat.zero_le _,.nil,remaining⟩).2⟩
      let grown : Vec Str := ⟨out.val ++ [name],by simp;omega⟩
      have push : out.push name = .ok grown := Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨n,last,parts,bound,exec,cut',fit,all,result⟩ :=
        ih [] grown next next (by simpa using rest) following rfl (by simp)
           (by simp [grown,next];omega) (by
             intro t ht
             rcases List.mem_append.mp ht with h | h
             · exact utf _ h
             · exact List.mem_singleton.mp h ▸ good)
      refine ⟨n+1,_,_,Nat.succ_le_succ bound,.cont ?_ exec,cut',fit,all,?_⟩
      · simp only [step,request.split_segments_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
          bind_ok,dot,ite_true,left,minus,right,read,push,inc]
      rw [result,List.splitOn_append_cons_self_of_not_mem clean]
      simp [grown,bytes]
    obtain ⟨n,last,parts,bound,exec,cut',fit,all,result⟩ := ih (cur ++ [b]) out start next
      (by simpa using suffix) boundary (by simp [next,atField,Nat.add_assoc])
      (by simp [clean,Ne.symm sep]) count utf
    refine ⟨n+1,_,_,Nat.succ_le_succ bound,.cont ?_ exec,cut',fit,all,by simpa using result⟩
    unfold dot at sep
    simp only [step,request.split_segments_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
      bind_ok,ite_eq_right sep,inc]

theorem split (path : Str) (valid : Utf8Valid path.bytes.val)
    (room : path.bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, request.split_segments path = .ok out ∧
      out.val.map octets = (path.bytes.val.splitOn dot).map label ∧
      out.val.length ≤ path.bytes.val.length + 1 ∧ ∀ t ∈ out.val, Utf8Valid t.bytes.val := by
  obtain ⟨n,last,parts,limit,steps,boundary,fit,all,result⟩ :=
    run path valid room path.bytes.val [] (Vec.new Str) ⟨0,by decide⟩ ⟨0,by decide⟩
      rfl ⟨Nat.zero_le _,.nil,valid⟩ rfl (by simp) (Nat.zero_le _) (by simp)
  have scan : request.split_segments_loop ⟨path.bytes.val⟩ path ⟨0,by decide⟩ ⟨0,by decide⟩
      (Vec.new Str) = .ok (last,parts) := steps.iterate_eq limit
  obtain ⟨_,tail,cut',_,suffix⟩ := cut (s := path) (i := last) valid boundary
  obtain ⟨field,read,spelling,good,_⟩ := identifier tail (suffix.symm ▸ boundary.2.2)
  have space : parts.val.length + 1 < UScalarTy.Usize.size := by omega
  refine ⟨⟨parts.val ++ [field],by simpa using space⟩,?_,?_,by simp;omega,?_⟩
  · simp only [request.split_segments,core.str.Str.as_bytes,core.slice.iter.into_iter_eq_ok,
      bind_ok,scan,cut',read,Vec.push_of_lt _ _ space]
  · simpa [octets,spelling,suffix] using result
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact all _ h
    · exact List.mem_singleton.mp h ▸ good

theorem split_iff (path : Str) (valid : Utf8Valid path.bytes.val)
    (room : path.bytes.val.length + 1 < UScalarTy.Usize.size) (parts : Vec Str) :
    request.split_segments path = .ok parts ↔
      parts.val.map octets = (path.bytes.val.splitOn dot).map label := by
  obtain ⟨out,call,eq,_,_⟩ := split path valid room
  rw [call,Result.ok.injEq]
  have sameText (a b : Str) (same : octets a = octets b) : a = b := by
    cases a
    cases b
    exact congrArg Str.mk (Slice.val_inj same)
  exact ⟨fun h => h ▸ eq, fun h => Slice.val_inj ((List.map_inj_right sameText).mp (eq.trans h.symm))⟩

theorem split_room_of_live_str (s : Str) (live : s.bytes.val.length ≤ 9223372036854775807) :
    s.bytes.val.length + 1 < UScalarTy.Usize.size :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ live) (by decide)

#print axioms split
#print axioms split_iff

private theorem unicode_and_empty_suffix :
    request.split_segments (Str.ofBytes [97,91,93,46,206,178,46]) =
      .ok ⟨[Str.ofBytes [97],Str.ofBytes [206,178],Str.ofBytes []],by decide⟩ := rfl

end AuthzProof.RequestSegments
