module
public import AuthzProof.NameFields
public import AuthzProof.NameParse
public import AuthzProof.Text
public import AuthzProof.Gives

/-! §4.3. Echo spelling, including malformed names, without interpolation
    or partial UTF-8 scalars. The limit counts the bytes of the *output*. A
    spelling that does not fit ends in an ellipsis, which counts as well. -/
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

def Escaped (bs : Bytes) : Bytes := bs.flatMap Piece

/-- As much of `bs` as takes at most `limit` bytes once escaped, in whole UTF-8 scalars. -/
def Longest (limit : Nat) (bs : Bytes) (n : Nat) : Prop :=
  Utf8Boundary bs n ∧ (Escaped (bs.take n)).length ≤ limit ∧
    ∀ m, Utf8Boundary bs m → (Escaped (bs.take m)).length ≤ limit → m ≤ n

/-- What a diagnostic shows of a supplied name. -/
def Echo (bs out : Bytes) : Prop :=
  ((Escaped bs).length ≤ 1024 ∧ out = Escaped bs) ∨
  (1024 < (Escaped bs).length ∧ ∃ n, Longest 1021 bs n ∧ out = Escaped (bs.take n) ++ (Str.ofBytes [46,46,46]).bytes.val)

theorem Longest.unique {limit bs n m} (h : Longest limit bs n) (g : Longest limit bs m) : n = m :=
  Nat.le_antisymm (g.2.2 n h.1 h.2.1) (h.2.2 m g.1 g.2.1)

theorem Echo.unique {xs ys zs} (h : Echo xs ys) (g : Echo xs zs) : ys = zs := by
  rcases h with ⟨a,rfl⟩ | ⟨a,n,h,rfl⟩ <;> rcases g with ⟨b,rfl⟩ | ⟨b,m,g,rfl⟩
  · rfl
  · omega
  · omega
  · rw [h.unique g]

theorem Echo.bound {xs ys} (h : Echo xs ys) : ys.length ≤ 1024 := by
  rcases h with ⟨a,rfl⟩ | ⟨_,n,h,rfl⟩
  · exact a
  · have := h.2.1
    rw [List.length_append]; change _ + 3 ≤ _; omega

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

theorem piece_size (b : Std.U8) : 1 ≤ (Piece b).length ∧ (Piece b).length ≤ 2 := by
  have pos : ∀ s, Escape b = some s → 1 ≤ s.bytes.val.length := by
    intro s h
    unfold Escape at h
    split at h <;> try split at h
    all_goals cases h <;> decide
  cases e : Escape b with
  | none => simp [Piece,e]
  | some s => simpa only [Piece,e] using ⟨pos s e,(escaped e).2.1⟩

theorem width (b : Std.U8) : ∃ n, name.width b = .ok n ∧ n.val = (Piece b).length := by
  simp only [name.width,escape,bind_ok,Piece]
  cases Escape b with
  | none => exact ⟨_,rfl,rfl⟩
  | some s => exact ⟨_,rfl,Slice.len_val _⟩

theorem taken {bs : Bytes} {i : Nat} (h : i < bs.length) : Escaped (bs.take (i+1)) = Escaped (bs.take i) ++ Piece bs[i] := by
  rw [List.take_succ_eq_append_getElem h,Escaped,List.flatMap_append]; simp [Escaped]

theorem grows (bs : Bytes) {i j : Nat} (h : i ≤ j) : (Escaped (bs.take i)).length ≤ (Escaped (bs.take j)).length := by
  obtain ⟨rest,split⟩ : bs.take i <+: bs.take j := by
    have := List.take_prefix i (bs.take j); rwa [List.take_take,Nat.min_eq_left h] at this
  rw [← split,Escaped,Escaped,List.flatMap_append,List.length_append]; exact Nat.le_add_right ..

/-- How many bytes from the front fit, whether or not they end between scalars. -/
def Reach (bs : Bytes) (limit n : Nat) : Prop :=
  n ≤ bs.length ∧ (Escaped (bs.take n)).length ≤ limit ∧ (n < bs.length → limit < (Escaped (bs.take (n+1))).length)

private theorem reach (bs : Slice Std.U8) (limit : Std.Usize) (small : limit.val ≤ 1024) :
    ∃ n, name.reach bs limit = .ok n ∧ Reach bs.val limit.val n.val := by
  let body := fun z : Std.Usize × Std.Usize => name.reach_loop.body bs limit z.1 z.2
  have fits := bs.bound
  suffices ∀ k (size i : Std.Usize), i.val + k = bs.val.length → size.val = (Escaped (bs.val.take i.val)).length → size.val ≤ limit.val →
      ∃ steps n, steps ≤ k + 1 ∧ Runs body (size,i) steps (.ok n) ∧ Reach bs.val limit.val n.val by
    obtain ⟨steps,n,le,run,spec⟩ := this bs.val.length ⟨0,by decide⟩ ⟨0,by decide⟩ (Nat.zero_add _) rfl (Nat.zero_le _)
    exact ⟨n,run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - 0; omega)),spec⟩
  intro k
  induction k with
  | zero =>
    intro size i at_ cost under
    refine ⟨1,i,Nat.le_refl _,.done ?_,by omega,cost ▸ under,fun lt => by omega⟩
    have stop : ¬ i < Slice.len bs := by change ¬ i.val < (Slice.len bs).val; rw [Slice.len_val]; omega
    simp only [body,name.reach_loop.body,stop,ite_false]
  | succ k ih =>
    intro size i at_ cost under
    have lt : i.val < bs.val.length := by omega
    have go : i < Slice.len bs := by change i.val < (Slice.len bs).val; rwa [Slice.len_val]
    obtain ⟨w,wide,count⟩ := width bs.val[i.val]
    have two := (piece_size bs.val[i.val]).2
    have big : 2000 < UScalarTy.Usize.size := by decide
    let more : Std.Usize := ⟨size.val + w.val,by omega⟩
    let next : Std.Usize := ⟨i.val + 1,by omega⟩
    have add : size + w = Result.ok more := UScalar.add_eq_ok_iff.mpr rfl
    have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    have total : more.val = (Escaped (bs.val.take (i.val+1))).length := by rw [taken lt,List.length_append]; dsimp only [more]; omega
    by_cases room : more.val ≤ limit.val
    · obtain ⟨steps,n,le,run,spec⟩ := ih more next (by dsimp only [next]; omega) total room
      refine ⟨steps+1,n,by omega,.cont ?_ run,spec⟩
      have room : more ≤ limit := room
      simp only [body,name.reach_loop.body,go,ite_true,Slice.index_usize_of_lt bs i lt,bind_ok,wide,add,room,inc]
    · refine ⟨1,i,by omega,.done ?_,by omega,cost ▸ under,fun _ => by omega⟩
      have room : ¬ more ≤ limit := room
      simp only [body,name.reach_loop.body,go,ite_true,Slice.index_usize_of_lt bs i lt,bind_ok,wide,add,room,ite_false]

private theorem back (bs : Slice Std.U8) (valid : Utf8Valid bs.val) : ∀ n (i : Std.Usize), i.val = n → n < bs.val.length → n ≤ 1024 →
    ∃ e, name.fitting_loop bs i = .ok e ∧ e.val ≤ n ∧ Utf8Boundary bs.val e.val ∧ ∀ m, Utf8Boundary bs.val m → m ≤ n → m ≤ e.val := by
  have steps : ∀ n (i : Std.Usize), i.val = n → n < bs.val.length → ∃ k e, k ≤ n + 1 ∧ Runs (name.fitting_loop.body bs) i k (.ok e) ∧
      e.val ≤ n ∧ Utf8Boundary bs.val e.val ∧ ∀ m, Utf8Boundary bs.val m → m ≤ n → m ≤ e.val := by
    intro n
    induction n with
    | zero =>
      intro i at_ lt
      have stop : ¬ i > (⟨0,by decide⟩ : Std.Usize) := by change ¬ 0 < i.val; omega
      refine ⟨1,i,Nat.le_refl _,.done (by simp only [name.fitting_loop.body,stop,ite_false]),by omega,?_,fun m _ le => by omega⟩
      rw [at_]; exact ⟨Nat.zero_le _,.nil,valid⟩
    | succ n ih =>
      intro i at_ lt
      have go : i > (⟨0,by decide⟩ : Std.Usize) := by change 0 < i.val; omega
      have inside : i.val < bs.val.length := by omega
      have high : bs.val[i.val] ≥ (⟨128,by decide⟩ : Std.U8) ↔ 128 ≤ bs.val[i.val].val := Iff.rfl
      have low : bs.val[i.val] < (⟨192,by decide⟩ : Std.U8) ↔ bs.val[i.val].val < 192 := Iff.rfl
      have here : Utf8Boundary bs.val i.val ↔ ¬ (128 ≤ bs.val[i.val].val ∧ bs.val[i.val].val < 192) := by
        rw [valid.boundary_iff,List.drop_eq_getElem_cons inside]
        simp only [List.head?_cons,Option.any_some,Bool.and_eq_false_iff,decide_eq_false_iff_not]
        constructor
        · rintro ⟨_,h⟩; omega
        · intro h; exact ⟨by omega,by omega⟩
      by_cases middle : 128 ≤ bs.val[i.val].val ∧ bs.val[i.val].val < 192
      · let prev : Std.Usize := ⟨n,by have := i.bound; omega⟩
        have dec : i - (⟨1,by decide⟩ : Std.Usize) = Result.ok prev := UScalar.sub_eq_ok_iff.mpr (by dsimp only [prev]; omega)
        obtain ⟨k,e,le,run,small,edge,most⟩ := ih prev rfl (by omega)
        refine ⟨k+1,e,by omega,.cont ?_ run,by omega,edge,fun m b le => ?_⟩
        · simp only [name.fitting_loop.body,go,ite_true,Slice.index_usize_of_lt bs i inside,bind_ok,high,middle.1,low,middle.2,dec]
        · by_cases last : m = n + 1
          · subst last; rw [← at_] at b; exact (here.mp b middle).elim
          · exact most m b (by omega)
      · refine ⟨1,i,by omega,.done ?_,by omega,here.mpr middle,fun m _ le => by omega⟩
        simp only [name.fitting_loop.body,go,ite_true,Slice.index_usize_of_lt bs i inside,bind_ok,high,low]
        by_cases h : 128 ≤ bs.val[i.val].val
        · simp only [h,ite_true]; rw [ite_eq_right (by omega)]
        · simp only [h,ite_false]
  intro n i at_ lt small
  obtain ⟨k,e,le,run,rest⟩ := steps n i at_ lt
  have := bs.bound
  exact ⟨e,run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - i.val; have : 3000 < UScalarTy.Usize.size := by decide
                                               omega)),rest⟩

private theorem fitting (s : Str) (valid : Utf8Valid s.bytes.val) : ∃ n, name.fitting s = .ok n ∧ Utf8Boundary s.bytes.val n.val ∧
    (((Escaped s.bytes.val).length ≤ 1024 ∧ n.val = s.bytes.val.length) ∨ (1024 < (Escaped s.bytes.val).length ∧ n.val < s.bytes.val.length ∧ Longest 1021 s.bytes.val n.val)) := by
  obtain ⟨n,run,le,under,over⟩ := reach s.bytes name.DIAGNOSTIC (Nat.le_refl _)
  have whole : s.bytes.val.take s.bytes.val.length = s.bytes.val := List.take_length
  simp only [name.fitting,core.str.Str.as_bytes,bind_ok,run]
  by_cases all : n.val = s.bytes.val.length
  · have same : n = Slice.len s.bytes := UScalar.val_inj (by rw [Slice.len_val]; exact all)
    refine ⟨_,by simp only [same,ite_true],?_,.inl ⟨?_,Slice.len_val _⟩⟩
    · rw [Slice.len_val]; exact ⟨Nat.le_refl _,by rw [whole]; exact valid,by simp [Utf8Valid.nil]⟩
    · rw [all,whole] at under; exact under
  · have differ : ¬ n = Slice.len s.bytes := fun e => all (by rw [e,Slice.len_val])
    have long : 1024 < (Escaped s.bytes.val).length := by
      have := over (by omega)
      have more := grows s.bytes.val (i := n.val+1) (j := s.bytes.val.length) (by omega)
      rw [whole] at more
      exact Nat.lt_of_lt_of_le this more
    let limit : Std.Usize := ⟨1021,by decide⟩
    have less : name.DIAGNOSTIC - (⟨3,by decide⟩ : Std.Usize) = Result.ok limit := rfl
    obtain ⟨r,go,rle,runder,rover⟩ := reach s.bytes limit (by decide)
    have inside : r.val < s.bytes.val.length := by
      refine Nat.lt_of_le_of_ne rle fun e => ?_
      rw [e,whole] at runder; change _ ≤ 1021 at runder; omega
    have small : r.val ≤ 1024 := by
      have each : ∀ i, i ≤ s.bytes.val.length → i ≤ (Escaped (s.bytes.val.take i)).length := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro h
          have := ih (by omega); have := (piece_size (s.bytes.val[i]'(by omega))).1
          rw [taken (by omega),List.length_append]; omega
      have := each r.val rle; change _ ≤ 1021 at runder; omega
    obtain ⟨e,stop,ele,edge,most⟩ := back s.bytes valid r.val r rfl inside small
    refine ⟨e,by simp only [differ,ite_false,less,bind_ok,go,stop],edge,.inr ⟨long,by omega,edge,Nat.le_trans (grows _ ele) runder,fun m b fits => most m b ?_⟩⟩
    refine Nat.le_of_not_lt fun lt => ?_
    have := Nat.le_trans (grows s.bytes.val (i := r.val+1) (j := m) lt) fits
    have := rover inside
    change 1021 < _ at this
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
private abbrev End := Str × Std.Usize
private abbrev step (s : Str) (st : State) :=
  name.diagnostic_loop.body s st.1 st.2.1 st.2.2.1 st.2.2.2

private def Flushed (s : Str) (st : End) (result : Str) : Prop :=
  ∃ l tail, core.str.Str.split_at s st.2 = .ok (l,tail) ∧ alloc.string.String.push_str st.1 tail = .ok result

private theorem flush (s : Str) (valid : Utf8Valid s.bytes.val)
    (out : Str) (start pos : Std.Usize) (cur xs : Bytes)
    (split : s.bytes.val.drop start.val = cur ++ xs)
    (bound : Utf8Boundary s.bytes.val start.val)
    (index : pos.val = start.val + cur.length)
    (room : out.bytes.val.length + cur.length < UScalarTy.Usize.size)
    (next : xs.head?.any (fun b => 128 ≤ b.val && b.val < 192) = false) :
    ∃ l tail chunk rest size text, core.str.Str.split_at s start = .ok (l,tail) ∧
      pos - start = Result.ok size ∧ core.str.Str.split_at tail size = .ok (chunk,rest) ∧
      alloc.string.String.push_str out chunk = .ok text ∧ text.bytes.val = out.bytes.val ++ cur ∧ Utf8Valid xs := by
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
  exact ⟨l,tail,chunk,rest,size,joined,cut,minus,run,add,bytes.trans (by rw [part]),
    by simpa [eq,size] using boundary.2.2⟩

private theorem before {b : Std.U8} (h : ¬ Utf8Continuation b) (xs : Bytes) :
    (b::xs).head?.any (fun x => 128 ≤ x.val && x.val < 192) = false := by
  simp [Utf8Continuation] at h
  simp; omega

private theorem run (s : Str) (valid : Utf8Valid s.bytes.val)
    (xs cur : Bytes) (out : Str) (start pos : Std.Usize)
    (split : s.bytes.val.drop start.val = cur ++ xs)
    (bound : Utf8Boundary s.bytes.val start.val)
    (index : pos.val = start.val + cur.length)
    (room : out.bytes.val.length + cur.length + 2 * xs.length < UScalarTy.Usize.size) :
    ∃ n st result, n ≤ xs.length + 1 ∧
      Runs (step s) (⟨xs⟩,out,start,pos) n (.ok st) ∧ Flushed s st result ∧
      result.bytes.val = out.bytes.val ++ cur ++ Escaped xs := by
  induction xs generalizing cur out start pos with
  | nil =>
    obtain ⟨l,tail,cut,_,suffix⟩ := (core.str.Str.split_spec s start valid).elim
      And.right (fun h => (h.1 bound).elim)
    have same : tail.bytes.val = cur := by rw [suffix,split,List.append_nil]
    obtain ⟨text,add,bytes⟩ := Text.append out tail (by rw [same]; omega)
    exact ⟨1,(out,start),text,Nat.le_refl _,.done rfl,⟨l,tail,cut,add⟩,by rw [bytes,same]; simp [Escaped]⟩
  | cons b xs ih =>
    have len := congrArg List.length split
    simp only [List.length_append,List.length_drop,List.length_cons] at len room
    have lim := s.bytes.bound
    let next : Std.Usize := ⟨pos.val+1,by omega⟩
    have inc : pos + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    cases e : Escape b with
    | none =>
      obtain ⟨n,st,result,budget,exec,done,eq⟩ :=
        ih (cur ++ [b]) out start next (by simpa using split) bound
          (by simp [next,index,Nat.add_assoc]) (by simp;omega)
      have piece : Piece b = [b] := by rw [Piece,e]
      refine ⟨n+1,st,result,Nat.succ_le_succ budget,.cont ?_ exec,done,by simpa [Escaped,piece] using eq⟩
      simp only [step,name.diagnostic_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,escape,e,inc]
    | some replacement =>
      obtain ⟨small,limit,_⟩ := escaped e
      obtain ⟨l,tail,chunk,after,offset,middle,cut,minus,part,push,eq,validTail⟩ := flush s valid out start pos cur (b::xs) split bound index
        (by omega) (before (by unfold Utf8Continuation;omega) xs)
      obtain ⟨updated,pushed,bytes⟩ := Text.append middle replacement
        (by rw [eq,List.length_append];omega)
      have restOf : s.bytes.val.drop next.val = xs := by
        have offset : next.val = start.val + (cur.length + 1) := by simp [next,index,Nat.add_assoc]
        rw [offset,← List.drop_drop,split,← List.drop_drop,List.drop_append_length];rfl
      have afterText := after_ascii small validTail
      have following : Utf8Boundary s.bytes.val next.val :=
        (valid.boundary_iff _).mpr ⟨by dsimp [next];omega,by rw [restOf];exact
          ((afterText.boundary_iff 0).mp ⟨Nat.zero_le _,.nil,afterText⟩).2⟩
      obtain ⟨n,st,result,budget,exec,last,word⟩ :=
        ih [] updated next next (by simpa using restOf) following rfl
          (by rw [bytes,eq];simp only [List.length_append,List.length_nil];omega)
      have piece : Piece b = replacement.bytes.val := by rw [Piece,e]
      refine ⟨n+1,st,result,Nat.succ_le_succ budget,.cont ?_ exec,last,by simp [word,bytes,eq,piece,Escaped]⟩
      simp only [step,name.diagnostic_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        bind_ok,escape,e,inc,cut,minus,part,push,pushed]

theorem diagnostic (s : Str) (valid : Utf8Valid s.bytes.val) :
    Gives Eq (name.diagnostic s) (fun out => Echo s.bytes.val out.bytes.val) := by
  obtain ⟨n,fit,edge,shown⟩ := fitting s valid
  obtain ⟨kept,omitted,cut,front,behind⟩ := (core.str.Str.split_spec s n valid).elim And.right (fun h => (h.1 edge).elim)
  have text : Utf8Valid kept.bytes.val := front ▸ edge.2.1
  have size : (Escaped kept.bytes.val).length ≤ 1024 := by
    rw [front]
    rcases shown with ⟨h,e⟩ | ⟨_,_,_,h,_⟩
    · rw [e,List.take_length]; exact h
    · omega
  have each : ∀ bs : Bytes, bs.length ≤ (Escaped bs).length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => have := (piece_size b).1; simp only [Escaped,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢; omega
  have few := each kept.bytes.val
  let empty : Str := ⟨alloc.vec.Vec.new _⟩
  obtain ⟨steps,⟨out,start⟩,result,budget,exec,⟨l,tail,part,push⟩,eq⟩ :=
    run kept text kept.bytes.val [] empty ⟨0,by decide⟩ ⟨0,by decide⟩ rfl
      ⟨Nat.zero_le _,.nil,text⟩ rfl (by have : 3000 < UScalarTy.Usize.size := by decide
                                        simp [empty]; omega)
  have scan : name.diagnostic_loop ⟨kept.bytes.val⟩ kept empty ⟨0,by decide⟩ ⟨0,by decide⟩ = .ok (out,start) := exec.iterate_eq budget
  have bytes : result.bytes.val = Escaped (s.bytes.val.take n.val) := by rw [← front]; exact eq
  have init : alloc.string.String.new = .ok empty := rfl
  have none_ : core.str.Str.is_empty omitted = .ok (decide (omitted.bytes.val = [])) := textIsEmpty omitted
  suffices ∃ final, name.diagnostic s = .ok final ∧ Echo s.bytes.val final.bytes.val by
    obtain ⟨final,run,spec⟩ := this
    exact ⟨final,_,run,rfl,fun x => ⟨fun h => NameParse.str_ext (h.unique spec),fun e => e.symm ▸ spec⟩⟩
  simp only [name.diagnostic,fit,cut,init,core.str.Str.as_bytes,core.slice.iter.into_iter_eq_ok,bind_ok,scan,part,push,none_,behind]
  rcases shown with ⟨h,e⟩ | ⟨h,inside,longest⟩
  · refine ⟨result,by simp [e],.inl ⟨h,by rw [bytes,e,List.take_length]⟩⟩
  · obtain ⟨final,add,joined⟩ := Text.append result (Str.ofBytes [46,46,46]) (by
      have : 3000 < UScalarTy.Usize.size := by decide
      have small := longest.2.1
      rw [bytes]; change _ + 3 < _; omega)
    have some_ : ¬ s.bytes.val.drop n.val = [] := by rw [List.drop_eq_nil_iff]; omega
    exact ⟨final,by simp only [some_,decide_false,Bool.false_eq_true,ite_false,add],.inr ⟨h,n.val,longest,by rw [joined,bytes]⟩⟩

#print axioms diagnostic
end AuthzProof.Diagnostic
