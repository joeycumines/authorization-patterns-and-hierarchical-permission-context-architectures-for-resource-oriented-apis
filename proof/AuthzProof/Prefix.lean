module
public import AuthzProof.Cover
public import AuthzProof.NameParse

/-! Exact spelling and segment-prefix geometry within one service (§3.4).
Copying a prefix uses the invariant connecting the stored spelling to its
components. Equality of names relies on canonical parsing, not a catalog. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter
namespace AuthzProof

private theorem equalLoop (xs : List Std.U8) (right : Slice Std.U8) (i : Std.Usize)
    (fits : i.val + xs.length ≤ right.val.length) :
    ∃ b, name.equal_loop ⟨xs⟩ right i = .ok b ∧
      (b = true ↔ xs <+: right.val.drop i.val) := by
  let body := fun (it, pos) => name.equal_loop.body right it pos
  obtain ⟨n, b, hn, run, meaning⟩ := indexedPrefixRuns right body (fun _ => rfl)
    (by
      intro x tail pos h different
      have cmp : (x != right.val[pos.val]) = true := bne_iff_ne.mpr different
      simp only [body, name.equal_loop.body, IteratorSliceIter.next_cons, bind_ok,
        Slice.index_usize_of_lt _ _ h, cmp, ite_true])
    (by
      intro x tail pos h same
      have cmp : (x != right.val[pos.val]) = false := bne_eq_false_iff_eq.mpr same
      have safe : pos.val + 1 < UScalarTy.Usize.size := by have := right.bound; omega
      have inc := UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize) safe
      refine ⟨⟨pos.val + 1, safe⟩, rfl, ?_⟩
      simp only [body, name.equal_loop.body, IteratorSliceIter.next_cons, bind_ok,
        Slice.index_usize_of_lt _ _ h, cmp, Bool.false_eq_true, ite_false, inc])
    xs i fits
  exact ⟨b, run.iterate_eq hn, meaning⟩

/-- Equal bytes in order, with a full result even on invalid UTF-8 bytes. -/
theorem equalBytes (left right : Slice Std.U8) :
    name.equal left right = .ok (decide (left.val = right.val)) := by
  by_cases lengths : left.val.length = right.val.length
  · have lengths' : left.len = right.len := UScalar.val_inj (by simpa using lengths)
    obtain ⟨b, exec, meaning⟩ := equalLoop left.val right ⟨0, by decide⟩ (by simp [lengths])
    have eq : b = true ↔ left.val = right.val := by
      change b = true ↔ left.val <+: right.val.drop 0 at meaning
      rw [List.drop_zero] at meaning
      exact meaning.trans ⟨fun p => p.eq_of_length lengths, fun h => h ▸ List.prefix_rfl⟩
    have result : b = decide (left.val = right.val) := by cases b <;> simp_all
    simp only [name.equal, lengths', bne_self_eq_false, Bool.false_eq_true, ite_false,
      core.slice.iter.into_iter_eq_ok, bind_ok, exec, result]
  · have unequal : left.len ≠ right.len := fun h => lengths (by simpa using congrArg UScalar.val h)
    have bytes : left.val ≠ right.val := fun h => lengths (congrArg List.length h)
    simp [name.equal, bne_iff_ne.mpr unequal, bytes]

theorem textAsBytes (value : Str) : alloc.string.String.as_bytes value = .ok value.bytes := rfl

theorem textIsEmpty (value : Str) :
    alloc.string.String.is_empty value = .ok (decide (value.bytes.val = [])) := by
  simp [alloc.string.String.is_empty, core.str.Str.is_empty, Vec.is_empty]
  cases value.bytes.val <;> simp

theorem nameRoot : name.Name.root = .ok ⟨Str.ofBytes [], Vec.new Str⟩ := rfl

theorem nameIsRoot (value : name.Name) :
    name.Name.is_root value = .ok (decide (value.segments.val = [])) := by
  simp [name.Name.is_root, Vec.is_empty]
  cases value.segments.val <;> simp

def spelling (segments : List Str) : List Std.U8 :=
  [Slash].intercalate (segments.map NameFields.octets)

theorem spelling_cons (a : Str) (xs : List Str) :
    spelling (a :: xs) = a.bytes.val ++ (if xs = [] then [] else Slash :: spelling xs) := by
  cases xs <;> simp [spelling, NameFields.octets, List.intercalate_cons_cons]

theorem spelling_snoc (xs : List Str) (a : Str) :
    spelling (xs ++ [a]) = spelling xs ++ (if xs = [] then [] else [Slash]) ++ a.bytes.val := by
  induction xs with
  | nil => simp [spelling,NameFields.octets]
  | cons x xs ih =>
    rw [List.cons_append, spelling_cons, spelling_cons x xs, ih]
    cases xs <;> simp [spelling,List.append_assoc]

theorem spelling_prefix {xs ys : List Str} (h : xs <+: ys) : spelling xs <+: spelling ys := by
  obtain ⟨tail,rfl⟩ := h
  induction tail generalizing xs with
  | nil => simp
  | cons x t ih =>
    have h : spelling xs <+: spelling (xs ++ [x]) := by
      rw [spelling_snoc]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    simpa using h.trans (@ih (xs ++ [x]))

def Represented (n : name.Name) : Prop := n.path.bytes.val = spelling n.segments.val

theorem represented {n : name.Name} (h : Canonical n) : Represented n := by
  rcases h with ⟨nil,path⟩ | ⟨_,_,_,_,_,_,path,eq⟩
  · simp [Represented, spelling, nil, path]
  · exact path.trans eq

theorem nameEqualityTrue {a b : name.Name} (ha : Canonical a) (hb : Canonical b) :
    name.Name.Insts.CoreCmpPartialEqName.eq a b = .ok true ↔ a = b := by
  rw [nameEquality, Result.ok.injEq, decide_eq_true_eq]
  refine ⟨fun eq => ?_,fun h => congrArg name.Name.path h⟩
  have same : a.path.bytes.val = b.path.bytes.val := by rw [eq]
  apply NameParse.path_ext same
  rcases ha with ⟨left,empty⟩ | ⟨bytes,left⟩ <;>
    rcases hb with ⟨right,empty'⟩ | ⟨bytes',right⟩
  · simp [left,right]
  · obtain ⟨_,_,path,fields,_,valid⟩ := NameParse.spells_iff_fields.mp right
    have e : bytes' = [] := path.symm.trans (same.symm.trans empty)
    rw [e,List.splitOn_nil] at valid
    exact ((valid [] List.mem_cons_self).1 rfl).elim
  · obtain ⟨_,_,path,fields,_,valid⟩ := NameParse.spells_iff_fields.mp left
    have e : bytes = [] := path.symm.trans (same.trans empty')
    rw [e,List.splitOn_nil] at valid
    exact ((valid [] List.mem_cons_self).1 rfl).elim
  · obtain ⟨_,_,path,fields,_⟩ := NameParse.spells_iff_fields.mp left
    obtain ⟨_,_,path',fields',_⟩ := NameParse.spells_iff_fields.mp right
    rw [fields,fields',← path,← path',same]

private theorem prefix_step (built : name.Name) (x : Str) (xs : List Str) (limit : Std.Usize)
    (rep : Represented built) (keep : built.segments.len ≠ limit)
    (room : built.segments.val.length + 1 < UScalarTy.Usize.size)
    (fits : (spelling (built.segments.val ++ [x])).length < UScalarTy.Usize.size) :
    ∃ next, name.Name.prefix_loop.body limit ⟨x :: xs⟩ built = .ok (.cont (⟨xs⟩,next)) ∧
      Represented next ∧ next.segments.val = built.segments.val ++ [x] := by
  let spelling' : Str := ⟨⟨_,fits⟩⟩
  let next : name.Name := ⟨spelling', ⟨built.segments.val ++ [x],by simpa using room⟩⟩
  refine ⟨next, ?_, rfl,rfl⟩
  have push : built.segments.push x = .ok next.segments := Vec.push_eq_ok_iff.mpr rfl
  simp only [name.Name.prefix_loop.body, IteratorSliceIter.next_cons,bind_ok,ite_eq_right keep,
    nameIsRoot,alloc.string.String.deref,alloc.string.String.as_str,textClone,push]
  have spec : spelling'.bytes.val = built.path.bytes.val ++
      (if built.segments.val = [] then [] else [Slash]) ++ x.bytes.val := by
    rw [rep]; exact spelling_snoc ..
  by_cases empty : built.segments.val = []
  · have app : alloc.string.String.push_str built.path x = .ok spelling' :=
      alloc.string.String.push_str_ok_iff.mpr (by simpa [empty] using spec)
    simp only [empty,decide_true,ite_true,bind_ok,app]; rfl
  · simp only [ite_eq_right empty] at spec
    have enough : (built.path.bytes.val ++ [Slash]).length < UScalarTy.Usize.size := by
      have h := spelling'.bytes.bound
      rw [spec,List.length_append] at h; omega
    let mid : Str := ⟨⟨_,enough⟩⟩
    have sep : alloc.string.String.push_str built.path (Str.ofBytes [47]) = .ok mid :=
      alloc.string.String.push_str_ok_iff.mpr rfl
    have app : alloc.string.String.push_str mid x = .ok spelling' :=
      alloc.string.String.push_str_ok_iff.mpr spec
    simp only [empty,decide_false,Bool.false_eq_true,ite_false,bind_ok,sep,app]; rfl

private theorem prefixLoopRuns (limit : Std.Usize) (xs : List Str) (built : name.Name)
    (rep : Represented built)
    (size : (spelling (built.segments.val ++ xs)).length < UScalarTy.Usize.size)
    (fits : built.segments.val.length + xs.length < UScalarTy.Usize.size)
    (notPast : built.segments.val.length ≤ limit.val) :
    ∃ n out, n ≤ xs.length + 1 ∧
      Runs (fun (it, acc) => name.Name.prefix_loop.body limit it acc)
        (⟨xs⟩, built) n (.ok out) ∧ Represented out ∧
      out.segments.val = built.segments.val ++ xs.take (limit.val - built.segments.val.length) := by
  induction xs generalizing built with
  | nil => exact ⟨1,built,Nat.le_refl _,.done rfl,rep,by simp⟩
  | cons x xs ih =>
    by_cases atLimit : built.segments.val.length = limit.val
    · have stop : built.segments.len = limit := UScalar.val_inj (by simpa using atLimit)
      refine ⟨1,built,by omega,.done ?_,rep,by simp [atLimit]⟩
      simp [name.Name.prefix_loop.body,stop]
    have keep : built.segments.len ≠ limit := fun h =>
      atLimit (by simpa using congrArg UScalar.val h)
    have le : built.segments.val ++ [x] <+: built.segments.val ++ x :: xs :=
      ⟨xs,by simp⟩
    simp only [List.length_cons] at fits
    obtain ⟨next,step,repr,parts⟩ := prefix_step built x xs limit rep keep (by omega)
      (Nat.lt_of_le_of_lt (spelling_prefix le).length_le size)
    have count : next.segments.val.length = built.segments.val.length + 1 := by simp [parts]
    obtain ⟨n,out,bound,run,ok,result⟩ :=
      ih next repr (by simpa [parts] using size) (by omega) (by omega)
    refine ⟨n+1,out,Nat.succ_le_succ bound,.cont step run,ok,?_⟩
    have takeMore : limit.val - built.segments.val.length =
        (limit.val - next.segments.val.length) + 1 := by omega
    rw [result,takeMore,List.take_succ_cons,parts]
    simp

/-- The copy stops at the requested length or the end. The spelling view
    is regenerated from precisely the copied components. -/
theorem namePrefix (value : name.Name) (limit : Std.Usize) (rep : Represented value) :
    ∃ out, name.Name.prefix value limit = .ok out ∧ Represented out ∧
      out.segments.val = value.segments.val.take limit.val := by
  let root : name.Name := ⟨Str.ofBytes [],Vec.new Str⟩
  obtain ⟨n,out,bound,run,ok,parts⟩ :=
    prefixLoopRuns limit value.segments.val root rfl
      (by simpa [root,← (show value.path.bytes.val = _ from rep)] using value.path.bytes.bound)
      (by simpa [root] using value.segments.bound) (Nat.zero_le _)
  have exec : name.Name.prefix_loop ⟨value.segments.val⟩ limit root = .ok out := run.iterate_eq bound
  refine ⟨out,?_,ok,by simpa [root] using parts⟩
  simp only [name.Name.prefix,nameRoot,nameSegments,into_iter_eq_ok,bind_ok]
  exact exec

theorem nameParent (value : name.Name) (rep : Represented value) :
    ∃ out, name.Name.parent value = .ok out ∧ Represented out ∧
      out.segments.val = value.segments.val.take
        (value.segments.val.length - if value.segments.val.length % 2 = 0 then 2 else 1) := by
  let n := value.segments.len
  let zero : Std.Usize := ⟨0,by decide⟩
  let one : Std.Usize := ⟨1,by decide⟩
  let two : Std.Usize := ⟨2,by decide⟩
  have len : n.val = value.segments.val.length := by simp [n]
  unfold name.Name.parent
  by_cases empty : n = zero
  · have size : value.segments.val.length = 0 := len.symm.trans (congrArg UScalar.val empty)
    rw [ite_eq_left empty,nameRoot]
    exact ⟨_,rfl,rfl,by simp [size]⟩
  rw [ite_eq_right empty]
  have positive : n.val ≠ 0 := fun h => empty (UScalar.val_inj h)
  let rem : Std.Usize := ⟨n.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) n.bound⟩
  have modulo : n % two = Result.ok rem := UScalar.mod_eq_ok_iff.mpr ⟨by decide,rfl⟩
  rw [modulo,bind_ok]
  by_cases even : n.val % 2 = 0
  · have enough : two.val ≤ n.val := by change 2 ≤ n.val; omega
    rw [ite_eq_left (show rem = zero from UScalar.val_inj even),bind_ok]
    dsimp only
    rw [UScalar.sub_of_le n two enough,bind_ok,
      ← len,ite_eq_left even]
    exact namePrefix value _ rep
  · have enough : one.val ≤ n.val := Nat.pos_of_ne_zero positive
    have different : rem ≠ zero := fun h => even (congrArg UScalar.val h)
    rw [ite_eq_right different,bind_ok]
    dsimp only
    rw [UScalar.sub_of_le n one enough,bind_ok,← len,ite_eq_right even]
    exact namePrefix value _ rep


/-- The same rule for a declared pattern, or for a range of names whose known
IDs are literals. -/
theorem pattern_parent (p : domain.Pattern) :
    domain.Pattern.parent p = .ok
      ⟨⟨p.atoms.val.take (p.atoms.val.length - if p.atoms.val.length % 2 = 0 then 2 else 1),
        Nat.lt_of_le_of_lt (List.length_take_le' ..) p.atoms.bound⟩⟩ := by
  have pop (v : Vec domain.Atom) : ∃ o w, Vec.pop v = .ok (o, w) ∧ w.val = v.val.take (v.val.length - 1) := by
    exact ⟨_, _, Vec.pop_eq v, List.dropLast_eq_take⟩
  have copy : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by
      cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]
  obtain ⟨o, v, once, hv⟩ := pop p.atoms
  obtain ⟨o', w, twice, hw⟩ := pop v
  let one : Std.Usize := ⟨1, by decide⟩
  let two : Std.Usize := ⟨2, by decide⟩
  have rem : p.atoms.len % two =
      Result.ok ⟨p.atoms.val.length % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) p.atoms.bound⟩ :=
    UScalar.mod_eq_ok_iff.mpr ⟨by decide, by simp [two]⟩
  unfold domain.Pattern.parent
  simp only [copy, bind_ok, once, twice]
  change (do
    let i ← p.atoms.len % two
    if i = one then Result.ok (domain.Pattern.mk v) else Result.ok (domain.Pattern.mk w)) = _
  rw [rem, bind_ok]
  by_cases even : p.atoms.val.length % 2 = 0
  · rw [ite_eq_right fun e => absurd (even.symm.trans (congrArg UScalar.val e)) (by decide)]
    refine congrArg (fun a => Result.ok (domain.Pattern.mk a)) (Slice.val_inj ?_)
    rw [hw, hv, List.take_take, List.length_take]; simp only [ite_eq_left even]; congr 1; omega
  · rw [ite_eq_left (UScalar.val_inj (show p.atoms.val.length % 2 = 1 by omega))]
    refine congrArg (fun a => Result.ok (domain.Pattern.mk a)) (Slice.val_inj ?_)
    simp only [ite_eq_right even]; exact hv

section

private def octets (values : List Nat) (fits : values.length < UScalarTy.Usize.size := by decide) :
    Slice Std.U8 := ⟨values.map (UScalar.wrap .U8), by simpa using fits⟩

private def companies : Str := Str.ofBytes [99, 111, 109, 112, 97, 110, 105, 101, 115]
private def teams : Str := Str.ofBytes [116, 101, 97, 109, 115]
private def widgets : Str := Str.ofBytes [119, 105, 100, 103, 101, 116, 115]
private def settings : Str := Str.ofBytes [115, 101, 116, 116, 105, 110, 103, 115]
private def idA : Str := Str.ofBytes [65]
private def idB : Str := Str.ofBytes [66]
private def idB2 : Str := Str.ofBytes [66, 50]
private def w1 : Str := Str.ofBytes [119, 49]

private def root : name.Name := ⟨Str.ofBytes [], ⟨[], by decide⟩⟩
private def companyA : name.Name := ⟨Str.ofBytes [99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65], ⟨[companies, idA], by decide⟩⟩
private def teamB : name.Name := ⟨Str.ofBytes [99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47, 116, 101, 97, 109, 115, 47, 66], ⟨[companies, idA, teams, idB], by decide⟩⟩
private def teamB2 : name.Name := ⟨Str.ofBytes [99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47, 116, 101, 97, 109, 115, 47, 66, 50], ⟨[companies, idA, teams, idB2], by decide⟩⟩
private def teamWidget : name.Name := ⟨Str.ofBytes [99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47, 116, 101, 97, 109, 115, 47, 66, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49], ⟨[companies, idA, teams, idB, widgets, w1], by decide⟩⟩
private def teamSettings : name.Name := ⟨Str.ofBytes [99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47, 116, 101, 97, 109, 115, 47, 66, 47, 115, 101, 116, 116, 105, 110, 103, 115], ⟨[companies, idA, teams, idB, settings], by decide⟩⟩

example : name.equal (octets [255]) (octets [255]) = .ok true := rfl
example : name.equal (octets [65, 66]) (octets [65, 67]) = .ok false := rfl
example : alloc.string.String.eq idB idB2 = .ok false := rfl
example : alloc.string.String.eq (Str.ofBytes [195,169]) (Str.ofBytes [101,204,129]) = .ok false := rfl
example : alloc.string.String.as_bytes idB2 = .ok (octets [66, 50]) := rfl
example : alloc.string.String.is_empty (Str.ofBytes []) = .ok true := rfl
example : alloc.string.String.is_empty idB = .ok false := rfl

example : name.Name.root = .ok root := rfl
example : name.Name.is_root root = .ok true := rfl
example : name.Name.is_root teamB = .ok false := rfl
example : name.Name.impl.segments root = .ok ⟨[], by decide⟩ := rfl
example : name.Name.impl.segments teamB = .ok ⟨[companies, idA, teams, idB], by decide⟩ := rfl
example : name.Name.from_bytes ⟨[], by decide⟩ = .ok (.Err .InvalidSegment) := rfl
example : name.Name.from_bytes (octets [237, 160, 128]) = .ok (.Err .InvalidUtf8) := rfl
example :
    name.Name.from_bytes (octets [99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47,
      116, 101, 97, 109, 115, 47, 66]) = .ok (.Ok teamB) := rfl

example : name.Name.covers teamB teamB2 = .ok false := rfl
example : name.Name.covers teamB teamWidget = .ok true := rfl
example : name.Name.covers teamWidget teamB = .ok false := rfl
example : name.Name.covers root teamB = .ok true := rfl
example : name.Name.covers teamB root = .ok false := rfl
example : name.Name.covers root root = .ok true := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq teamB teamB2 = .ok false := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq teamB teamWidget = .ok false := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq teamB teamB = .ok true := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq root root = .ok true := rfl

example : name.Name.prefix teamWidget ⟨4, by decide⟩ = .ok teamB := rfl
example : name.Name.prefix teamWidget ⟨0, by decide⟩ = .ok root := rfl
example : name.Name.prefix teamWidget ⟨18446744073709551615, by decide⟩ = .ok teamWidget := rfl
example : name.Name.parent teamWidget = .ok teamB := rfl
example : name.Name.parent teamSettings = .ok teamB := rfl
example : name.Name.parent companyA = .ok root := rfl
example : name.Name.parent root = .ok root := rfl

-- Equality reads the spelling; canonicality ties it to the segment view.
#print axioms nameParent
#print axioms nameEqualityTrue
end
end AuthzProof
