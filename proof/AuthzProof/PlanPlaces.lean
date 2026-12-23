module
public import AuthzProof.Alias
public import AuthzProof.NameParse
public import AuthzProof.Scan
public import AuthzProof.Primitives

/-! Direct addresses (§§3.4, 4.2). A concrete name is checked against its
    binding patterns. The wildcard spelling can leave only declared ID
    variables open and retains the first matching pattern. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.PlanPlaces
open Hierarchy
open Scan (First)
open scoped Classical

def Dash : Str := Str.ofBytes [45]

inductive Narrow (wild : List Str) : domain.Atom → Str → domain.Atom → Prop
  | openId {v} : v ∈ wild → Narrow wild (.Id v) Dash (.Id v)
  | literal {s} : s ≠ Dash → Segment s.bytes.val → Narrow wild (.Literal s) s (.Literal s)
  | id {v s} : s ≠ Dash → Segment s.bytes.val → Narrow wild (.Id v) s (.Literal s)

inductive Narrowed (wild : List Str) : List domain.Atom → List Str → List domain.Atom → Prop
  | nil : Narrowed wild [] [] []
  | cons : Narrow wild p s q → Narrowed wild ps ss qs → Narrowed wild (p :: ps) (s :: ss) (q :: qs)

def Narrows (wild : List Str) (p : domain.Pattern) (parts : List Str) (q : domain.Pattern) : Prop :=
  Narrowed wild p.atoms.val parts q.atoms.val

theorem Narrow.unique {wild p s x y} (hx : Narrow wild p s x) (hy : Narrow wild p s y) :
    x = y := by
  cases hx <;> cases hy <;> first | rfl | contradiction

theorem Narrowed.unique {wild ps ss xs ys} (hx : Narrowed wild ps ss xs)
    (hy : Narrowed wild ps ss ys) : xs = ys := by
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | cons h _ ih =>
    cases hy with
    | cons h' tail => rw [h.unique h', ih tail]

theorem Narrowed.lengths {wild ps ss xs} (h : Narrowed wild ps ss xs) :
    ps.length = ss.length ∧ xs.length = ps.length := by
  induction h <;> simp_all

theorem atom_clone (a : domain.Atom) : domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> rfl

theorem text_ne (a b : Str) :
    core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString a b =
      .ok (!decide (a = b)) := by
  rw [Primitives.trait_ne_exact]
  change (match alloc.string.String.eq a b with
    | .ok v => Result.ok (!v)
    | .fail e => Result.fail e
    | .exhausted => Result.exhausted) = _
  rw [textEquality a b]

private theorem dash_eq (s : Str) : Str.eq s Dash = .ok (decide (s = Dash)) :=
  textEquality s Dash

private theorem restrict_step (p : Vec domain.Atom) (wild : Slice Str)
    (out : Vec domain.Atom) (a : domain.Atom) (s : Str) (rest : List Str)
    (read : p.val[out.val.length]? = some a) :
    (request.restrict_loop.body p wild ⟨s :: rest⟩ out = .ok (.done none) ∧
      ∀ q, ¬ Narrow wild.val a s q) ∨
    (∃ q grown, request.restrict_loop.body p wild ⟨s :: rest⟩ out = .ok (.cont (⟨rest⟩,grown)) ∧
      grown.val = out.val ++ [q] ∧ Narrow wild.val a s q) := by
  classical
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp read
  have fit : out.val.length + 1 < UScalarTy.Usize.size := by have := p.bound; omega
  have atAtom : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom) p out.len = .ok a := by
    rw [Vec.index_usize_eq]
    apply Slice.index_usize_eq_ok_iff.mpr
    exact ⟨by simpa using inside,by simpa using eq⟩
  have grow (q : domain.Atom) :
      ∃ grown, out.push q = .ok grown ∧ grown.val = out.val ++ [q] :=
    ⟨⟨out.val ++ [q],by simpa using fit⟩, alloc.vec.Vec.push_of_lt _ _ fit, rfl⟩
  have eval : request.restrict_loop.body p wild ⟨s :: rest⟩ out = (do
      let b ← Str.eq s Dash
      if b then
        match a with
        | .Literal _ => .ok (.done none)
        | .Id v =>
          let b ← core.slice.Slice.contains alloc.string.PartialEqString wild v
          if b then
            let grown ← out.push a
            .ok (.cont (⟨rest⟩,grown))
          else .ok (.done none)
      else
        let b ← name.valid_segment s.bytes
        if b then
          let agrees ← match a with
            | .Literal l => core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString l s
            | .Id _ => .ok false
          if agrees then .ok (.done none)
          else
            let grown ← out.push (.Literal s)
            .ok (.cont (⟨rest⟩,grown))
        else .ok (.done none)) := by
    cases a <;> simp [request.restrict_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, atAtom, Dash, alloc.string.String.as_str,
      alloc.string.String.as_bytes, alloc.string.String.clone, atom_clone]
  by_cases dash : s = Dash
  · subst s
    cases a with
    | Literal _ => exact .inl ⟨by simp [eval, dash_eq], fun _ h => by cases h <;> contradiction⟩
    | Id v =>
      by_cases known : v ∈ wild.val
      · obtain ⟨grown,push,grownVal⟩ := grow (.Id v)
        exact .inr ⟨_,grown,by simp [eval, dash_eq, containsString, known, push],grownVal,.openId known⟩
      · exact .inl ⟨by simp [eval, dash_eq, containsString, known], fun _ h => by cases h <;> contradiction⟩
  obtain ⟨valid,check,grammar⟩ := segmentTest s.bytes
  cases valid
  · exact .inl ⟨by simp [eval,dash_eq,dash,check], fun _ h => by
      cases h with
      | openId _ => contradiction
      | literal _ seg | id _ seg => exact Bool.false_ne_true (grammar.mpr seg)⟩
  · have good := grammar.mp rfl
    obtain ⟨grown,push,grownVal⟩ := grow (.Literal s)
    cases a with
    | Id _ =>
      exact .inr ⟨_,grown,by simp [eval,dash_eq,dash,check,push],grownVal,.id dash good⟩
    | Literal l =>
      by_cases same : l = s
      · subst l
        exact .inr ⟨_,grown,by simp [eval,dash_eq,dash,check,text_ne,push],grownVal,.literal dash good⟩
      · exact .inl ⟨by simp [eval,dash_eq,dash,check,text_ne,same], fun _ h => by
          cases h
          contradiction⟩

private theorem restrict_run (p : Vec domain.Atom) (wild : Slice Str)
    (parts : List Str) (pat : List domain.Atom) (out : Vec domain.Atom)
    (aligned : p.val.drop out.val.length = pat) (size : pat.length = parts.length) :
    ∃ steps r, steps ≤ parts.length + 1 ∧
      Runs (fun (it, atoms) => request.restrict_loop.body p wild it atoms)
        (⟨parts⟩,out) steps (.ok r) ∧
      (match r with
      | none => ∀ qs, ¬ Narrowed wild.val pat parts qs
      | some q => ∃ qs, q.atoms.val = out.val ++ qs ∧ Narrowed wild.val pat parts qs) := by
  induction parts generalizing pat out with
  | nil =>
    have empty : pat = [] := List.length_eq_zero_iff.mp size
    cases empty
    exact ⟨1, some ⟨out⟩, Nat.le_refl _, .done rfl, [], by simp, .nil⟩
  | cons s rest ih =>
    cases pat with
    | nil => simp at size
    | cons a more =>
      have read : p.val[out.val.length]? = some a := by rw [← List.head?_drop,aligned]; rfl
      rcases restrict_step p wild out a s rest read with ⟨refuse,no⟩ | ⟨q,grown,step,grownVal,good⟩
      · exact ⟨1,none,by simp,.done refuse,fun _ h => by cases h with | cons h _ => exact no _ h⟩
      · have tail : p.val.drop grown.val.length = more := by
          rw [grownVal, List.length_append, List.length_singleton, ← List.tail_drop, aligned]
          rfl
        obtain ⟨n,r,bound,run,spec⟩ := ih more grown tail (by simpa using size)
        refine ⟨n+1,r,by simp; omega,.cont step run,?_⟩
        cases r with
        | none => intro qs bad; cases bad with | cons _ h => exact spec _ h
        | some range =>
          obtain ⟨qs,eq,h⟩ := spec
          exact ⟨q :: qs,by simp [eq,grownVal],.cons good h⟩

theorem restrict_exact (p : domain.Pattern) (parts wild : Slice Str) :
    ∃ result, request.restrict p parts wild = .ok result ∧
      ∀ q, result = some q ↔ Narrows wild.val p parts.val q := by
  by_cases size : p.atoms.val.length = parts.val.length
  · have len : parts.len = p.atoms.len := UScalar.val_inj (by simpa using size.symm)
    obtain ⟨_,out,bound,run,spec⟩ :=
      restrict_run p.atoms wild parts.val p.atoms.val (Vec.new _) (by simp) size
    have exec : request.restrict_loop ⟨parts.val⟩ p.atoms wild (Vec.new _) = .ok out :=
      run.iterate_eq bound
    refine ⟨out,by simp [request.restrict,len,core.slice.iter.into_iter_eq_ok,exec],?_⟩
    intro q
    cases out with
    | none => simpa [Narrows] using spec q.atoms.val
    | some range =>
      obtain ⟨qs,eq,yes⟩ := spec
      have good : Narrows wild.val p parts.val range := by simpa [Narrows,eq] using yes
      refine ⟨fun h => (Option.some.inj h) ▸ good, fun h => congrArg some ?_⟩
      cases range with
      | mk l =>
        cases q with
        | mk r => exact congrArg domain.Pattern.mk (Slice.val_inj (good.unique h))
  · have len : parts.len ≠ p.atoms.len := fun eq => size (by simpa using (congrArg UScalar.val eq).symm)
    exact ⟨none,by simp [request.restrict,len],fun q => by
      simp only [reduceCtorEq, false_iff]
      exact fun h => size h.lengths.1⟩

def RootName : name.Name := ⟨Str.ofBytes [], Vec.new Str⟩

def Concrete (ps : List domain.Pattern) (n : name.Name) (a : request.Address) : Prop :=
  if ∃ p ∈ ps, Binds p n then a = .Concrete n else a = .Unbound

private theorem concrete_runs (n : name.Name) (ps : List domain.Pattern) :
    ∃ k a, k ≤ ps.length + 1 ∧
      Runs (request.concrete_loop.body n) ⟨ps⟩ k (.ok a) ∧ Concrete ps n a := by
  induction ps with
  | nil => exact ⟨1, .Unbound, Nat.le_refl _, .done rfl, by simp [Concrete]⟩
  | cons p ps ih =>
    obtain ⟨b,call,meaning⟩ := pattern_matches p n
    cases b
    · obtain ⟨k,a,bound,run,result⟩ := ih
      have no : ¬ Binds p n := fun h => Bool.false_ne_true (meaning.mpr h)
      refine ⟨k+1,a,by simp; omega,.cont ?_ run,?_⟩
      · simp [request.concrete_loop.body, core.slice.iter.IteratorSliceIter.next_cons, call]
      · simpa [Concrete,no] using result
    · have yes := meaning.mp rfl
      exact ⟨1,.Concrete n,by simp,.done (by
        simp [request.concrete_loop.body,core.slice.iter.IteratorSliceIter.next_cons,call]),
        by simp [Concrete,yes]⟩

theorem concrete_exact (ps : Slice domain.Pattern) (n : name.Name) :
    ∃ a, request.concrete ps n = .ok a ∧ Concrete ps.val n a := by
  obtain ⟨_,a,bound,run,spec⟩ := concrete_runs n ps.val
  exact ⟨a,run.iterate_eq bound,spec⟩

def RootParent (ps : List domain.Pattern) (a : request.Address) : Prop :=
  if ∃ p ∈ ps, p.atoms.val = [] then a = .Concrete RootName else a = .Unbound

private theorem root_runs (ps : List domain.Pattern) :
    ∃ k a, k ≤ ps.length + 1 ∧
      Runs request.root_parent_loop.body ⟨ps⟩ k (.ok a) ∧ RootParent ps a := by
  induction ps with
  | nil => exact ⟨1,.Unbound,Nat.le_refl _,.done rfl,by simp [RootParent]⟩
  | cons p ps ih =>
    by_cases empty : p.atoms.val = []
    · exact ⟨1,.Concrete RootName,by simp,.done (by
        simp [request.root_parent_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
          Vec.is_empty,empty,nameRoot,RootName]),by simp [RootParent,empty]⟩
    · obtain ⟨k,a,bound,run,result⟩ := ih
      refine ⟨k+1,a,by simp;omega,.cont ?_ run,by simpa [RootParent,empty] using result⟩
      simp [request.root_parent_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        Vec.is_empty,empty]

theorem root_parent_exact (ps : Slice domain.Pattern) :
    ∃ a, request.root_parent ps = .ok a ∧ RootParent ps.val a := by
  obtain ⟨_,a,bound,run,spec⟩ := root_runs ps.val
  exact ⟨a,run.iterate_eq bound,spec⟩

def Ranges (ps : List domain.Pattern) (wild parts : List Str) (a : request.Address) : Prop :=
  (∃ p q, First (fun p => ∃ q, Narrows wild p parts q) ps p ∧
    Narrows wild p parts q ∧ a = .Wildcard q) ∨
  (a = .Unbound ∧ ∀ p ∈ ps, ∀ q, ¬ Narrows wild p parts q)

private theorem locate_runs (wild parts : Vec Str) (ps : List domain.Pattern) :
    ∃ k a, k ≤ ps.length + 1 ∧
      Runs (request.locate_loop.body wild parts) ⟨ps⟩ k (.ok a) ∧ Ranges ps wild.val parts.val a := by
  induction ps with
  | nil => exact ⟨1,.Unbound,Nat.le_refl _,.done rfl,.inr ⟨rfl,by simp⟩⟩
  | cons p ps ih =>
    obtain ⟨r,exec,meaning⟩ := restrict_exact p parts.deref wild.deref
    change request.restrict p parts wild = .ok r at exec
    cases r with
    | none =>
      have no : ¬ ∃ q, Narrows wild.val p parts.val q := fun ⟨q,h⟩ => nomatch (meaning q).mpr h
      obtain ⟨k,a,bound,run,spec⟩ := ih
      refine ⟨k+1,a,by simp;omega,.cont ?_ run,?_⟩
      · simp [request.locate_loop.body,core.slice.iter.IteratorSliceIter.next_cons,exec]
      · rcases spec with ⟨p',q,first,range,rfl⟩ | ⟨rfl,all⟩
        · exact .inl ⟨p',q,First.cons.mpr (.inr ⟨no,first⟩),range,rfl⟩
        · exact .inr ⟨rfl,fun x hx q h => by
            rcases List.mem_cons.mp hx with rfl | later
            · exact no ⟨q,h⟩
            · exact all x later q h⟩
    | some q =>
      have narrows : Narrows wild.val p parts.val q := (meaning q).mp rfl
      exact ⟨1,.Wildcard q,by simp,.done (by
        simp [request.locate_loop.body,core.slice.iter.IteratorSliceIter.next_cons,exec]),
        .inl ⟨p,q,First.cons.mpr (.inl ⟨rfl,⟨q,narrows⟩⟩),narrows,rfl⟩⟩

def ParentField : descriptor.Target → Prop
  | .Parent _ => True
  | _ => False

def Located (b : descriptor.Binding) (bytes : List Std.U8) (a : request.Address) : Prop :=
  if 65536 < bytes.length then a = .Unbound
  else if bytes = [] then
    if ParentField b.target then RootParent b.patterns.val a else a = .Unbound
  else if ∃ n, Spells bytes n then
    ∃ n, Spells bytes n ∧ Concrete b.patterns.val n a
  else
    ∃ parts, (parts.map NameFields.octets = bytes.splitOn Slash ∧ ∀ s ∈ parts, Utf8Valid s.bytes.val) ∧
      Ranges b.patterns.val b.wildcard_variables.val parts a

theorem Narrows.unique {wild p parts x y} (hx : Narrows wild p parts x) (hy : Narrows wild p parts y) :
    x = y := by
  cases x with
  | mk xs =>
    cases y with
    | mk ys => exact congrArg domain.Pattern.mk (Slice.val_inj (Narrowed.unique hx hy))

theorem Ranges.unique {ps wild parts x y} (hx : Ranges ps wild parts x) (hy : Ranges ps wild parts y) :
    x = y := by
  rcases hx with ⟨p,q,hp,hq,rfl⟩ | ⟨rfl,no⟩
  · rcases hy with ⟨p',q',hp',hq',rfl⟩ | ⟨rfl,no⟩
    · obtain rfl := hp.unique hp'
      rw [hq.unique hq']
    · exact (no p hp.mem q hq).elim
  · rcases hy with ⟨p,q,hp,hq,rfl⟩ | ⟨rfl,_⟩
    · exact (no p hp.mem q hq).elim
    · rfl

theorem Concrete.unique {ps n x y} (hx : Concrete ps n x) (hy : Concrete ps n y) : x = y := by
  unfold Concrete at hx hy
  split at hx <;> simp_all

theorem Located.unique {b bytes x y} (hx : Located b bytes x) (hy : Located b bytes y) : x = y := by
  unfold Located at hx hy
  split at hx
  · simp_all
  · rename ¬ 65536 < bytes.length => short
    simp only [ite_eq_right short] at hy
    split at hx
    · rename bytes = [] => empty
      simp only [ite_eq_left empty] at hy
      split at hx
      · rename ParentField b.target => parent
        simp only [ite_eq_left parent] at hy
        unfold RootParent at hx hy
        split at hx <;> simp_all
      · simp_all
    · rename ¬ bytes = [] => nonempty
      simp only [ite_eq_right nonempty] at hy
      split at hx
      · rename ∃ n, Spells bytes n => concrete
        simp only [ite_eq_left concrete] at hy
        obtain ⟨n,spells,placed⟩ := hx
        obtain ⟨m,spells',placed'⟩ := hy
        have eq : n = m := core.result.Result.Ok.inj (NameParse.Meaning.unique spells spells')
        exact placed.unique (eq.symm ▸ placed')
      · rename ¬ ∃ n, Spells bytes n => wild
        simp only [ite_eq_right wild] at hy
        obtain ⟨parts,split,range⟩ := hx
        obtain ⟨parts',split',range'⟩ := hy
        have same := (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (split.1.trans split'.1.symm)
        exact range.unique (same.symm ▸ range')

theorem locate_exact (b : descriptor.Binding) (s : Str) (valid : Utf8Valid s.bytes.val) :
    ∃ a, request.locate b s = .ok a ∧ Located b s.bytes.val a := by
  classical
  unfold request.locate Located
  simp only [alloc.string.String.len, core.str.Str.len, bind_ok]
  have long : s.bytes.len > (⟨65536, by decide⟩ : Std.Usize) ↔ 65536 < s.bytes.val.length := by
    change 65536 < s.bytes.len.val ↔ _
    rw [Slice.len_val]
  by_cases size : 65536 < s.bytes.val.length
  · exact ⟨.Unbound,by simp [size,long.mpr size]⟩
  have fits : ¬ s.bytes.len > (⟨65536,by decide⟩ : Std.Usize) := mt long.mp size
  simp only [ite_eq_right size,ite_eq_right fits,textIsEmpty,bind_ok,decide_eq_true_eq]
  by_cases empty : s.bytes.val = []
  · simp only [ite_eq_left empty]
    cases target : b.target with
    | Parent _ =>
      obtain ⟨a,exec,meaning⟩ := root_parent_exact b.patterns.deref
      exact ⟨a,by simpa [ParentField] using And.intro exec meaning⟩
    | Root | Resource _ | ParentOf _ =>
      exact ⟨.Unbound,by simp [ParentField]⟩
  simp only [ite_eq_right empty,alloc.string.String.deref,alloc.string.String.as_str,bind_ok]
  obtain ⟨parsed,exec,meaning⟩ := NameParse.parse_total s valid
  rw [exec,bind_ok]
  cases parsed with
  | Ok n =>
    obtain ⟨a,call,placed⟩ := concrete_exact b.patterns.deref n
    have spelled : Spells s.bytes.val n := meaning
    exact ⟨a,call,by
      by_cases existsName : ∃ n, Spells s.bytes.val n
      · simp only [ite_eq_left existsName]; exact ⟨n,spelled,placed⟩
      · exact (existsName ⟨n,spelled⟩).elim⟩
  | Err e =>
    have no : ¬ ∃ n, Spells s.bytes.val n := by
      rintro ⟨n,spells⟩
      have contradiction := (NameParse.parse_iff s valid (.Ok n)).mpr spells
      rw [exec] at contradiction
      cases contradiction
    have room : s.bytes.val.length + 1 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_of_not_gt size)) (by decide)
    obtain ⟨parts,split,fields⟩ := NameFields.split s valid room
    obtain ⟨_,a,bound,run,ranges⟩ := locate_runs b.wildcard_variables parts b.patterns.val
    have scanned : request.locate_loop ⟨b.patterns.val⟩ b.wildcard_variables parts = .ok a :=
      run.iterate_eq bound
    have whole : Utf8Valid ([Slash].intercalate (parts.val.map NameFields.octets)) := by
      rw [fields,List.intercalate_splitOn]; exact valid
    exact ⟨a,by simp [split,core.slice.Slice.iter,scanned],
      by rw [ite_eq_right no]; exact ⟨parts.val,⟨fields,fun p hp => NameParse.fields_utf8 whole p.bytes.val (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩,ranges⟩⟩

theorem locate_iff (b : descriptor.Binding) (s : Str) (valid : Utf8Valid s.bytes.val) (a : request.Address) :
    request.locate b s = .ok a ↔ Located b s.bytes.val a := by
  obtain ⟨out,run,law⟩ := locate_exact b s valid
  rw [run,Result.ok.injEq]
  exact ⟨fun h => h ▸ law,law.unique⟩

#print axioms restrict_exact
#print axioms locate_iff
end AuthzProof.PlanPlaces
