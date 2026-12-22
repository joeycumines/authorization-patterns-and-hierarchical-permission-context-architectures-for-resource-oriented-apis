module
public import AuthzProof.PlanAddress
public import AuthzProof.PlanNames

/-! Ranges for unresolved IDs. Advisory widening may leave several IDs open
    and must preserve each wildcard already allowed by the descriptor. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.AddressBindingRanges
open PlanPlaces
open scoped Classical

inductive GapVariables (atoms : List domain.Atom) : List Std.Usize → List Str → Prop
  | nil : GapVariables atoms [] []
  | cons : atoms[i.val]? = some (.Id v) → GapVariables atoms gaps vars →
      GapVariables atoms (i :: gaps) (v :: vars)

def Widens (parts : List Str) (gaps : List Std.Usize) (wild : List Str) (p q : domain.Pattern) : Prop :=
  ∃ variables, GapVariables p.atoms.val gaps variables ∧ Narrows (wild ++ variables) p parts q

private theorem widen_runs (p : domain.Pattern) (parts : Slice Str) (gaps : List Std.Usize)
    (opened : Vec Str) (room : opened.val.length + gaps.length < UScalarTy.Usize.size) :
    ∃ n result, n ≤ gaps.length + 1 ∧
      Runs (fun (it,vars) => request.widen_loop.body p parts it vars) (⟨gaps⟩,opened) n (.ok result) ∧
      ∀ q, result = some q ↔ Widens parts.val gaps opened.val p q := by
  induction gaps generalizing opened with
  | nil =>
    obtain ⟨r,run,spec⟩ := restrict_exact p parts opened.deref
    change request.restrict p parts opened = .ok r at run
    refine ⟨1,r,Nat.le_refl _,.done (by
      simp [request.widen_loop.body,core.slice.iter.IteratorSliceIter.next_nil,run]),fun q => (spec q).trans ?_⟩
    exact ⟨fun h => ⟨[],.nil,by simpa using h⟩,fun ⟨_,gaps,h⟩ => by cases gaps;simpa using h⟩
  | cons i gaps ih =>
    have refuse (no : ∀ v, p.atoms.val[i.val]? ≠ some (.Id v))
        (step : request.widen_loop.body p parts ⟨i :: gaps⟩ opened = .ok (.done none)) :
        ∃ n result, n ≤ (i :: gaps).length + 1 ∧
          Runs (fun (it,vars) => request.widen_loop.body p parts it vars) (⟨i :: gaps⟩,opened) n (.ok result) ∧
          ∀ q, result = some q ↔ Widens parts.val (i :: gaps) opened.val p q := by
      refine ⟨1,none,by simp,.done step,?_⟩
      intro q
      simp only [reduceCtorEq,false_iff]
      rintro ⟨_,h,_⟩
      cases h with
      | cons read _ => exact no _ read
    by_cases iFits : i.val < p.atoms.val.length
    · have inside : ¬ i ≥ p.atoms.len := by
        change ¬ p.atoms.len.val ≤ i.val
        simp [Nat.not_le,iFits]
      have read : Slice.index_usize p.atoms i =
          .ok p.atoms.val[i.val] := Slice.index_usize_of_lt _ _ iFits
      cases atom : p.atoms.val[i.val] with
      | Literal s =>
        apply refuse
        · simp [List.getElem?_eq_getElem iFits,atom]
        · simp [request.widen_loop.body,core.slice.iter.IteratorSliceIter.next_cons,inside,read,atom]
      | Id v =>
        have fits : opened.val.length + 1 < UScalarTy.Usize.size := by simp at room;omega
        let grown : Vec Str := ⟨opened.val ++ [v],by simpa using fits⟩
        have push : opened.push v = .ok grown := Vec.push_of_lt _ _ fits
        obtain ⟨n,result,bound,run,spec⟩ := ih grown (by simp [grown] at room ⊢;omega)
        refine ⟨n+1,result,by simp;omega,.cont ?_ run,fun q => (spec q).trans ?_⟩
        · simp [request.widen_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
            inside,read,atom,alloc.string.String.clone,push]
        · have idAt : p.atoms.val[i.val]? = some (.Id v) := by rw [List.getElem?_eq_getElem iFits,atom]
          constructor
          · rintro ⟨vs,ids,h⟩
            exact ⟨v :: vs,.cons idAt ids,by simpa [grown] using h⟩
          · rintro ⟨_,ids,h⟩
            cases ids with
            | cons head rest =>
              rw [idAt] at head
              cases head
              exact ⟨_,rest,by simpa [grown] using h⟩
    · have outside : i ≥ p.atoms.len := by
        change p.atoms.len.val ≤ i.val
        simpa using Nat.le_of_not_gt iFits
      apply refuse
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt iFits)]
      · simp [request.widen_loop.body,core.slice.iter.IteratorSliceIter.next_cons,outside]

theorem widen_exact (p : domain.Pattern) (parts : Slice Str) (gaps : Slice Std.Usize)
    (wild : Slice Str) (room : wild.val.length + gaps.val.length < UScalarTy.Usize.size) :
    ∃ result, request.widen p parts gaps wild = .ok result ∧
      ∀ q, result = some q ↔ Widens parts.val gaps.val wild.val p q := by
  obtain ⟨_,result,bound,steps,spec⟩ := widen_runs p parts gaps.val wild room
  have run : request.widen_loop ⟨gaps.val⟩ p parts wild = .ok result := steps.iterate_eq bound
  have copy : alloc.slice.Slice.to_vec alloc.string.CloneString wild = .ok wild :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun _ _ => rfl)
  exact ⟨result,by simp [request.widen,copy,core.slice.iter.into_iter_eq_ok,run],spec⟩

inductive RangeList (R : domain.Pattern → domain.Pattern → Prop) :
    List domain.Pattern → List domain.Pattern → Prop
  | nil : RangeList R [] []
  | skip : (∀ q, ¬ R p q) → RangeList R ps qs → RangeList R (p :: ps) qs
  | keep : R p q → RangeList R ps qs → RangeList R (p :: ps) (q :: qs)

private theorem range_runs (wild widened : Vec Str) (missing : Slice Std.Usize)
    (room : wild.val.length + missing.val.length < UScalarTy.Usize.size)
    (ps : List domain.Pattern) (before : Vec domain.Pattern)
    (space : before.val.length + ps.length < UScalarTy.Usize.size) :
    ∃ n out, n ≤ ps.length + 1 ∧
      Runs (fun (it,rs) => request.candidates_loop0_loop0.body wild missing widened it rs)
        (⟨ps⟩,before) n (.ok out) ∧
      ∃ qs, out.val = before.val ++ qs ∧
        RangeList (fun p q => Widens widened.val missing.val wild.val p q) ps qs := by
  induction ps generalizing before with
  | nil => exact ⟨1,before,Nat.le_refl _,.done rfl,[],by simp,.nil⟩
  | cons p ps ih =>
    obtain ⟨option,call,meaning⟩ := widen_exact p widened missing wild room
    cases option with
    | none =>
      obtain ⟨n,out,limit,run,qs,eq,law⟩ := ih before (by simp at space;omega)
      exact ⟨n+1,out,by simp;omega,.cont (by
        simp [request.candidates_loop0_loop0.body,core.slice.iter.IteratorSliceIter.next_cons,call]) run,
        qs,eq,.skip (fun q h => nomatch (meaning q).mpr h) law⟩
    | some q =>
      have fit : before.val.length + 1 < UScalarTy.Usize.size := by simp at space;omega
      let grown : Vec domain.Pattern := ⟨before.val ++ [q],by simpa using fit⟩
      have push : before.push q = .ok grown := Vec.push_of_lt _ _ fit
      obtain ⟨n,out,limit,run,qs,eq,law⟩ := ih grown (by simp [grown] at space ⊢;omega)
      exact ⟨n+1,out,by simp;omega,.cont (by
        simp [request.candidates_loop0_loop0.body,core.slice.iter.IteratorSliceIter.next_cons,call,push]) run,
        q :: qs,by simp [eq,grown],.keep ((meaning q).mp rfl) law⟩

theorem select_ranges (b : descriptor.Binding) (widened : Vec Str) (missing : Slice Std.Usize)
    (room : b.wildcard_variables.val.length + missing.val.length < UScalarTy.Usize.size) :
    ∃ out, request.candidates_loop0_loop0 ⟨b.patterns.val⟩ b.wildcard_variables missing widened
        (Vec.new _) = .ok out ∧
      RangeList (fun p q => Widens widened.val missing.val b.wildcard_variables.val p q)
        b.patterns.val out.val := by
  obtain ⟨_,out,limit,run,qs,eq,law⟩ := range_runs b.wildcard_variables widened missing room
    b.patterns.val (Vec.new _) (by simpa using b.patterns.bound)
  exact ⟨out,run.iterate_eq limit,by simpa [eq] using law⟩

private theorem pattern_clone (p : domain.Pattern) : domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have atoms : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => atom_clone a
  simp [domain.Pattern.Insts.CoreCloneClone.clone,atoms]

private theorem fallback_runs (ps : List domain.Pattern) (before p p' : Vec domain.Pattern)
    (space : before.val.length + ps.length < UScalarTy.Usize.size) :
    ∃ n out, n ≤ ps.length + 1 ∧
      Runs (fun (it,rs,v,w) => request.candidates_loop0_loop1.body it rs v w)
        (⟨ps⟩,before,p,p') n (.ok out) ∧ out.val = before.val ++ ps := by
  induction ps generalizing before p p' with
  | nil => exact ⟨1,before,Nat.le_refl _,.done rfl,by simp⟩
  | cons pat ps ih =>
    have fit : before.val.length + 1 < UScalarTy.Usize.size := by simp at space;omega
    let grown : Vec domain.Pattern := ⟨before.val ++ [pat],by simpa using fit⟩
    have push : before.push pat = .ok grown := Vec.push_of_lt _ _ fit
    obtain ⟨n,out,bound,run,law⟩ := ih grown p' p (by simp [grown] at space ⊢;omega)
    exact ⟨n+1,out,by simp;omega,.cont (by
      simp [request.candidates_loop0_loop1.body,core.slice.iter.IteratorSliceIter.next_cons,pattern_clone,push]) run,
      by simp [law,grown]⟩

theorem fallback_ranges (ps before : Vec domain.Pattern) (empty : before.val = []) :
    request.candidates_loop0_loop1 ⟨ps.val⟩ before ps ps = .ok ps := by
  obtain ⟨_,out,limit,run,eq⟩ := fallback_runs ps.val before ps ps (by simpa [empty] using ps.bound)
  have same : out = ps := Slice.val_inj (by simpa [empty] using eq)
  have call : request.candidates_loop0_loop1 ⟨ps.val⟩ before ps ps = .ok out := run.iterate_eq limit
  exact call.trans (congrArg Result.ok same)

def ParentProjection : descriptor.Target → Prop
  | .ParentOf _ => True
  | _ => False

def LastOnly (segments : List Str) (gaps : List Std.Usize) : Prop :=
  ∃ i, gaps = [i] ∧ i.val + 1 = segments.length

def OnRanges (b : descriptor.Binding) (segments : List Str) (gaps : List Std.Usize)
    (advisory : Bool) (ranges : List domain.Pattern) (out : request.Address) : Prop :=
  if ranges = [] then
    if advisory then out = .Unknown
    else ∃ ps, out = .Missing ps ∧ ps.val = b.patterns.val
  else if ParentProjection b.target ∧ LastOnly segments gaps then
    Located b (spelling segments) out
  else ∃ ps, out = .Missing ps ∧ ps.val = ranges

private theorem skip_parent_projection (b : descriptor.Binding) (segments : Slice Str)
    (gaps : Slice Std.Usize) (ranges : Vec domain.Pattern)
    (inside : ∀ i ∈ gaps.val, i.val < segments.val.length)
    (utf8 : ∀ s ∈ segments.val, Utf8Valid s.bytes.val)
    (space : PlanNames.weight segments.val < UScalarTy.Usize.size)
    (someRanges : ranges.val ≠ []) :
    ∃ a, (if (match b.target with
        | .ParentOf _ => true
        | _ => false) then
        if gaps.len = (⟨1,by decide⟩ : Std.Usize) then do
          let first ← gaps.index_usize ⟨0,by decide⟩
          let next ← first + (⟨1,by decide⟩ : Std.Usize)
          if next = segments.len then do
            let joined ← alias.join segments
            request.locate b joined
          else Result.ok (.Missing ranges)
        else Result.ok (.Missing ranges)
      else Result.ok (.Missing ranges)) = .ok a ∧
      OnRanges b segments.val gaps.val false ranges.val a := by
  classical
  have notLast (many : gaps.len ≠ (⟨1,by decide⟩ : Std.Usize)) : ¬ LastOnly segments.val gaps.val :=
    fun ⟨i,one,_⟩ => many (UScalar.val_inj (by simp [one]))
  cases target : b.target with
  | Root | Resource _ | Parent _ =>
    exact ⟨.Missing ranges,by simp [OnRanges,someRanges,ParentProjection,target]⟩
  | ParentOf _ =>
    by_cases only : gaps.len = (⟨1,by decide⟩ : Std.Usize)
    · have len : gaps.val.length = 1 := by simpa using congrArg UScalar.val only
      obtain ⟨i,eq⟩ := List.length_eq_one_iff.mp len
      have get : gaps.index_usize ⟨0,by decide⟩ = .ok i :=
        Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by simp [eq]))
      have hi : i.val < segments.val.length := inside i (by simp [eq])
      let next := (⟨i.val+1,Nat.lt_of_le_of_lt hi segments.bound⟩ : Std.Usize)
      have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
      have same : LastOnly segments.val gaps.val ↔ next = segments.len := by
        simp only [LastOnly,eq,List.cons.injEq,and_true]
        exact ⟨fun e => UScalar.val_inj (by simpa [next] using e),fun e => by
          simpa [next] using congrArg UScalar.val e⟩
      by_cases last : next = segments.len
      · obtain ⟨joined,join,bytes,valid⟩ := PlanNames.join_exact segments space utf8
        obtain ⟨a,located,spec⟩ := locate_exact b joined valid
        refine ⟨a,by simp [only,get,inc,last,join,located],?_⟩
        simpa [OnRanges,someRanges,ParentProjection,target,same,last,← bytes] using spec
      · exact ⟨.Missing ranges,by simp [only,get,inc,last],
          by simp [OnRanges,someRanges,ParentProjection,same,last]⟩
    · exact ⟨.Missing ranges,by simp [only],
        by simp [OnRanges,someRanges,ParentProjection,notLast only]⟩

theorem finished (b : descriptor.Binding) (segments : Slice Str)
    (gaps : Slice Std.Usize) (advisory : Bool) (widened : Vec Str)
    (i g : Std.Usize) (atEnd : i.val = segments.val.length)
    (inside : ∀ j ∈ gaps.val, j.val < segments.val.length)
    (utf8 : ∀ s ∈ segments.val, Utf8Valid s.bytes.val)
    (space : PlanNames.weight segments.val < UScalarTy.Usize.size)
    (room : b.wildcard_variables.val.length + gaps.val.length < UScalarTy.Usize.size) :
    ∃ a ranges, request.candidates_loop0.body b segments gaps advisory widened i g = .ok (.done a) ∧
      RangeList (fun p q => Widens widened.val gaps.val b.wildcard_variables.val p q) b.patterns.val ranges ∧
      OnRanges b segments.val gaps.val advisory ranges a := by
  have stop : ¬ i < segments.len := by change ¬ i.val < segments.len.val; simp [atEnd]
  obtain ⟨ranges,run,spec⟩ := select_ranges b widened gaps room
  by_cases empty : ranges.val = []
  · cases advisory
    · have fallback := fallback_ranges b.patterns ranges empty
      exact ⟨.Missing b.patterns,_,by
        simp [request.candidates_loop0.body,stop,core.slice.Slice.iter,run,Vec.is_empty,empty,fallback],
        spec,by simp [OnRanges,empty]⟩
    · exact ⟨.Unknown,_,by simp [request.candidates_loop0.body,stop,core.slice.Slice.iter,run,Vec.is_empty,empty],
        spec,by simp [OnRanges,empty]⟩
  · obtain ⟨a,call,meaning⟩ := skip_parent_projection b segments gaps ranges inside utf8 space empty
    refine ⟨a,ranges.val,?_,spec,?_⟩
    · simp [request.candidates_loop0.body,stop,core.slice.Slice.iter,run,Vec.is_empty,empty]
      cases target : b.target with
      | Root | Resource _ | Parent _ =>
        have eq : Result.ok (.Missing ranges : request.Address) = Result.ok a := by simpa [target] using call
        exact congrArg (fun x => Result.ok (ControlFlow.done x)) (Result.ok.inj eq)
      | ParentOf _ =>
        simp only [target,ite_true] at call
        by_cases one : gaps.len = (⟨1,by decide⟩ : Std.Usize)
        · have get : ∃ j, gaps.index_usize ⟨0,by decide⟩ = .ok j := by
            have pos : 0 < gaps.val.length := by
              have len : gaps.val.length = 1 := by simpa using congrArg UScalar.val one
              omega
            exact ⟨_,Slice.index_usize_of_lt _ _ pos⟩
          obtain ⟨j,get⟩ := get
          have lt : j.val < segments.val.length := inside j (by
            obtain ⟨lt,rfl⟩ := Slice.index_usize_eq_ok_iff.mp get
            exact List.getElem_mem lt)
          let next : Std.Usize := ⟨j.val+1,Nat.lt_of_le_of_lt lt segments.bound⟩
          have inc : j + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
          by_cases same : next = segments.len <;> simp [one,get,inc,same] at call ⊢
          · obtain ⟨text,join,_,valid⟩ := PlanNames.join_exact segments space utf8
            rw [join,bind_ok] at call ⊢
            rw [call,bind_ok]
          · rw [← call]
        · simp [one] at call ⊢
          rw [← call]
    · simpa only [OnRanges,ite_eq_right empty] using meaning

def Ordinary (s : Str) : Prop := s = Dash ∨ Segment s.bytes.val

private theorem ordinary (s : Str) :
    ∃ b, (do
      let dash ← Str.eq s Dash
      if dash then Result.ok true else name.valid_segment s.bytes) = .ok b ∧
      (b = true ↔ Ordinary s) := by
  have eq : Str.eq s Dash = .ok (decide (s = Dash)) := textEquality s Dash
  obtain ⟨b,checked,exactness⟩ := segmentTest s.bytes
  by_cases same : s = Dash
  · exact ⟨true,by rw [eq,bind_ok]; simp [same],by simp [Ordinary,same]⟩
  · exact ⟨b,by simp [eq,same,checked],by simpa [Ordinary,same] using exactness⟩

def MaskedAt (segments : List Str) (gaps : List Std.Usize) (i : Nat) (s : Str) : Prop :=
  ∃ original, segments[i]? = some original ∧
    if i ∈ gaps.map UScalar.val then s = Dash else s = original ∧ Ordinary original

def Candidate (b : descriptor.Binding) (segments : List Str) (gaps : List Std.Usize)
    (advisory : Bool) (out : request.Address) : Prop :=
  (∃ i s, segments[i]? = some s ∧ i ∉ gaps.map UScalar.val ∧ ¬ Ordinary s ∧ out = .Unbound) ∨
  (∃ widened ranges, widened.length = segments.length ∧
    (∀ i t, widened[i]? = some t → MaskedAt segments gaps i t) ∧
    RangeList (fun p q => Widens widened gaps b.wildcard_variables.val p q) b.patterns.val ranges ∧
    OnRanges b segments gaps advisory ranges out)

private abbrev CandidateState := Vec Str × Std.Usize × Std.Usize

private def Progress (b : descriptor.Binding) (segments : Slice Str) (gaps : Slice Std.Usize)
    (advisory : Bool) (widened : Vec Str) (i gap : Std.Usize) (s : Str) : Prop :=
    (¬ Ordinary s ∧ i.val ∉ gaps.val.map UScalar.val ∧
      request.candidates_loop0.body b segments gaps advisory widened i gap = .ok (.done .Unbound)) ∨
    (∃ (t : Str) (next : CandidateState),
      request.candidates_loop0.body b segments gaps advisory widened i gap = .ok (.cont next) ∧
      next.1.val = widened.val ++ [t] ∧ next.2.1.val = i.val + 1 ∧
      next.2.2.val ≤ gaps.val.length ∧ MaskedAt segments.val gaps.val i.val t ∧
      (∀ j u, gaps.val[j]? = some u → j < next.2.2.val → u.val < next.2.1.val) ∧
      (∀ j u, gaps.val[j]? = some u → next.2.2.val ≤ j → next.2.1.val ≤ u.val))

private theorem advance_candidate (b : descriptor.Binding) (segments : Slice Str) (gaps : Slice Std.Usize)
    (advisory : Bool) (widened : Vec Str) (i gap : Std.Usize) (s : Str)
    (position : widened.val.length = i.val) (atSegment : segments.val[i.val]? = some s)
    (gapSize : gap.val ≤ gaps.val.length)
    (past : ∀ j t, gaps.val[j]? = some t → j < gap.val → t.val < i.val)
    (future : ∀ j t, gaps.val[j]? = some t → gap.val ≤ j → i.val ≤ t.val)
    (ordered : (gaps.val.map UScalar.val).Pairwise (· < ·)) :
    Progress b segments gaps advisory widened i gap s := by
  have lt := (List.getElem?_eq_some_iff.mp atSegment).1
  have step : i < segments.len := by change i.val < segments.len.val; simpa using lt
  have get : segments.index_usize i = .ok s :=
    Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp atSegment)
  let i' : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt segments.bound⟩
  have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok i' := UScalar.add_eq_ok_iff.mpr rfl
  have fits : widened.val.length + 1 < UScalarTy.Usize.size := by rw [position]; exact i'.bound
  let grown (t : Str) : Vec Str := ⟨widened.val ++ [t],by simpa using fits⟩
  have push (t : Str) : widened.push t = .ok (grown t) := Vec.push_of_lt _ _ fits
  have ordering (j k : Nat) (x y : Std.Usize)
      (hx : gaps.val[j]? = some x) (hy : gaps.val[k]? = some y) (before : j < k) :
      x.val < y.val := by
    have pair : gaps.val.Pairwise (fun a b => a.val < b.val) := List.pairwise_map.mp ordered
    obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hk,hf⟩ := List.getElem?_eq_some_iff.mp hy
    rw [← he,← hf]
    exact List.pairwise_iff_getElem.mp pair j k hj hk before
  have preserve (no : i.val ∉ gaps.val.map UScalar.val) :
      ∀ j u, gaps.val[j]? = some u → gap.val ≤ j → i'.val ≤ u.val := by
    intro j u read hj
    have ltOrEq := future j u read hj
    have mem : u.val ∈ gaps.val.map UScalar.val := List.mem_map.mpr ⟨u,List.mem_of_getElem? read,rfl⟩
    have ne : i.val ≠ u.val := fun eq => no (eq.symm ▸ mem)
    change i.val+1 ≤ u.val
    omega
  have ordinaryStep (exec : ∀ b', (do
      let dash ← Str.eq s Dash
      if dash then Result.ok true else name.valid_segment s.bytes) = .ok b' →
      request.candidates_loop0.body b segments gaps advisory widened i gap =
        .ok (if b' then .cont (grown s,i',gap) else .done .Unbound))
      (no : i.val ∉ gaps.val.map UScalar.val) : Progress b segments gaps advisory widened i gap s := by
    obtain ⟨b',test,law⟩ := ordinary s
    cases b'
    · exact Or.inl ⟨fun h => Bool.false_ne_true (law.mpr h),no,exec _ test⟩
    · refine Or.inr ⟨s,(grown s,i',gap),exec _ test,rfl,rfl,gapSize,⟨s,atSegment,?_⟩,?_,preserve no⟩
      · rw [ite_eq_right no]; exact ⟨rfl,law.mp rfl⟩
      · intro j u read hj
        exact Nat.lt_succ_of_lt (past j u read hj)
  by_cases extra : gap.val < gaps.val.length
  · have gapLt : gap < gaps.len := by change gap.val < gaps.len.val; simpa using extra
    let atGap := gaps.val[gap.val]
    have curr : gaps.val[gap.val]? = some atGap := List.getElem?_eq_getElem extra
    have load : gaps.index_usize gap = .ok atGap := Slice.index_usize_of_lt _ _ extra
    by_cases same : i = atGap
    · have hEq : atGap.val = i.val := congrArg UScalar.val same.symm
      let gap' : Std.Usize := ⟨gap.val+1,Nat.lt_of_le_of_lt extra gaps.bound⟩
      have advance : gap + (⟨1,by decide⟩ : Std.Usize) = Result.ok gap' := UScalar.add_eq_ok_iff.mpr rfl
      have mem : i.val ∈ gaps.val.map UScalar.val :=
        List.mem_map.mpr ⟨atGap,List.mem_of_getElem? curr,hEq⟩
      refine .inr ⟨Dash,(grown Dash,i',gap'),?_,rfl,rfl,extra,⟨s,atSegment,by simp [mem]⟩,?_,?_⟩
      · simp only [request.candidates_loop0.body,step,gapLt,ite_true,bind_ok,load]
        rw [ite_eq_left same]
        simp only [alloc.string.String.from_str,show Str.ofBytes [45] = Dash from rfl,push,advance,inc,bind_ok]
      · intro j t read lo
        by_cases eq : j = gap.val
        · rw [eq,curr] at read
          obtain rfl := Option.some.inj read
          exact Nat.lt_succ_of_le (Nat.le_of_eq hEq)
        · exact Nat.lt_succ_of_lt (past j t read (by change j < gap.val+1 at lo;omega))
      · intro j t read hi
        have higher := ordering gap.val j atGap t curr read hi
        change i.val + 1 ≤ t.val
        omega
    · have no : i.val ∉ gaps.val.map UScalar.val := by
        intro mem
        obtain ⟨u,hu,hv⟩ := List.mem_map.mp mem
        obtain ⟨j,jlt,whereAt⟩ := List.mem_iff_getElem.mp hu
        have atJ : gaps.val[j]? = some u := by rw [List.getElem?_eq_getElem jlt,whereAt]
        rcases Nat.lt_trichotomy j gap.val with lo | eq | hi
        · have := past j u atJ lo
          omega
        · rw [eq,curr] at atJ
          exact same (UScalar.val_inj (hv.symm.trans (congrArg UScalar.val (Option.some.inj atJ.symm))))
        · have lt := ordering gap.val j atGap u curr atJ hi
          have le := future gap.val atGap curr (Nat.le_refl _)
          omega
      apply ordinaryStep _ no
      intro b' call
      simp only [request.candidates_loop0.body,step,gapLt,ite_true,bind_ok,load,ite_eq_right same]
      have eq : Str.eq s (Str.ofBytes [45]) = .ok (decide (s = Dash)) := textEquality s Dash
      simp only [show Str.eq s Dash = _ from eq,bind_ok] at call
      simp only [get,bind_ok,alloc.string.String.as_str,eq]
      by_cases marked : s = Dash
      · have yes : decide (s = Dash) = true := decide_eq_true marked
        simp only [yes,ite_true,Result.ok.injEq] at call
        subst b'
        simp only [yes,ite_true,bind_ok,alloc.string.String.clone,push,inc]
      · have noDash : decide (s = Dash) = false := decide_eq_false marked
        simp only [noDash,Bool.false_eq_true,ite_false] at call
        cases b' <;> simp only [noDash,Bool.false_eq_true,ite_false,alloc.string.String.as_bytes,
          call,bind_ok,ite_true,alloc.string.String.clone,push,inc]
  · have gapStop : ¬ gap < gaps.len := by change ¬ gap.val < gaps.len.val; simpa using extra
    have no : i.val ∉ gaps.val.map UScalar.val := by
      intro mem
      obtain ⟨u,hu,hv⟩ := List.mem_map.mp mem
      obtain ⟨j,jlt,whereAt⟩ := List.mem_iff_getElem.mp hu
      have atJ : gaps.val[j]? = some u := by rw [List.getElem?_eq_getElem jlt,whereAt]
      have tooSoon := past j u atJ (by omega)
      omega
    apply ordinaryStep _ no
    intro b' call
    simp only [request.candidates_loop0.body,step,ite_true,ite_eq_right gapStop]
    have eq : Str.eq s (Str.ofBytes [45]) = .ok (decide (s = Dash)) := textEquality s Dash
    simp only [show Str.eq s Dash = _ from eq,bind_ok] at call
    simp only [get,bind_ok,alloc.string.String.as_str,eq]
    by_cases marked : s = Dash
    · have yes : decide (s = Dash) = true := decide_eq_true marked
      simp only [yes,ite_true,Result.ok.injEq] at call
      subst b'
      simp only [yes,ite_true,bind_ok,alloc.string.String.clone,push,inc]
    · have noDash : decide (s = Dash) = false := decide_eq_false marked
      simp only [noDash,Bool.false_eq_true,ite_false] at call
      cases b' <;> simp only [noDash,Bool.false_eq_true,ite_false,alloc.string.String.as_bytes,
        call,bind_ok,ite_true,alloc.string.String.clone,push,inc]

private theorem candidate_runs (b : descriptor.Binding) (segments : Slice Str)
    (gaps : Slice Std.Usize) (advisory : Bool)
    (inside : ∀ j ∈ gaps.val, j.val < segments.val.length)
    (utf8 : ∀ s ∈ segments.val, Utf8Valid s.bytes.val)
    (space : PlanNames.weight segments.val < UScalarTy.Usize.size)
    (room : b.wildcard_variables.val.length + gaps.val.length < UScalarTy.Usize.size)
    (ordered : (gaps.val.map UScalar.val).Pairwise (· < ·))
    (rest : List Str) (widened : Vec Str) (i gap : Std.Usize)
    (suffix : segments.val.drop i.val = rest) (front : i.val ≤ segments.val.length)
    (count : widened.val.length = i.val) (gapSize : gap.val ≤ gaps.val.length)
    (prior : ∀ j t, widened.val[j]? = some t → MaskedAt segments.val gaps.val j t)
    (past : ∀ j t, gaps.val[j]? = some t → j < gap.val → t.val < i.val)
    (future : ∀ j t, gaps.val[j]? = some t → gap.val ≤ j → i.val ≤ t.val) :
    ∃ n a, n ≤ rest.length + 1 ∧
      Runs (fun (w,k,g) => request.candidates_loop0.body b segments gaps advisory w k g)
        (widened,i,gap) n (.ok a) ∧ Candidate b segments.val gaps.val advisory a := by
  induction rest generalizing widened i gap with
  | nil =>
    have last : i.val = segments.val.length := Nat.le_antisymm front (List.drop_eq_nil_iff.mp suffix)
    obtain ⟨a,ranges,run,matched,address⟩ := finished b segments gaps advisory widened i gap last inside utf8 space room
    exact ⟨1,a,Nat.le_refl _,.done run,.inr ⟨widened.val,ranges,count.trans last,prior,matched,address⟩⟩
  | cons s rest ih =>
    have atSegment : segments.val[i.val]? = some s := by rw [← List.head?_drop,suffix];rfl
    rcases advance_candidate b segments gaps advisory widened i gap s count atSegment gapSize past future ordered
      with ⟨bad,no,stop⟩ | ⟨t,⟨grown,j,g⟩,next,eq,inc,gsize,widenedAt,earlier,later⟩
    · exact ⟨1,.Unbound,by simp,.done stop,.inl ⟨i.val,s,atSegment,no,bad,rfl⟩⟩
    · have tail : segments.val.drop j.val = rest := by rw [inc,← List.tail_drop,suffix];rfl
      have jInside : j.val ≤ segments.val.length := by
        rw [inc];exact (List.getElem?_eq_some_iff.mp atSegment).1
      change grown.val = widened.val ++ [t] at eq
      change j.val = i.val + 1 at inc
      have jCount : grown.val.length = j.val := by rw [eq,inc,List.length_append,List.length_singleton,count]
      have enlarged : ∀ k t, grown.val[k]? = some t → MaskedAt segments.val gaps.val k t := by
        intro k u read
        rw [eq,List.getElem?_append] at read
        split at read
        · exact prior k u read
        · rw [List.getElem?_singleton] at read
          split at read
          · rename k - widened.val.length = 0 => atEnd
            have pos : k = i.val := by omega
            obtain rfl := Option.some.inj read
            exact pos.symm ▸ widenedAt
          · contradiction
      obtain ⟨n,a,bound,run,spec⟩ :=
        ih grown j g tail jInside jCount gsize enlarged earlier later
      exact ⟨n+1,a,by simp;omega,.cont next run,spec⟩

theorem candidates_exact (b : descriptor.Binding) (segments : Slice Str)
    (gaps : Slice Std.Usize) (advisory : Bool)
    (inside : ∀ j ∈ gaps.val, j.val < segments.val.length)
    (ordered : (gaps.val.map UScalar.val).Pairwise (· < ·))
    (utf8 : ∀ s ∈ segments.val, Utf8Valid s.bytes.val)
    (space : PlanNames.weight segments.val < UScalarTy.Usize.size)
    (room : b.wildcard_variables.val.length + gaps.val.length < UScalarTy.Usize.size) :
    ∃ a, request.candidates b segments gaps advisory = .ok a ∧
      Candidate b segments.val gaps.val advisory a := by
  let zero : Std.Usize := ⟨0,by decide⟩
  obtain ⟨n,a,limit,run,spec⟩ := candidate_runs b segments gaps advisory inside utf8 space room ordered
    segments.val (Vec.new _) zero zero rfl (Nat.zero_le _) rfl (Nat.zero_le _)
    (fun _ _ h => by simp at h) (fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim) (fun _ _ _ _ => Nat.zero_le _)
  have fits : n ≤ LoopBound.steps (Vec.new Str,zero,zero) := by
    change n ≤ UScalarTy.Usize.size - 0
    have := segments.bound
    omega
  exact ⟨a,run.iterate_eq fits,spec⟩

theorem Candidate.real {b segs gaps advisory a} (h : Candidate b segs gaps advisory a) :
    PlanAddress.Real a := by
  rcases h with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,law⟩
  · trivial
  · unfold OnRanges at law
    split at law
    · split at law
      · subst a; trivial
      · obtain ⟨_,rfl,_⟩ := law; trivial
    · split at law
      · exact PlanAddress.Located.real law
      · obtain ⟨_,rfl,_⟩ := law; trivial

theorem GapVariables.unique {atoms gaps x y} (hx : GapVariables atoms gaps x)
    (hy : GapVariables atoms gaps y) : x = y := by
  induction hx generalizing y with
  | nil => cases hy; rfl
  | cons atGap _ ih =>
    cases hy with
    | cons atGap' tail =>
      rw [atGap] at atGap'
      cases atGap'
      rw [ih tail]

theorem Widens.unique {parts gaps wild p x y}
    (hx : Widens parts gaps wild p x) (hy : Widens parts gaps wild p y) : x = y := by
  obtain ⟨xs,hxs,nx⟩ := hx
  obtain ⟨ys,hys,ny⟩ := hy
  obtain rfl := hxs.unique hys
  exact nx.unique ny

theorem RangeList.unique {R : domain.Pattern → domain.Pattern → Prop}
    (unique : ∀ p x y, R p x → R p y → x = y) {ps xs ys}
    (hx : RangeList R ps xs) (hy : RangeList R ps ys) : xs = ys := by
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | skip no _ ih =>
    cases hy with
    | skip _ tail => exact ih tail
    | keep yes _ => exact (no _ yes).elim
  | keep yes _ ih =>
    cases hy with
    | skip no _ => exact (no _ yes).elim
    | keep also tail => rw [unique _ _ _ yes also,ih tail]

theorem MaskedAt.unique {segments gaps i x y}
    (hx : MaskedAt segments gaps i x) (hy : MaskedAt segments gaps i y) : x = y := by
  obtain ⟨original,read,xEq⟩ := hx
  obtain ⟨original',read',yEq⟩ := hy
  obtain rfl := Option.some.inj (read.symm.trans read')
  by_cases gap : i ∈ gaps.map UScalar.val
  · rw [ite_eq_left gap] at xEq yEq
    exact xEq.trans yEq.symm
  · rw [ite_eq_right gap] at xEq yEq
    exact xEq.1.trans yEq.1.symm

theorem OnRanges.unique {b segments gaps advisory ranges x y}
    (hx : OnRanges b segments gaps advisory ranges x)
    (hy : OnRanges b segments gaps advisory ranges y) : x = y := by
  unfold OnRanges at hx hy
  by_cases empty : ranges = []
  · simp only [ite_eq_left empty] at hx hy
    cases advisory
    · obtain ⟨xs,rfl,xEq⟩ := hx
      obtain ⟨ys,rfl,yEq⟩ := hy
      exact congrArg request.Address.Missing (Slice.val_inj (xEq.trans yEq.symm))
    · exact hx.trans hy.symm
  · simp only [ite_eq_right empty] at hx hy
    by_cases parent : ParentProjection b.target ∧ LastOnly segments gaps
    · rw [ite_eq_left parent] at hx hy
      exact hx.unique hy
    · rw [ite_eq_right parent] at hx hy
      obtain ⟨xs,rfl,xEq⟩ := hx
      obtain ⟨ys,rfl,yEq⟩ := hy
      exact congrArg request.Address.Missing (Slice.val_inj (xEq.trans yEq.symm))

theorem Candidate.unique {b segments gaps advisory x y}
    (hx : Candidate b segments gaps advisory x) (hy : Candidate b segments gaps advisory y) : x = y := by
  have incompatible (i s : _) (read : segments[i]? = some s)
      (outside : i ∉ gaps.map UScalar.val) (bad : ¬ Ordinary s)
      (widened : List Str) (size : widened.length = segments.length)
      (all : ∀ j t, widened[j]? = some t → MaskedAt segments gaps j t) : False := by
    have atI : i < widened.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp read).1
    obtain ⟨original,read',spec⟩ := all i widened[i] (List.getElem?_eq_getElem atI)
    obtain rfl := Option.some.inj (read.symm.trans read')
    rw [ite_eq_right outside] at spec
    exact bad spec.2
  rcases hx with ⟨i,s,read,outside,bad,rfl⟩ | ⟨wide,ranges,size,all,selected,law⟩
  · rcases hy with ⟨_,_,_,_,_,rfl⟩ | ⟨wide,_,size,all,_,_⟩
    · rfl
    · exact (incompatible i s read outside bad wide size all).elim
  · rcases hy with ⟨i,s,read,outside,bad,rfl⟩ | ⟨wide',ranges',size',all',selected',law'⟩
    · exact (incompatible i s read outside bad wide size all).elim
    · have eq : wide = wide' := by
        apply List.ext_getElem (size.trans size'.symm)
        exact fun j hj hj' => (all j _ (List.getElem?_eq_getElem hj)).unique (all' j _ (List.getElem?_eq_getElem hj'))
      subst wide'
      have same := RangeList.unique (R := fun p q => Widens wide gaps b.wildcard_variables.val p q)
        (fun _ _ _ first second => Widens.unique first second) selected selected'
      exact law.unique (same.symm ▸ law')

theorem candidates_iff (b : descriptor.Binding) (segments : Slice Str)
    (gaps : Slice Std.Usize) (advisory : Bool)
    (inside : ∀ j ∈ gaps.val, j.val < segments.val.length)
    (ordered : (gaps.val.map UScalar.val).Pairwise (· < ·))
    (utf8 : ∀ s ∈ segments.val, Utf8Valid s.bytes.val)
    (space : PlanNames.weight segments.val < UScalarTy.Usize.size)
    (room : b.wildcard_variables.val.length + gaps.val.length < UScalarTy.Usize.size)
    (a : request.Address) :
    request.candidates b segments gaps advisory = .ok a ↔ Candidate b segments.val gaps.val advisory a := by
  obtain ⟨out,run,law⟩ := candidates_exact b segments gaps advisory inside ordered utf8 space room
  rw [run,Result.ok.injEq]
  exact ⟨fun eq => eq ▸ law,law.unique⟩

#print axioms widen_exact
#print axioms select_ranges
#print axioms fallback_ranges
#print axioms candidates_iff
end AuthzProof.AddressBindingRanges
