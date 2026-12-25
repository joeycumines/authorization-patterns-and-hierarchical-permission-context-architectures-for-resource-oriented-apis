module
public import AuthzProof.PlanPlaces
public import AuthzProof.NameBytes
public import AuthzProof.PlanNames
public import AuthzProof.CatalogRegisterMethodsKeys

/-! Target projection operates on the address already obtained from the
    supplied spelling. Missing ranges project individually, in order. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.PlanAddress
open PlanPlaces
open Hierarchy (above)
open CatalogRegisterMethodsKeys

def PatternParent (p : domain.Pattern) : domain.Pattern :=
  ⟨⟨above p.atoms.val,Nat.lt_of_le_of_lt (List.length_take_le' ..) p.atoms.bound⟩⟩

theorem patternParent (p : domain.Pattern) : domain.Pattern.parent p = .ok (PatternParent p) :=
  pattern_parent p

def Real (a : request.Address) : Prop :=
  match a with
  | .Concrete n => Canonical n
  | .Wildcard p => PlanNames.Shown p
  | _ => True

private theorem prefixes {α β : Type} {R : α → β → Prop} {xs ys} (n : Nat) (h : List.Forall₂ R xs ys) : List.Forall₂ R (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons one _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons one (ih n)

theorem PatternParent.shown {p} (h : PlanNames.Shown p) : PlanNames.Shown (PatternParent p) := by
  obtain ⟨segs, each, small⟩ := h
  exact ⟨segs.take _, prefixes _ each, Nat.le_trans (PlanNames.weight_take_le ..) small⟩

/-- A name that the binding placed is not missing. -/
theorem Located.present {b bytes a} (h : Located b bytes a) : ∀ ps, a ≠ .Missing ps := by
  rintro ps rfl
  unfold Located at h
  split at h
  · cases h
  split at h
  · split at h
    · unfold RootParent at h; split at h <;> cases h
    · cases h
  split at h
  · obtain ⟨n,_,concrete⟩ := h
    unfold PlanPlaces.Concrete at concrete; split at concrete <;> cases concrete
  · obtain ⟨_,_,⟨_,_,_,_,bad⟩ | ⟨bad,_⟩⟩ := h <;> cases bad

theorem Concrete.real {ps n a} (hn : Canonical n) (h : Concrete ps n a) : Real a := by
  unfold Concrete at h
  split at h <;> subst a
  · exact hn
  · trivial

theorem Located.real {b bytes a} (h : Located b bytes a) : Real a := by
  unfold Located at h
  split at h
  · subst a; trivial
  rename_i short
  split at h
  · split at h
    · unfold RootParent at h
      split at h <;> subst a
      · exact Or.inl ⟨rfl,rfl⟩
      · trivial
    · subst a; trivial
  split at h
  · obtain ⟨n,spelled,concrete⟩ := h
    exact Concrete.real (.inr ⟨_,spelled⟩) concrete
  · obtain ⟨parts,split_,ranges⟩ := h
    rcases ranges with ⟨_,_,_,narrows,rfl⟩ | ⟨rfl,_⟩
    · exact PlanNames.narrowed_shown narrows split_.2 (by rw [PlanNames.parts_weight split_.1]; omega)
    · trivial

def Projected (patterns : List domain.Pattern) (source out : request.Address) : Prop :=
  match source with
  | .Concrete n => ∃ parent,
      Canonical parent ∧ parent.segments.val = above n.segments.val ∧ Concrete patterns parent out
  | .Wildcard p =>
      if (PatternParent p).atoms.val = [] then out = .Unbound else out = .Wildcard (PatternParent p)
  | .Missing ranges =>
      ∃ q, out = .Missing q ∧ q.val = ranges.val.map PatternParent
  | .Unknown => out = .Unknown
  | .Unbound => out = .Unbound

private theorem parent_ranges (ps : List domain.Pattern) (out : Vec domain.Pattern)
    (room : out.val.length + ps.length < UScalarTy.Usize.size) :
    ∃ k ranges, k ≤ ps.length + 1 ∧
      Runs (fun (it, acc) => request.parent_of_address_loop1.body it acc)
        (⟨ps⟩,out) k (.ok ranges) ∧ ranges.val = out.val ++ ps.map PatternParent := by
  induction ps generalizing out with
  | nil => exact ⟨1,out,Nat.le_refl _,.done rfl,by simp⟩
  | cons p rest ih =>
    have fits : out.val.length + 1 < UScalarTy.Usize.size := by simp at room;omega
    let grown : Vec domain.Pattern := ⟨out.val ++ [PatternParent p],by simpa using fits⟩
    have push : out.push (PatternParent p) = .ok grown := Vec.push_of_lt _ _ fits
    obtain ⟨k,ranges,limit,steps,eq⟩ := ih grown (by simp [grown] at room ⊢;omega)
    exact ⟨k+1,ranges,by simp;omega,.cont (by
      simp [request.parent_of_address_loop1.body,core.slice.iter.IteratorSliceIter.next_cons,
        patternParent,push]) steps,by simp [eq,grown]⟩

theorem parent_of_address_exact (source : request.Address) (patterns : Slice domain.Pattern)
    (real : Real source) :
    ∃ out, request.parent_of_address source patterns = .ok out ∧
      Projected patterns.val source out ∧ Real out := by
  cases source with
  | Unbound => exact ⟨.Unbound,rfl,rfl,trivial⟩
  | Unknown => exact ⟨.Unknown,rfl,rfl,trivial⟩
  | Concrete name =>
    obtain ⟨parent,call,canonical,parts⟩ := NameBytes.parent_closed real
    obtain ⟨out,placed,meaning⟩ := concrete_exact patterns parent
    have same : request.parent_of_address_loop0 ⟨patterns.val⟩ parent =
        request.concrete patterns parent := rfl
    exact ⟨out,by simp [request.parent_of_address,call,core.slice.iter.into_iter_eq_ok,same,placed],
      ⟨parent,canonical,parts,meaning⟩,Concrete.real canonical meaning⟩
  | Wildcard p =>
    by_cases root : (PatternParent p).atoms.val = []
    · refine ⟨.Unbound,?_,?_ ,trivial⟩
      · simp [request.parent_of_address,patternParent,Vec.is_empty,root]
      · simp [Projected,root]
    · refine ⟨.Wildcard (PatternParent p),?_,?_,PatternParent.shown real⟩
      · simp [request.parent_of_address,patternParent,Vec.is_empty,root]
      · simp [Projected,root]
  | Missing ps =>
    obtain ⟨_,out,limit,steps,eq⟩ := parent_ranges ps.val (Vec.new _) (by simpa using ps.bound)
    have run : request.parent_of_address_loop1 ⟨ps.val⟩ (Vec.new _) = .ok out :=
      steps.iterate_eq limit
    exact ⟨.Missing out,by simp [request.parent_of_address,core.slice.Slice.iter,run],
      ⟨out,rfl,by simpa using eq⟩,trivial⟩

def Targeted (b : descriptor.Binding) (source out : request.Address) : Prop :=
  match b.target with
  | .Root => out = .Concrete RootName
  | .ParentOf _ => ∃ parents, ParentFold b.patterns.val [] parents ∧ Projected parents source out
  | .Resource _ | .Parent _ => out = source

private theorem parents_run (patterns : Vec domain.Pattern) :
    ∃ parents, domain.parents patterns = .ok parents ∧ ParentFold patterns.val [] parents.val := by
  have full {ps acc} (h : ParentFail ps acc) : UScalarTy.Usize.size ≤ acc.length + ps.length := by
    induction h with
    | skip => simp at *;omega
    | pushThenFail => simp at *;omega
    | pushFull => simp at *;omega
  have law := (parent_patterns_exact patterns (domain.parents patterns)).mp rfl
  generalize run : domain.parents patterns = result at law
  cases law with
  | ok out h => exact ⟨out,rfl,h⟩
  | fail h =>
    have over := full h
    have fit := patterns.bound
    simp at over
    omega

theorem target_address_exact (b : descriptor.Binding) (source : request.Address)
    (real : Real source) :
    ∃ out, request.target_address b source = .ok out ∧ Targeted b source out ∧ Real out := by
  cases target : b.target with
  | Root => exact ⟨.Concrete RootName,by simp [request.target_address,target,RootName,nameRoot],
      by simp [Targeted,target],Or.inl ⟨rfl,rfl⟩⟩
  | Resource _ | Parent _ =>
    exact ⟨source,by simp [request.target_address,target],by simp [Targeted,target],real⟩
  | ParentOf _ =>
    obtain ⟨parents,run,law⟩ := parents_run b.patterns
    obtain ⟨out,projected,meaning,outReal⟩ := parent_of_address_exact source parents.deref real
    change domain.parents b.patterns = .ok parents at run
    change request.parent_of_address source parents = .ok out at projected
    exact ⟨out,by simp [request.target_address,target,run,projected],
      by rw [Targeted,target]; exact ⟨parents.val,law,meaning⟩,outReal⟩

theorem Projected.unique {patterns source x y}
    (hx : Projected patterns source x) (hy : Projected patterns source y) : x = y := by
  cases source with
  | Concrete n =>
    obtain ⟨p,canonical,prefixEq,meaning⟩ := hx
    obtain ⟨q,canonical',prefixEq',meaning'⟩ := hy
    obtain rfl := (NameBytes.components_equal canonical canonical').mp (prefixEq.trans prefixEq'.symm)
    exact meaning.unique meaning'
  | Wildcard p =>
    by_cases empty : (PatternParent p).atoms.val = []
    · simp only [Projected,ite_eq_left empty] at hx hy
      exact hx.trans hy.symm
    · simp only [Projected,ite_eq_right empty] at hx hy
      exact hx.trans hy.symm
  | Missing ranges =>
    obtain ⟨p,rfl,eq⟩ := hx
    obtain ⟨q,rfl,eq'⟩ := hy
    exact congrArg request.Address.Missing (Slice.val_inj (eq.trans eq'.symm))
  | Unknown | Unbound => exact hx.trans hy.symm

/-- A parent is missing only where the name is. -/
theorem Targeted.missing {b source ps} (h : Targeted b source (.Missing ps)) : ∃ ranges, source = .Missing ranges := by
  unfold Targeted at h
  split at h
  · cases h
  · obtain ⟨_,_,h⟩ := h
    cases source <;> dsimp only [Projected] at h
    case Concrete =>
      obtain ⟨_,_,_,h⟩ := h
      unfold PlanPlaces.Concrete at h; split at h <;> cases h
    case Wildcard => split at h <;> cases h
    case Missing ranges => exact ⟨ranges,rfl⟩
    all_goals cases h
  all_goals exact ⟨ps,h.symm⟩

theorem Targeted.unique {b source x y} (hx : Targeted b source x) (hy : Targeted b source y) :
    x = y := by
  cases target : b.target with
  | Root | Resource _ | Parent _ =>
    simp only [Targeted,target] at hx hy
    exact hx.trans hy.symm
  | ParentOf _ =>
    simp only [Targeted,target] at hx hy
    obtain ⟨p,pLaw,projected⟩ := hx
    obtain ⟨q,qLaw,projected'⟩ := hy
    have foldLength {xs acc out} (h : ParentFold xs acc out) : out.length ≤ acc.length + xs.length := by
      induction h with
      | nil => simp
      | skip => simp;omega
      | push => simp at *;omega
    have ps : p.length < UScalarTy.Usize.size := by have := foldLength pLaw; have := b.patterns.bound; simp at *;omega
    have qs : q.length < UScalarTy.Usize.size := by have := foldLength qLaw; have := b.patterns.bound; simp at *;omega
    let pv : Vec domain.Pattern := ⟨p,ps⟩
    let qv : Vec domain.Pattern := ⟨q,qs⟩
    have eqp : domain.parents b.patterns = .ok pv := (parent_patterns_exact _ _).mpr (.ok pv pLaw)
    have eqq : domain.parents b.patterns = .ok qv := (parent_patterns_exact _ _).mpr (.ok qv qLaw)
    have same : p = q := congrArg Slice.val (Result.ok.inj (eqp.symm.trans eqq))
    exact projected.unique (same.symm ▸ projected')

theorem target_address_iff (b : descriptor.Binding) (source : request.Address) (real : Real source)
    (out : request.Address) :
    request.target_address b source = .ok out ↔ Targeted b source out := by
  obtain ⟨a,run,law,_⟩ := target_address_exact b source real
  rw [run,Result.ok.injEq]
  exact ⟨fun eq => eq ▸ law,law.unique⟩

#print axioms target_address_exact
#print axioms target_address_iff
end AuthzProof.PlanAddress
