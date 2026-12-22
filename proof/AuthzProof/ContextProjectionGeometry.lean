module
public import AuthzProof.ContextLaws
public import AuthzProof.Region
public import AuthzProof.Boundaries

/-! §§3.5–3.6. Cell boundaries are strict segment prefixes. Classification
    can be lifted from the cell's scope to every point it owns. Removing a
    boundary between two equal verdicts preserves the exact union of their
    regions, including the child's remaining holes. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec core.slice.iter
namespace AuthzProof.ContextProjectionGeometry
open ContextLaws Hierarchy

def StrictBelow (scope n : name.Name) : Prop :=
  Covers scope n ∧ scope.segments.val.length < n.segments.val.length

def Cuts (rules : List policy.Rule) (key : Str) (anchor n : name.Name) : Prop :=
  StrictBelow anchor n ∧ ∃ r ∈ rules, key ∈ r.keys.val ∧ r.scope = n

def InCell (rules : List policy.Rule) (key : Str) (anchor scope target : name.Name) : Prop :=
  Covers anchor scope ∧ Covers scope target ∧
    ∀ n, Cuts rules key anchor n → StrictBelow scope n → ¬ Covers n target

theorem cover_trans {a b c : name.Name} (ab : Covers a b) (bc : Covers b c) : Covers a c :=
  List.IsPrefix.trans ab bc

theorem cover_linear {a b c : name.Name} (aIn : Covers a c) (bIn : Covers b c) :
    Covers a b ∨ Covers b a := by
  have take_eq {xs ys : List Str} (prefixProof : xs <+: ys) : ys.take xs.length = xs := by
    obtain ⟨tail,eq⟩ := prefixProof
    rw [← eq,List.take_append_length]
  have ae := take_eq aIn
  have be := take_eq bIn
  rcases Nat.le_total a.segments.val.length b.segments.val.length with h | h
  · exact .inl (by simpa only [Covers,ae,be] using List.take_prefix_take_left (l := c.segments.val) h)
  · exact .inr (by simpa only [Covers,ae,be] using List.take_prefix_take_left (l := c.segments.val) h)

theorem StrictBelow.of_cover_not_back {a b : name.Name} (ab : Covers a b) (no : ¬ Covers b a) :
    StrictBelow a b := by
  refine ⟨ab,Nat.lt_of_le_of_ne ab.length_le ?_⟩
  intro same
  apply no
  have eq := ab.eq_of_length same
  show b.segments.val <+: a.segments.val
  rw [eq]

theorem InCell.matches {rules key anchor scope target rule}
    (cell : InCell rules key anchor scope target) (mem : rule ∈ rules) :
    Matches rule key target ↔ Matches rule key scope := by
  constructor
  · intro ⟨reaches,selected⟩
    by_cases par : Covers rule.scope scope
    · exact ⟨par,selected⟩
    have deeper := StrictBelow.of_cover_not_back ((cover_linear cell.2.1 reaches).resolve_right par) par
    have cut : Cuts rules key anchor rule.scope :=
      ⟨⟨cover_trans cell.1 deeper.1,Nat.lt_of_le_of_lt cell.1.length_le deeper.2⟩,rule,mem,selected,rfl⟩
    exact (cell.2.2 _ cut deeper reaches).elim
  · exact fun h => ⟨cover_trans h.1 cell.2.1,h.2⟩

theorem InCell.verdict {rules key anchor scope target kind}
    (cell : InCell rules key anchor scope target) :
    CellVerdict rules key scope kind ↔ CellVerdict rules key target kind := by
  have same (P : policy.Rule → Prop) : Has rules key scope P ↔ Has rules key target P := by
    exact ⟨fun ⟨r,m,h,p⟩ => ⟨r,m,(cell.matches m).mpr h,p⟩,
      fun ⟨r,m,h,p⟩ => ⟨r,m,(cell.matches m).mp h,p⟩⟩
  cases kind <;> simp only [CellVerdict,same]

def InOpen (scope : name.Name) (holes : List name.Name) (n : name.Name) : Prop :=
  Covers scope n ∧ ∀ h ∈ holes, ¬ Covers h n

/-- Replacing one direct child by its own holes absorbs exactly the region
    previously owned by that child. No assumption about rows is needed. -/
theorem absorb_region {scope child : name.Name} {rest grandchildren : List name.Name}
    (within : Covers scope child) (beneath : ∀ n ∈ grandchildren, Covers child n)
    (disjoint : ∀ h ∈ rest, ∀ n, Covers child n → ¬ Covers h n)
    (target : name.Name) :
    InOpen scope (rest ++ grandchildren) target ↔
      InOpen scope (child :: rest) target ∨ InOpen child grandchildren target := by
  constructor
  · rintro ⟨scopeIn,notHole⟩
    by_cases childIn : Covers child target
    · exact .inr ⟨childIn,fun n hn => notHole n (List.mem_append_right _ hn)⟩
    · refine .inl ⟨scopeIn,fun n hn => ?_⟩
      rcases List.mem_cons.mp hn with rfl | restIn
      · exact childIn
      · exact notHole n (List.mem_append_left _ restIn)
  · rintro (⟨scopeIn,notHole⟩ | ⟨childIn,notGrand⟩)
    · refine ⟨scopeIn,fun n hn membership => ?_⟩
      rcases List.mem_append.mp hn with inRest | inGrand
      · exact notHole n (List.mem_cons_of_mem _ inRest) membership
      · exact notHole child List.mem_cons_self (cover_trans (beneath n inGrand) membership)
    · refine ⟨cover_trans within childIn,fun n hn => ?_⟩
      rcases List.mem_append.mp hn with inRest | inGrand
      · exact disjoint n inRest target childIn
      · exact notGrand n inGrand

def ScopeName : context.Scope → name.Name
  | .Root => ⟨Str.ofBytes [],Vec.new _⟩
  | .Resource n | .Collection n => n

theorem scope_name_exact (s : context.Scope) : context.scope_to_name s = .ok (ScopeName s) := by
  cases s <;> simp [context.scope_to_name,ScopeName,nameRoot,nameClone]

def Tag (catalog : descriptor.Catalog) (n : name.Name) : context.Scope → Prop
  | .Root => n.segments.val = []
  | .Collection m => m = n ∧ n.segments.val ≠ [] ∧ Grants.IsCollection catalog n
  | .Resource m => m = n ∧ n.segments.val ≠ [] ∧ ¬ Grants.IsCollection catalog n

theorem scope_kind_exact (catalog : descriptor.Catalog) (n : name.Name) :
    ∃ tag, context.scope_kind_for catalog n = .ok tag ∧ Tag catalog n tag := by
  by_cases root : n.segments.val = []
  · exact ⟨.Root,by simp [context.scope_kind_for,nameIsRoot,root],root⟩
  obtain ⟨b,run,law⟩ := Grants.is_collection catalog n
  cases b
  · exact ⟨.Resource n,by simp [context.scope_kind_for,nameIsRoot,root,run,nameClone],
      ⟨rfl,root,fun p => Bool.false_ne_true (law.mpr p)⟩⟩
  · exact ⟨.Collection n,by simp [context.scope_kind_for,nameIsRoot,root,run,nameClone],
      ⟨rfl,root,law.mp rfl⟩⟩

private theorem untag_runs (holes : List context.Scope) (out : Vec name.Name)
    (room : out.val.length + holes.length < UScalarTy.Usize.size) :
    ∃ n result, n ≤ holes.length + 1 ∧
      Runs (fun (it,acc) => context.region_nonempty_loop0.body it acc)
        (⟨holes⟩,out) n (.ok result) ∧ result.val = out.val ++ holes.map ScopeName := by
  induction holes generalizing out with
  | nil => exact ⟨1,out,Nat.le_refl _,.done rfl,by simp⟩
  | cons hole rest ih =>
    have fit : out.val.length + 1 < UScalarTy.Usize.size := by simp at room;omega
    let grown : Vec name.Name := ⟨out.val ++ [ScopeName hole],by simpa using fit⟩
    have push := Vec.push_of_lt out (ScopeName hole) fit
    obtain ⟨n,result,bound,run,law⟩ := ih grown (by simp [grown] at room ⊢;omega)
    exact ⟨n+1,result,by simp;omega,.cont
      (by simp [context.region_nonempty_loop0.body,IteratorSliceIter.next_cons,scope_name_exact,push, grown]) run,
      by simp [law,grown]⟩

/-- Bounded canonical intersection with at least one pattern of `k`: there
    exists a legal bounded name realizing some pattern of `k`, at or below
    `scope`, and outside every excluded hole. -/
def IntersectsKey (k : descriptor.Key) (scope : name.Name) (holes : Slice context.Scope) : Prop :=
  ∃ p ∈ k.patterns.val, Region.Intersects
    ⟨scope,⟨holes.val.map ScopeName,by simpa using holes.bound⟩⟩ p

private theorem any_patterns (scope : name.Name) (excluded : Vec name.Name)
    (validHoles : Region.ValidHoles excluded.val)
    (room : 2 * (1 + 256 * excluded.val.length) + 65540 < UScalarTy.Usize.size) :
    ∀ (ps : List domain.Pattern),
      (∀ p ∈ ps, ValidPrefixIDs p scope) →
      ∃ b, context.region_nonempty_loop1 ⟨ps⟩ scope excluded = .ok b ∧
        (b = true ↔ ∃ p ∈ ps, Region.Intersects ⟨scope,excluded⟩ p) := by
  intro ps hvs
  induction ps with
  | nil =>
    refine ⟨false, ?_, by simp⟩
    unfold context.region_nonempty_loop1
    have hstep : context.region_nonempty_loop1.body scope excluded ⟨[]⟩ = .ok (.done false) := rfl
    exact (Runs.done hstep).iterate_eq (Nat.le_refl _)
  | cons p rest ih =>
    have hvp : ValidPrefixIDs p scope := hvs p List.mem_cons_self
    obtain ⟨hit, hrun, hiff⟩ := Region.intersects_total ⟨scope,excluded⟩ p hvp validHoles room
    cases hit with
    | true =>
      have hstep : context.region_nonempty_loop1.body scope excluded ⟨p :: rest⟩ = .ok (.done true) := by
        simp [context.region_nonempty_loop1.body,IteratorSliceIter.next_cons,hrun]
      exact ⟨true, (Runs.done hstep).iterate_eq (by change 1 ≤ rest.length + 2; omega),
        by simp [hiff.mp rfl]⟩
    | false =>
      obtain ⟨b, htail, htailIff⟩ := ih (fun q hq => hvs q (List.mem_cons_of_mem _ hq))
      have hstep : context.region_nonempty_loop1.body scope excluded ⟨p :: rest⟩ = .ok (.cont ⟨rest⟩) := by
        simp [context.region_nonempty_loop1.body,IteratorSliceIter.next_cons,hrun]
      refine ⟨b, ?_, ?_⟩
      · unfold context.region_nonempty_loop1 at htail ⊢
        change iterate (fun it => context.region_nonempty_loop1.body scope excluded it) (rest.length + 2) ⟨p :: rest⟩ = _
        simp only [iterate, hstep]
        exact htail
      · rw [htailIff]
        have hnot : ¬ Region.Intersects ⟨scope,excluded⟩ p := fun h => Bool.false_ne_true (hiff.mpr h)
        simp [hnot]

theorem region_nonempty_exact (k : descriptor.Key) (scope : name.Name) (holes : Slice context.Scope)
    (validScope : ∀ p ∈ k.patterns.val, ValidPrefixIDs p scope)
    (validHoles : Region.ValidHoles (holes.val.map ScopeName))
    (room : 2 * (1 + 256 * holes.val.length) + 65540 < UScalarTy.Usize.size) :
    ∃ b, context.region_nonempty k scope holes = .ok b ∧ (b = true ↔ IntersectsKey k scope holes) := by
  obtain ⟨_,excluded,limit,run,law⟩ := untag_runs holes.val (Vec.new _) (by simpa using holes.bound)
  have prep : context.region_nonempty_loop0 ⟨holes.val⟩ (Vec.new name.Name) = .ok excluded := run.iterate_eq limit
  have eq : excluded = ⟨holes.val.map ScopeName,by simpa using holes.bound⟩ := Slice.val_inj (by simpa using law)
  obtain ⟨b,scan,meaning⟩ := any_patterns scope excluded (by simpa [eq] using validHoles)
    (by simpa [eq] using room) k.patterns.val validScope
  refine ⟨b,?_,by simpa only [IntersectsKey,eq] using meaning⟩
  simpa only [context.region_nonempty,into_iter_eq_ok,bind_ok,prep,
    nameClone,descriptor.Key.impl.patterns,Vec.deref_eq] using scan

def HiddenRisk (key : Str) (anchor : name.Name) (r : policy.Rule) : Prop :=
  key ∈ r.hidden.val ∧ key ∈ r.keys.val ∧
    ((Covers r.scope anchor ∧ ¬ Sure r) ∨ (¬ Covers r.scope anchor ∧ Covers anchor r.scope))

theorem private_rule_exact (rules : Slice policy.Rule) (key : Str) (anchor : name.Name) :
    Grants.Tests (context.key_has_private_rule rules key anchor)
      (∃ r ∈ rules.val, HiddenRisk key anchor r) := by
  refine Scan.any (context.key_has_private_rule_loop.body key anchor) _ rfl ?_ rules.val
  intro r rest
  obtain ⟨above,outer,outerLaw⟩ := prefixTest r.scope anchor
  obtain ⟨below,inner,innerLaw⟩ := prefixTest anchor r.scope
  have selects := Evidence.selects textEquality r key
  have hidden := containsString r.hidden key
  change core.slice.Slice.contains alloc.string.PartialEqString r.hidden key = _ at hidden
  by_cases yes : key ∈ r.hidden.val <;> by_cases picked : key ∈ r.keys.val <;> cases above <;> cases below <;>
    cases predicate : r.predicate <;> cases err : r.may_error <;>
    simp [HiddenRisk,context.key_has_private_rule_loop.body,IteratorSliceIter.next_cons,Vec.deref_eq,hidden,
      selects,yes,picked,alloc.string.String.deref,alloc.string.String.as_str,outer,inner,
      ← outerLaw,← innerLaw,Sure,predicate,err,core.option.Option.is_some]

/-- No claim, hole, or budget bit for a withheld key is added by this step. -/
theorem context_key_withheld (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (boundaries : Slice policy.document.Boundary) (anchor : name.Name) (profile : context.Profile)
    (budget : Option Std.Usize) (region : domain.Pattern) (k : descriptor.Key) (rest : List descriptor.Key)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope)) (keys : Vec (Vec Str)) (omitted : Bool)
    (why : (¬ ∃ p ∈ k.patterns.val, Reaches p anchor) ∨
      Grants.PrivateBelow boundaries k.permission.key region ∨
      (∃ r ∈ rules.val, HiddenRisk k.permission.key anchor r)) :
    context.project_context_loop0.body catalog rules boundaries anchor profile budget region
      ⟨k :: rest⟩ forms keys omitted = .ok (.cont (⟨rest⟩,forms,keys,omitted)) := by
  obtain ⟨reaches,run,reachable⟩ := key_reaches k anchor
  obtain ⟨atBoundary,test,boundary⟩ := Grants.private_below boundaries k.permission.key region
  obtain ⟨hidden,scan,marked⟩ := private_rule_exact rules k.permission.key anchor
  have origin : reaches = true ↔ ∃ p ∈ k.patterns.val, Reaches p anchor := reachable
  rw [← origin,← boundary,← marked] at why
  cases reaches with
  | false => simp [context.project_context_loop0.body,IteratorSliceIter.next_cons,run]
  | true =>
    cases atBoundary with
    | true => simp [context.project_context_loop0.body,IteratorSliceIter.next_cons,run,test]
    | false =>
      cases hidden with
      | true => simp [context.project_context_loop0.body,IteratorSliceIter.next_cons,run,test,scan]
      | false => simp at why

#print axioms region_nonempty_exact
#print axioms private_rule_exact
#print axioms context_key_withheld
end AuthzProof.ContextProjectionGeometry
