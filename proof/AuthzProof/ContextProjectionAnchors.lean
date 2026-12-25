module
public import AuthzProof.PlanNames

/-! §4.1. Admission recognizes a local resource, the separately represented
    service root, or a spelling that uses an indirect prefix. Visibility
    affects which admitted spelling receives a context, never admission. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.ContextProjectionAnchors
open Hierarchy PlanNames
open scoped Classical

abbrev Checked (α : Type) := core.result.Result α context.ContextError

def Indirect (aliases : Slice alias.Alias) (n : name.Name) : Prop :=
  ∃ r, Resolved (.Verified aliases) n.segments.val r ∧ r.indirect = true

private theorem trace (aliases : Slice alias.Alias) (n : name.Name) (nameValid : Canonical n)
    (targets : Targets (.Verified aliases)) :
    ∃ r, alias.resolve (.Verified aliases) n.segments = .ok r ∧
      Resolved (.Verified aliases) n.segments.val r ∧ BoundedState n.segments.val r := by
  have sizes := NameBytes.limits nameValid
  exact resolve_exact (.Verified aliases) targets n.segments (canonical_weight nameValid)
    sizes.2.2.1 (fun t hm => (sizes.2.2.2 t hm).2)

theorem is_indirect_exact (aliases : Slice alias.Alias) (n : name.Name) (nameValid : Canonical n)
    (targets : Targets (.Verified aliases)) :
    ∃ b, context.is_indirect aliases n = .ok b ∧ (b = true ↔ Indirect aliases n) := by
  obtain ⟨r,run,meaning,_⟩ := trace aliases n nameValid targets
  refine ⟨r.indirect,by simp [context.is_indirect,nameSegments,run],?_⟩
  exact ⟨fun h => ⟨r,meaning,h⟩,fun ⟨s,spec,h⟩ => (spec.unique meaning) ▸ h⟩

def Admissible (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) (n : name.Name) : Prop :=
  n.segments.val = [] ∨ IsResource catalog n ∨ Indirect aliases n

private def AcceptedRest (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (seen rest : List name.Name) : Prop :=
  (∀ n ∈ rest, Admissible catalog aliases n ∧ n.path ∉ seen.map (·.path)) ∧
  (rest.map (·.path)).Nodup

private theorem next_iff (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (seen rest : List name.Name) (n : name.Name) :
    AcceptedRest catalog aliases seen (n :: rest) ↔
      (Admissible catalog aliases n ∧ n.path ∉ seen.map (·.path)) ∧
      AcceptedRest catalog aliases (seen ++ [n]) rest := by
  simp only [AcceptedRest,List.forall_mem_cons,List.map_cons,List.nodup_cons,List.map_append,
    List.mem_append,List.map_nil,List.mem_singleton,not_or]
  constructor
  · rintro ⟨⟨hn,other⟩,different,nodup⟩
    refine ⟨hn,fun m hm => ⟨(other m hm).1,(other m hm).2,?_⟩,nodup⟩
    exact fun e => different (List.mem_map.mpr ⟨m,hm,e⟩)
  · rintro ⟨hn,other,nodup⟩
    refine ⟨⟨hn,fun m hm => ⟨(other m hm).1,(other m hm).2.1⟩⟩,?_,nodup⟩
    rintro h
    obtain ⟨m,hm,e⟩ := List.mem_map.mp h
    exact (other m hm).2.2 e

private abbrev ScanState := Vec name.Name × Std.Usize
private abbrev anchor_step (catalog : descriptor.Catalog) (anchors : Slice name.Name)
    (aliases : Slice alias.Alias) (st : ScanState) :=
  context.validate_query_anchors_loop.body catalog anchors aliases st.1 st.2

private theorem admission_step (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (targets : Targets (.Verified aliases)) (anchors : Slice name.Name) (seen : Vec name.Name)
    (i : Std.Usize) (length : seen.val.length = i.val) (n : name.Name)
    (atI : anchors.val[i.val]? = some n) (nameValid : Canonical n) :
    let good := Admissible catalog aliases n ∧ n.path ∉ seen.val.map (·.path)
    (good ∧ ∃ st, anchor_step catalog anchors aliases (seen,i) = .ok (.cont st) ∧
      st.1.val = seen.val ++ [n] ∧ st.2.val = i.val + 1) ∨
    (¬ good ∧ anchor_step catalog anchors aliases (seen,i) = .ok (.done (.Err .InvalidQuery))) := by
  classical
  obtain ⟨b,indirect,indirectLaw⟩ := is_indirect_exact aliases n nameValid targets
  obtain ⟨p,resource,resourceLaw⟩ := catalog_is_resource catalog n
  obtain ⟨dup,contains,dupLaw⟩ := containsName seen n
  change core.slice.Slice.contains name.Name.Insts.CoreCmpPartialEqName seen n = .ok dup at contains
  have dupMeaning : dup = true ↔ n.path ∈ seen.val.map (·.path) := by
    rw [dupLaw,List.mem_map]
  have inside := (List.getElem?_eq_some_iff.mp atI).1
  have hit : i < anchors.len := by change i.val < anchors.len.val; simpa using inside
  have get : anchors.index_usize i = .ok n := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp atI)
  let next : Std.Usize := ⟨i.val + 1,Nat.lt_of_le_of_lt inside anchors.bound⟩
  have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
  have room : seen.val.length + 1 < UScalarTy.Usize.size := by rw [length]; exact next.bound
  let grown : Vec name.Name := ⟨seen.val ++ [n],by simpa using room⟩
  have push : seen.push n = .ok grown := Vec.push_of_lt _ _ room
  by_cases root : n.segments.val = [] <;> cases p <;> cases b <;> cases dup <;>
    simp [anchor_step,context.validate_query_anchors_loop.body,hit,get,nameIsRoot,root,resource,indirect,
      Vec.deref_eq,contains,nameClone,push,inc,grown,next,Admissible,← resourceLaw,← indirectLaw,← dupMeaning]

private theorem admission_runs (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (targets : Targets (.Verified aliases)) (anchors : Slice name.Name)
    (names : ∀ n ∈ anchors.val, Canonical n)
    (rest : List name.Name) (seen : Vec name.Name) (i : Std.Usize)
    (inside : i.val ≤ anchors.val.length) (length : seen.val.length = i.val)
    (suffix : anchors.val.drop i.val = rest) :
    ∃ k b, k ≤ rest.length + 1 ∧
      Runs (anchor_step catalog anchors aliases) (seen,i) k
        (.ok (if b = true then core.result.Result.Ok () else .Err .InvalidQuery)) ∧
      (b = true ↔ AcceptedRest catalog aliases seen.val rest) := by
  classical
  induction rest generalizing seen i with
  | nil =>
    have stop : ¬ i < anchors.len := by
      change ¬ i.val < anchors.len.val
      rw [Slice.len_val]
      exact Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp suffix)
    exact ⟨1,true,Nat.le_refl _,.done (by simp [anchor_step,context.validate_query_anchors_loop.body,stop]),
      by simp [AcceptedRest]⟩
  | cons n rest ih =>
    have item : anchors.val[i.val]? = some n := by rw [← List.head?_drop,suffix];rfl
    have nameValid := names n (List.mem_of_getElem? item)
    rcases admission_step catalog aliases targets anchors seen i length n item nameValid
      with ⟨good,⟨out,next⟩,step,eq,inc⟩ | ⟨bad,stop⟩
    · change next.val = i.val + 1 at inc
      change out.val = seen.val ++ [n] at eq
      have lower : next.val ≤ anchors.val.length := by rw [inc]; exact (List.getElem?_eq_some_iff.mp item).1
      have tail : anchors.val.drop next.val = rest := by rw [inc,← List.tail_drop,suffix]; rfl
      obtain ⟨k,b,bound,run,result⟩ := ih out next lower (by simp [eq,inc,length]) tail
      refine ⟨k+1,b,by simp;omega,.cont step run,?_⟩
      rw [next_iff,← eq,and_iff_right good]
      exact result
    · exact ⟨1,false,by simp,.done stop,by
        simp only [Bool.false_eq_true,false_iff,next_iff]
        exact fun h => bad h.1⟩

def ValidAnchors (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) (anchors : List name.Name) : Prop :=
  (∀ n ∈ anchors, Admissible catalog aliases n) ∧ (anchors.map (·.path)).Nodup

theorem validate_anchors_exact (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) (anchors : Slice name.Name)
    (names : ∀ n ∈ anchors.val, Canonical n) (targets : Targets (.Verified aliases)) :
    ∃ b : Bool, context.validate_query_anchors catalog anchors aliases =
        .ok (if b = true then .Ok () else .Err .InvalidQuery) ∧
      (b = true ↔ ValidAnchors catalog aliases anchors.val) := by
  let zero : Std.Usize := ⟨0,by decide⟩
  obtain ⟨k,b,limit,run,meaning⟩ := admission_runs catalog aliases targets anchors names
    anchors.val (Vec.new _) zero (Nat.zero_le _) rfl rfl
  have budget : k ≤ LoopBound.steps (Vec.new name.Name,zero) := by
    change k ≤ UScalarTy.Usize.size - 0
    have := anchors.bound
    omega
  exact ⟨b,run.iterate_eq budget,by simpa [AcceptedRest,ValidAnchors] using meaning⟩

def QueryAdmission (catalog : descriptor.Catalog) (q : context.Query) (aliases : Slice alias.Alias) :
    Checked Str → Prop
  | .Ok service => catalog.service = some service ∧ q.service = service ∧
      q.anchors.val ≠ [] ∧ q.anchors.val.length ≤ 1024 ∧ ValidAnchors catalog aliases q.anchors.val
  | .Err reason => reason = .InvalidQuery ∧ ¬ (catalog.service = some q.service ∧
      q.anchors.val ≠ [] ∧ q.anchors.val.length ≤ 1024 ∧ ValidAnchors catalog aliases q.anchors.val)

theorem validate_query_exact (catalog : descriptor.Catalog) (q : context.Query) (aliases : Slice alias.Alias)
    (names : ∀ n ∈ q.anchors.val, Canonical n) (targets : Targets (.Verified aliases)) :
    ∃ r, context.validate_query catalog q aliases = .ok r ∧ QueryAdmission catalog q aliases r := by
  have service : descriptor.Catalog.api_service catalog = .ok catalog.service := by
    cases svc : catalog.service <;> simp [descriptor.Catalog.api_service,svc,
      alloc.string.String.deref,alloc.string.String.as_str]
  simp only [context.validate_query,service,bind_ok]
  cases svc : catalog.service with
  | none => exact ⟨.Err .InvalidQuery,rfl,by simp [QueryAdmission,svc]⟩
  | some n =>
    have ne : alloc.string.String.ne_str q.service n = .ok (!decide (q.service = n)) := by
      unfold alloc.string.String.ne_str
      change (do let b ← alloc.string.String.eq q.service n; Result.ok (!b)) = _
      rw [textEquality q.service n,bind_ok]
    simp only [ne,bind_ok]
    by_cases same : q.service = n
    · have over : q.anchors.len > (⟨1024,by decide⟩ : Std.Usize) ↔ 1024 < q.anchors.val.length := by
        change 1024 < q.anchors.len.val ↔ _
        rw [Vec.len_val]
      by_cases empty : q.anchors.val = []
      · exact ⟨.Err .InvalidQuery,by simp [same,Vec.is_empty,empty],by simp [QueryAdmission,empty]⟩
      by_cases large : 1024 < q.anchors.val.length
      · exact ⟨.Err .InvalidQuery,by simp [same,Vec.is_empty,over.mpr large],
          ⟨rfl,fun h => Nat.not_le_of_gt large h.2.2.1⟩⟩
      have short : ¬ q.anchors.len > (⟨1024,by decide⟩ : Std.Usize) := mt over.mp large
      obtain ⟨b,run,meaning⟩ := validate_anchors_exact catalog aliases q.anchors names targets
      change context.validate_query_anchors catalog q.anchors aliases = _ at run
      have call := Nat.le_of_not_gt large
      cases b
      · have no : ¬ ValidAnchors catalog aliases q.anchors.val := fun h => Bool.false_ne_true (meaning.mpr h)
        exact ⟨.Err .InvalidQuery,by simp [same,Vec.is_empty,short,run,
          core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame],
          by simp [QueryAdmission,no]⟩
      · exact ⟨.Ok n,by simp [same,Vec.is_empty,empty,short,run,core.result.Result.Insts.CoreOpsTry.branch,
          alloc.string.String.from_str],⟨svc,same,empty,call,meaning.mp rfl⟩⟩
    · exact ⟨.Err .InvalidQuery,by simp [same],by simp [QueryAdmission,svc,Ne.symm same]⟩

def AnchorOutcome (catalog : descriptor.Catalog) (requested : name.Name) (r : alias.Resolution) :
    Checked (Option name.Name) → Prop :=
  if r.missing.val ≠ [] ∨ r.visible = false then (· = .Ok none)
  else if r.indirect = false then (· = .Ok (some requested))
  else fun answer =>
    match answer with
    | .Ok (some n) => Spells (spelling r.segments.val) n ∧ IsResource catalog n
    | .Err kind => kind = .Fault ∧ ¬ ∃ n, Spells (spelling r.segments.val) n ∧ IsResource catalog n
    | .Ok none => False

theorem resolve_anchor_exact (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (requested : name.Name) (names : Canonical requested) (targets : Targets (.Verified aliases)) :
    ∃ r out, context.resolve_anchor catalog requested aliases = .ok out ∧
      Resolved (.Verified aliases) requested.segments.val r ∧ AnchorOutcome catalog requested r out ∧
      ∀ n, out = .Ok (some n) → Canonical n := by
  classical
  obtain ⟨r,run,resolved,bounds⟩ := trace aliases requested names targets
  simp only [context.resolve_anchor,nameSegments,Vec.deref_eq,run,bind_ok]
  by_cases lost : r.missing.val = []
  · cases vis : r.visible
    · exact ⟨r,.Ok none,by simp [Vec.is_empty,lost],resolved,by simp [AnchorOutcome,vis],by simp⟩
    cases indirect : r.indirect
    · exact ⟨r,.Ok (some requested),by simp [Vec.is_empty,lost,nameClone],resolved,
        by simp [AnchorOutcome,vis,lost,indirect],by simpa using names⟩
    have size : weight r.segments.val < UScalarTy.Usize.size := by
      have w := bounds.found.weight_le
      have limit := canonical_weight names
      have room : 131074 < UScalarTy.Usize.size := by decide
      omega
    obtain ⟨text,join,bytes,valid⟩ := join_exact r.segments size bounds.found.utf8
    obtain ⟨parsed,call,law⟩ := NameParse.parse_total text valid
    change alias.join r.segments = _ at join
    simp only [show r.missing.is_empty = .ok true from Vec.is_empty_eq_ok_true_iff.mpr (by simp [lost]),ite_true,bind_ok,join,
      alloc.string.String.deref,alloc.string.String.as_str,call]
    cases parsed with
    | Ok n =>
      have spelled : Spells text.bytes.val n := law
      obtain ⟨b,check,exactness⟩ := Alias.valid_canonical_iff catalog n
      have resource : b = true ↔ IsResource catalog n := by simpa [spelled.2.2.1] using exactness
      cases b
      · have no : ¬ ∃ p, Spells (spelling r.segments.val) p ∧ IsResource catalog p := by
          rintro ⟨p,spelled',valid⟩
          rw [← bytes] at spelled'
          have eq := core.result.Result.Ok.inj (NameParse.Meaning.unique spelled spelled')
          exact Bool.false_ne_true (resource.mpr (eq.symm ▸ valid))
        exact ⟨r,.Err .Fault,by simp [check],resolved,by simp [AnchorOutcome,vis,lost,indirect,no],by simp⟩
      · have canonical : Canonical n := .inr ⟨_,spelled⟩
        exact ⟨r,.Ok (some n),by simp [check],resolved,by
          simpa [AnchorOutcome,vis,lost,indirect,← bytes] using And.intro spelled (resource.mp rfl),
          by simpa using canonical⟩
    | Err reason =>
      have no : ¬ ∃ n, Spells (spelling r.segments.val) n ∧ IsResource catalog n := by
        rintro ⟨n,h,_⟩
        rw [← bytes] at h
        have contradiction := (NameParse.parse_iff text valid (.Ok n)).mpr h
        rw [call] at contradiction
        cases contradiction
      exact ⟨r,.Err .Fault,rfl,resolved,by simp [AnchorOutcome,vis,lost,indirect,no],by simp⟩
  · exact ⟨r,.Ok none,by simp [Vec.is_empty,lost],resolved,by simp [AnchorOutcome,lost],by simp⟩

#print axioms validate_query_exact
#print axioms resolve_anchor_exact
end AuthzProof.ContextProjectionAnchors
