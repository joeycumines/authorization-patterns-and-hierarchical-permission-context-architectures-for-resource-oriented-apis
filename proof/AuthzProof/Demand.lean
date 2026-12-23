module
public import AuthzProof.PolicyDecision
public import AuthzProof.PolicyGeometry

/-! §4.3. One observation at the authority's revision can satisfy several
    permissions. Predicate names and fallible grant slots are retained in
    first-occurrence order, independently. Demand construction does not
    itself assert that any of those facts hold. -/
@[expose] public section
open Aeneas.Bounded authz server.point
namespace AuthzProof.Demands
open Gives Grants

def Supported (rs : List policy.Rule) (k : Str) (t : name.Name) (handlers : List Str) :=
  ∀ r ∈ rs, Matches r k t → ∀ p, r.predicate = some p → p ∈ handlers

theorem supported (rs : Slice policy.Rule) (k : Str) (t : name.Name) (handlers : Slice Str) :
    Tests (server.supported rs k t handlers) (Supported rs.val k t handlers.val) := by
  refine Scan.all (server.supported_loop.body k t handlers)
    (fun r => Matches r k t → ∀ p, r.predicate = some p → p ∈ handlers.val) rfl ?_ rs.val
  intro r xs
  obtain ⟨b,check,iff⟩ := prefixTest r.scope t
  cases b <;> cases e : r.predicate <;>
    simp [Matches,← iff,server.supported_loop.body,check,e,Decision.ruleLaws.selects,
      alloc.string.String.deref,alloc.string.String.as_str,containsString]
  all_goals split <;> simp_all <;> exact Classical.em _ |>.symm

def Seen (d : Demand) (index : Std.Usize) :=
  ∃ e ∈ d.evaluations.val, e.rule.source = index

theorem seen (d : Demand) (index : Std.Usize) :
    Tests (Demand.includes d index) (Seen d index) := by
  refine Scan.any (Demand.includes_loop.body index) (fun e => e.rule.source = index)
    rfl ?_ d.evaluations.val
  intro e es
  by_cases h : e.rule.source = index <;> simp [Demand.includes_loop.body,h]

def Names (d : Demand) (r : policy.Rule) (ps : Slice Str) :=
  match r.predicate with
  | none => ps = d.predicates
  | some p => if p ∈ d.predicates.val then ps = d.predicates
              else ps.val = d.predicates.val ++ [p]

def Slots (sub rev : Str) (d : Demand) (r : policy.Rule) (es : Slice policy.Evaluation) :=
  Pick (r.may_error = true ∧ ¬ Seen d r.source)
    (fun v : Slice policy.Evaluation => v.val = d.evaluations.val ++ [⟨sub,rev,d.target,r⟩])
    (· = d.evaluations) es

def Contributes (sub rev k : Str) (d : Demand) (r : policy.Rule) (next : Demand) :=
  Pick (Matches r k d.target)
    (fun v : Demand => v.target = d.target ∧ Names d r v.predicates ∧ Slots sub rev d r v.evaluations)
    (· = d) next

inductive Requires (sub rev k : Str) : Demand → List policy.Rule → Demand → Prop
  | nil {d} : Requires sub rev k d [] d
  | cons {d r rs mid done} : Contributes sub rev k d r mid →
      Requires sub rev k mid rs done → Requires sub rev k d (r::rs) done

private abbrev State := core.slice.iter.Iter policy.Rule × Demand
private abbrev step (sub rev k : Str) (x : State) :=
  Demand.include_rules_loop.body sub rev k x.1 x.2

private theorem names (d : Demand) (r : policy.Rule)
    (space : d.predicates.val.length + 1 < UScalarTy.Usize.size) :
    ∃ ps : Slice Str, ps.val.length ≤ d.predicates.val.length + 1 ∧ ∀ v, Names d r v ↔ v = ps := by
  cases eq : r.predicate with
  | none => exact ⟨d.predicates,Nat.le_succ _,by simp [Names,eq]⟩
  | some p =>
    by_cases has : p ∈ d.predicates.val
    · exact ⟨d.predicates,Nat.le_succ _,by simp [Names,eq,has]⟩
    let next : Slice Str := ⟨d.predicates.val ++ [p],by simpa using space⟩
    refine ⟨next,by simp [next],?_⟩
    intro v
    simp only [Names,eq,ite_eq_right has]
    exact ⟨fun h => Slice.val_inj h,fun h => h.symm ▸ rfl⟩

-- The translation distributes the suffix of the loop body into each
-- arm of the optional-predicate match. Rejoin at the updated name set.
set_option hygiene false in
macro "resolve_names" : tactic => `(tactic| (
  have chosen := (unique ps).mpr rfl
  unfold Names at chosen
  cases opt : r.predicate
  case' none =>
    have ident : {r with predicate := none} = r := by rw [← opt]
    rw [opt] at chosen
    have eq : ps = d.predicates := chosen
    subst ps
    dsimp only
    try rw [ident]
  case' some p =>
    rw [opt] at chosen
    have ident : {r with predicate := some p} = r := by rw [← opt]
    by_cases has : p ∈ d.predicates.val
    case' pos =>
      simp only [ite_eq_left has] at chosen
      subst ps
      simp only [containsString,has,decide_true,ite_true,bind_ok,ident]
    case' neg =>
      simp only [ite_eq_right has] at chosen
      have insert : alloc.vec.Vec.push d.predicates p = .ok ps :=
        alloc.vec.Vec.push_eq_ok_iff.mpr chosen
      simp only [containsString,has,decide_false,Bool.false_eq_true,ite_false,bind_ok,
        ident,textClone,insert]))

private theorem contribution (sub rev k : Str) (r : policy.Rule) (rs : List policy.Rule) (d : Demand)
    (pspace : d.predicates.val.length + 1 < UScalarTy.Usize.size)
    (espace : d.evaluations.val.length + 1 < UScalarTy.Usize.size) :
    ∃ next, step sub rev k (⟨r::rs⟩,d) = .ok (.cont (⟨rs⟩,next)) ∧
      next.predicates.val.length ≤ d.predicates.val.length + 1 ∧
      next.evaluations.val.length ≤ d.evaluations.val.length + 1 ∧
      ∀ v, Contributes sub rev k d r v ↔ v = next := by
  obtain ⟨b,check,scope⟩ := prefixTest r.scope d.target
  simp only [step,Demand.include_rules_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
    check,bind_ok,alloc.string.String.deref,alloc.string.String.as_str,Decision.ruleLaws.selects,
    alloc.vec.Vec.deref_eq,Contributes,Matches,← scope]
  cases b
  case false =>
    exact ⟨d,rfl,Nat.le_succ _,Nat.le_succ _,by simp [Pick]⟩
  by_cases key : k ∈ r.keys.val
  case neg =>
    exact ⟨d,by simp [key],Nat.le_succ _,Nat.le_succ _,by simp [Pick,key]⟩
  obtain ⟨ps,bound,unique⟩ := names d r pspace
  simp only [key,decide_true,ite_true,and_self,pick_true trivial]
  obtain ⟨known,lookup,spec⟩ := seen {d with predicates := ps} r.source
  change known = true ↔ Seen d r.source at spec
  by_cases add : r.may_error = true ∧ ¬ Seen d r.source
  · have fresh := Bool.eq_false_iff.mpr (mt spec.mp add.2)
    let entry : policy.Evaluation := ⟨sub,rev,d.target,r⟩
    let es : Slice policy.Evaluation := ⟨d.evaluations.val ++ [entry],by simpa using espace⟩
    have push : alloc.vec.Vec.push d.evaluations entry = .ok es := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    refine ⟨⟨d.target,ps,es⟩,?_,bound,by simp [es],?_⟩
    · resolve_names
      all_goals
        simp only [ite_eq_left add.1,lookup,fresh,bind_ok,Bool.false_eq_true,ite_false,textClone,
          nameClone,Evidence.rule_clone]
        rw [push];rfl
    rintro ⟨t,p,e⟩
    simp only [unique,Slots,pick_true add,Demand.mk.injEq]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => Slice.val_inj h,fun h => h.symm ▸ rfl⟩
  refine ⟨⟨d.target,ps,d.evaluations⟩,?_,bound,Nat.le_succ _,?_⟩
  · by_cases may : r.may_error = true
    · have existsSlot := spec.mpr (Classical.byContradiction (fun no => add ⟨may,no⟩))
      resolve_names
      all_goals simp [may,lookup,existsSlot]
    resolve_names
    all_goals simp [may]
  rintro ⟨t,p,e⟩
  simp only [unique,Slots,pick_false add,Demand.mk.injEq]

theorem demands_rules (rules : Slice policy.Rule) (subject revision : Str) (d : Demand) (k : Str)
    (pspace : d.predicates.val.length + rules.val.length < UScalarTy.Usize.size)
    (espace : d.evaluations.val.length + rules.val.length < UScalarTy.Usize.size) :
    Gives Eq (Demand.include_rules d rules subject revision k)
      (Requires subject revision k d rules.val) := by
  let body := step subject revision k
  suffices scan : ∀ (rs : List policy.Rule) (d : Demand),
      d.predicates.val.length + rs.length < UScalarTy.Usize.size →
      d.evaluations.val.length + rs.length < UScalarTy.Usize.size →
      Gives Eq (loop body (⟨rs⟩,d)) (Requires subject revision k d rs) from
    scan _ _ pspace espace
  intro rs
  induction rs with
  | nil =>
    intro d _ _
    refine ⟨d,d,rfl,rfl,fun _ => ⟨?_,fun h => h ▸ .nil⟩⟩
    intro h; cases h; rfl
  | cons r rs ih =>
    intro d p e
    rw [List.length_cons] at p e
    obtain ⟨mid,go,b1,b2,only⟩ := contribution subject revision k r rs d (by omega) (by omega)
    obtain ⟨out,_,run,rfl,rest⟩ := ih mid (by omega) (by omega)
    refine ⟨out,out,(SchemaRules.iterate_step go).trans run,rfl,fun t =>
      ⟨?_,fun h => .cons ((only _).mpr rfl) ((rest _).mpr h)⟩⟩
    intro h;cases h with
    | cons head tail => cases (only _).mp head;exact (rest _).mp tail

theorem demands (auth : server.Authority) (d : Demand) (k : Str)
    (pspace : d.predicates.val.length + auth.rules.val.length < UScalarTy.Usize.size)
    (espace : d.evaluations.val.length + auth.rules.val.length < UScalarTy.Usize.size) :
    Gives Eq (Demand.include d auth k) (Requires auth.subject auth.revision k d auth.rules.val) :=
  demands_rules auth.rules auth.subject auth.revision d k pspace espace

#print axioms demands_rules
#print axioms demands
#print axioms supported
end AuthzProof.Demands
