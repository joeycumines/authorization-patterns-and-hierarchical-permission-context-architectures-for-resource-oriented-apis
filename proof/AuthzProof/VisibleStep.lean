module
public import AuthzProof.ObserveRead

/-! §3.6. Direct permits and explicit visibility are independent sources
    of evidence. A collection needs its parent. A local, non-represented
    parent cannot acquire visibility from a read of another resource. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Hierarchy

theorem any_member {α : Type} (body : core.slice.iter.Iter α →
    Result (ControlFlow (core.slice.iter.Iter α) Bool)) (P : α → Prop) (xs : List α)
    (stop : body ⟨[]⟩ = .ok (.done false))
    (step : ∀ x ∈ xs, ∀ rest, (P x ∧ body ⟨x::rest⟩ = .ok (.done true)) ∨
      (¬ P x ∧ body ⟨x::rest⟩ = .ok (.cont ⟨rest⟩))) :
    Tests (loop body ⟨xs⟩) (∃ x ∈ xs, P x) := by
  induction xs with
  | nil => exact ⟨false,SchemaRules.iterate_done (n := 0) stop,by simp⟩
  | cons x xs ih =>
    change Tests (iterate body (xs.length+1+1) ⟨x::xs⟩) _
    rcases step x List.mem_cons_self xs with ⟨yes,run⟩ | ⟨no,go⟩
    · exact ⟨true,SchemaRules.iterate_done run,by simp [yes]⟩
    rw [SchemaRules.iterate_step go]
    exact (ih (fun _ h => step _ (List.mem_cons_of_mem _ h))).same (by simp [no])

theorem owns_scope (g : policy.Grant) (direct : Bool) :
    Tests (policy.expand.names_own_scope g direct) (direct = true ∧ g.effect = .Permit) := by
  unfold policy.expand.names_own_scope
  cases direct <;> cases g.effect <;>
    first | exact ⟨false,rfl,by simp⟩ | exact ⟨true,rfl,by simp⟩

theorem grants_any (p : Policy) (c : descriptor.Catalog) (g : policy.Grant) :
    Tests (policy.expand.Policy.grants_any p c g) (GrantsAny p c g) := by
  refine Scan.any (policy.expand.Policy.grants_any_loop.body p g)
    (fun k => Expansion.Eligible p g k ∧ Selection.Kept p.ceilings.val g .Unrestricted k ∧
      ¬ Selection.Conflict p.ceilings.val g .Unrestricted k) rfl ?_ c.keys.val
  intro k rest
  obtain ⟨r,reaches,near⟩ := reach k g.scope
  obtain ⟨s,selects,chosen⟩ := Selection.grant p g k.permission
  obtain ⟨answer,run,pass⟩ := allowed p.ceilings g k
  simp only [Expansion.Eligible,← near,← chosen,← pass]
  cases r <;> cases s <;> rcases answer with (_ | _) | _ <;>
    simp [policy.expand.Policy.grants_any_loop.body,reaches,selects,run]

def DirectSite (p : Policy) (c : descriptor.Catalog) (who : Str) (n : name.Name) :=
  ∃ a ∈ p.bindings.val, a.recipient = .Subject who ∧ a.grant.effect = .Permit ∧
    a.grant.private = false ∧ a.grant.scope = n ∧ GrantsAny p c a.grant

theorem direct_site {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str) {n} (hn : Canonical n) :
    Tests (policy.expand.Policy.direct_visibility p c who n) (DirectSite p c who n) := by
  refine any_member (policy.expand.Policy.direct_visibility_loop.body p.roles p.bindings p.memberships
    p.boundaries p.visible_parents p.ceilings p.as_written_types c who n) _ p.bindings.val rfl ?_
  intro a mem rest
  obtain ⟨b,perm,yes⟩ := owns_scope a.grant true
  obtain ⟨v,call,eq⟩ := same_name (valid.assignments a mem) hn
  obtain ⟨w,some,any⟩ := grants_any p c a.grant
  rw [and_iff_right rfl] at yes
  cases recipient : a.recipient with
  | Group _ => simp [policy.expand.Policy.direct_visibility_loop.body,recipient]
  | Subject id =>
    by_cases matchesId : id = who <;> cases b <;> cases v <;> cases w <;> cases mark : a.grant.private <;>
      simp [policy.expand.Policy.direct_visibility_loop.body,recipient,Lookup.equal,matchesId,perm,← yes,call,← eq,mark,
        some,← any]

def DeclaredVisible (p : Policy) (who : Str) (n : name.Name) :=
  ∃ e ∈ p.visible_parents.val, e.subject = who ∧ e.scope = n

theorem declared_visible {p} (valid : ScopeNames p) (who : Str) {n} (hn : Canonical n) :
    Tests (policy.expand.Policy.declared_visible p who n) (DeclaredVisible p who n) := by
  refine any_member (policy.expand.Policy.declared_visible_loop.body who n) _ p.visible_parents.val rfl ?_
  intro e mem rest
  obtain ⟨b,call,eq⟩ := same_name (valid.parents e mem) hn
  by_cases matchId : e.subject = who <;> cases b <;>
    simp [policy.expand.Policy.declared_visible_loop.body,Lookup.equal,matchId,call,← eq]

def ExactResource (c : descriptor.Catalog) (n : name.Name) :=
  ∃ r ∈ c.resources.val, ∃ p ∈ r.patterns.val, Binds p n

theorem exact_resource (c : descriptor.Catalog) (n : name.Name) :
    Tests (policy.expand.Policy.resource_matches_exact c n) (ExactResource c n) := by
  refine Scan.any (policy.expand.Policy.resource_matches_exact_loop.body n)
    (fun r => ∃ p ∈ r.patterns.val, Binds p n) rfl ?_ c.resources.val
  exact fun r _ => Tests.step (in_domain r.patterns n)

theorem local_parent (c : descriptor.Catalog) (n : name.Name) :
    Tests (policy.expand.Policy.local_parent c n) (¬ (IsResource c n ∧ ExactResource c n)) := by
  obtain ⟨r,call,resource⟩ := catalog_is_resource c n
  obtain ⟨x,check,exactly⟩ := exact_resource c n
  by_cases root : n.segments.val = []
  · exact ⟨true,by simp [policy.expand.Policy.local_parent,nameIsRoot,root],by simp [IsResource,root]⟩
  cases r <;> cases x <;>
    simp [Tests,policy.expand.Policy.local_parent,nameIsRoot,root,call,check,← resource,← exactly]

theorem parent_unique {n a b} (h : Parent n a) (k : Parent n b) : a = b :=
  (NameBytes.components_equal h.1 k.1).mp (h.2.trans k.2.symm)

theorem visible_step {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    {n} (hn : Canonical n) {xs} (seen : Known xs) :
    Tests (policy.expand.Policy.visible_step p c who n xs) (Reveals p c who (· ∈ xs.val) n) := by
  obtain ⟨a,direct,site⟩ := direct_site valid c who hn
  obtain ⟨b,decl,declared⟩ := declared_visible valid who hn
  unfold Tests policy.expand.Policy.visible_step
  rw [direct,bind_ok]
  change ∃ value, _ = Result.ok value ∧ (value = true ↔ DirectSite p c who n ∨
    DeclaredVisible p who n ∨ (IsResource c n ∧ Observes p c who (· ∈ xs.val) n) ∨
      (¬ IsResource c n ∧ IsCollection c n ∧ ∃ m, Parent n m ∧ m ∈ xs.val))
  rw [← site,← declared]
  cases a
  case true => exact ⟨true,rfl,by simp⟩
  simp only [Bool.false_eq_true,ite_false,decl,bind_ok,false_or]
  cases b
  case true => exact ⟨true,rfl,by simp⟩
  obtain ⟨r,call,res⟩ := catalog_is_resource c n
  obtain ⟨l,loc,parent⟩ := local_parent c n
  by_cases root : n.segments.val = []
  · have absent : ¬ IsResource c n := fun h => h.1 root
    have yes := parent.mpr (fun h => absent h.1)
    exact ⟨false,by simp [nameIsRoot,root,loc,yes],by simp [absent,IsCollection,root]⟩
  simp only [Bool.false_eq_true,ite_false,false_or,nameIsRoot,root,decide_false,bind_ok,call,← res]
  cases r with
  | true =>
    have can := observes valid c who hn seen
    cases l with
    | false =>
      simp only [Bool.false_eq_true,ite_false,ite_true,loc,bind_ok,true_and,not_true_eq_false,false_and,or_false]
      exact can
    | true =>
      have hidden : ¬ Observes p c who (· ∈ xs.val) n := by
        rintro ⟨x,mem,bound,_⟩
        exact parent.mp rfl ⟨res.mp rfl,x,mem,bound⟩
      exact ⟨false,by simp [loc],by simp [hidden]⟩
  | false =>
    obtain ⟨coll,test,meaning⟩ := is_collection c n
    obtain ⟨up,run,v,parts⟩ := NameBytes.parent_closed hn
    have unique (m) : Parent n m ↔ m = up :=
      ⟨fun h => parent_unique h ⟨v,parts⟩,fun e => e.symm ▸ ⟨v,parts⟩⟩
    obtain ⟨member,stored,found⟩ := contains_name seen v
    cases coll <;> cases member <;> simp [unique,run,test,← meaning,stored,← found]

#print axioms visible_step
end AuthzProof.Grants
