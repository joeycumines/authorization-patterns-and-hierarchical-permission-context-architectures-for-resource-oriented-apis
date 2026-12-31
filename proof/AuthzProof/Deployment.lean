module
public import AuthzProof.StoreLaws
public import AuthzProof.Scan

/-! Handler coverage is a registration condition. It is checked for all
methods of the combined catalog, not just the first service or the calls
this subject might make. Predicate coverage is repeated on every edit. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Deployment

def Resolves (req : descriptor.Requirement) : Prop :=
  (∃ path, req.binding.target = .Resource path) ∧ req.binding.wildcard_variables.val ≠ []

def Wildcard (m : descriptor.Method) : Prop :=
  ∃ req ∈ m.requirements.val, Resolves req

theorem wildcard_get (m : descriptor.Method) :
    ∃ b, server.wildcard_get m = .ok b ∧ (b = true ↔ Wildcard m) := by
  refine Scan.any server.wildcard_get_loop.body Resolves rfl ?_ m.requirements.val
  intro x xs
  obtain ⟨_,⟨t,_,_,v⟩,_⟩ := x
  cases t <;> cases h : v.val <;>
    simp [Resolves,server.wildcard_get_loop.body,alloc.vec.Vec.is_empty,h]

def Handles (h : server.Handlers) (m : descriptor.Method) : Prop :=
  (match m.disposition with
    | .HandlerPolicy id => id ∈ h.policies.val
    | .Undeclared => m.rpc ∈ h.deployment.val
    | _ => True) ∧
  (m.item_filter ≠ none → m.rpc ∈ h.item_filters.val) ∧
  (∀ batch, m.batch = some batch → batch.partial ≠ .Never → m.rpc ∈ h.partial_batches.val) ∧
  (Wildcard m → m.rpc ∈ h.wildcard_gets.val)

def Ready (s : store.Store) (h : server.Handlers) : Prop :=
  (∀ m ∈ s.catalog.methods.val, Handles h m) ∧
  ∀ a ∈ s.policy.bindings.val, StoreLaws.Covered h a

open scoped Classical

private theorem resolve (m : descriptor.Method) :
    server.wildcard_get m = .ok (decide (Wildcard m)) := by
  obtain ⟨b,e,h⟩ := wildcard_get m
  cases b <;> simp_all

set_option maxHeartbeats 3000000 in
private theorem deployment_step (h : server.Handlers) (m : descriptor.Method) (ms : List descriptor.Method) :
    server.Server.deployable_loop.body h ⟨m::ms⟩ =
      if Handles h m then .ok (.cont ⟨ms⟩) else .ok (.done (.Err .MissingHandler)) := by
  obtain ⟨rpc,input,d,e,reqs,addr,b,filter,stream,w⟩ := m
  cases b
  case' some b => obtain ⟨items,parent,hoisted,mode,child⟩ := b; cases mode
  all_goals
    cases d <;>
      simp only [server.Server.deployable_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        alloc.vec.Vec.deref_eq, containsString, bind_ok, resolve, Wildcard, Handles,
        decide_eq_true_eq,ite_true,Bool.false_eq_true,ite_false]
    all_goals cases filter <;> simp [core.option.Option.is_some] <;> grind

private theorem roster (h : server.Handlers) (ms : List descriptor.Method) :
    server.Server.deployable_loop ⟨ms⟩ h =
      if ∀ m ∈ ms, Handles h m then .ok (.Ok ()) else .ok (.Err .MissingHandler) := by
  induction ms with
  | nil => rw [ite_eq_left (by simp)]; rfl
  | cons m ms ih =>
    change iterate (server.Server.deployable_loop.body h) (ms.length+1+1) ⟨m::ms⟩ = _
    rw [iterate,deployment_step]
    by_cases assigned : Handles h m
    · rw [ite_eq_left assigned]
      simp only [List.forall_mem_cons,assigned,true_and]
      exact ih
    · rw [ite_eq_right assigned,ite_eq_right (fun all => assigned (all m List.mem_cons_self))]

theorem deployable (s : server.Server) :
    server.Server.deployable s =
      if ∀ m ∈ s.store.catalog.methods.val, Handles s.handlers m
      then .ok (.Ok ()) else .ok (.Err .MissingHandler) :=
  roster s.handlers s.store.catalog.methods.val

/-- Errors name the API's service, or no domain if the API has none. -/
def UsualDomain (c : descriptor.Catalog) : Str := c.service.getD (Str.ofBytes [])

theorem usual_domain (c : descriptor.Catalog) : server.usual_domain c = .ok (UsualDomain c) := by
  unfold server.usual_domain UsualDomain
  cases c.service <;> rfl

theorem register (s : store.Store) (h : server.Handlers) (errors : policy.ErrorPolicy) :
    server.Server.register s h errors = (do
      let tag ← server.etag.descriptor_etag s.catalog
      if Ready s h then .ok (.Ok ⟨tag,UsualDomain s.catalog,s,h,errors⟩) else .ok (.Err .MissingHandler)) := by
  rw [server.Server.register,store.Store.impl.catalog,bind_ok]
  cases server.etag.descriptor_etag s.catalog with
  | fail | exhausted => rfl
  | ok tag =>
    rw [bind_ok,bind_ok,usual_domain,bind_ok,deployable]
    by_cases methods : ∀ m ∈ s.catalog.methods.val, Handles h m
    · rw [ite_eq_left methods,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,StoreLaws.predicates]
      by_cases all : ∀ a ∈ s.policy.bindings.val, StoreLaws.Covered h a
      · rw [ite_eq_left all,ite_eq_left (show Ready s h from ⟨methods,all⟩)]; rfl
      · rw [ite_eq_right all,ite_eq_right (show ¬ Ready s h from fun r => all r.2)]; rfl
    · rw [ite_eq_right methods,ite_eq_right (fun all => methods all.1)]
      rfl

/-- A host may name another domain for its errors. Nothing else changes. -/
theorem with_error_domain (s : server.Server) (d : Str) :
    server.Server.with_error_domain s d = .ok {s with domain := d} := rfl

#print axioms deployable
#print axioms register
end AuthzProof.Deployment
