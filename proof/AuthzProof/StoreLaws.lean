module
public import AuthzProof.StorePrivacy

/-! Store transaction entry points beyond replace (§§3.5–3.7): construction,
    whole-document replacement, revision increments and rejected-write state
    preservation. Reductions exercise the generated public entry points on
    concrete policies and inspect the full result and next state. -/
@[expose] public section
open Aeneas.Bounded authz policy.document AuthzProof.StorePrivacy
namespace AuthzProof.StoreLaws

theorem new_ok (c : descriptor.Catalog) (p : Policy) (mode : context.Projection)
    (h : policy.expand.validate c p (StorePrivacy.direct mode) = .ok (.Ok ())) :
    store.Store.new c p mode =
      .ok (.Ok ⟨c, p, ⟨0, by decide⟩, mode⟩) := by
  rw [store.Store.new,StorePrivacy.mode,bind_ok]
  simp [h, core.result.Result.Insts.CoreOpsTry.branch]

theorem new_error (c : descriptor.Catalog) (p : Policy) (mode : context.Projection)
    (e : policy.expand.PolicyError)
    (h : policy.expand.validate c p (StorePrivacy.direct mode) = .ok (.Err e)) :
    store.Store.new c p mode = .ok (.Err e) := by
  rw [store.Store.new,StorePrivacy.mode,bind_ok]
  simp [h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

abbrev Report := core.result.Result Std.U64 policy.expand.PolicyError

/-- An atomic publication either retains the entire previous deployment or
    installs the complete proposed policy without changing the catalog. -/
inductive Publication (s : store.Store) (p : Policy) : Report × store.Store → Prop
  | rejected (e) : Publication s p (.Err e,s)
  | published (n : Std.U64) (successor : n.val = s.revision.val + 1) :
      Publication s p (.Ok n,{s with policy := p, revision := n})

theorem atomic (s : store.Store) (p : Policy) {out} (run : store.Store.replace s p = .ok out) :
    Publication s p out := by
  rw [store.Store.replace,mode,bind_ok] at run
  cases v : policy.expand.validate s.catalog p (direct s.projection) with
  | fail | exhausted => rw [v] at run; cases run
  | ok r =>
    rw [v] at run
    cases r with
    | Err error => cases run; exact .rejected _
    | Ok u =>
      cases u
      by_cases full : s.revision = core.num.U64.MAX
      · simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,full,ite_true,Result.ok.injEq] at run
        subst out; exact .rejected _
      have lt : s.revision.val < 18446744073709551615 := by
        have limit : s.revision.val < 18446744073709551616 := s.revision.bound
        have diff : s.revision.val ≠ 18446744073709551615 := fun h => full (UScalar.val_inj h)
        omega
      obtain ⟨n,step,success⟩ := replace_increments_revision s p v lt
      rw [store.Store.replace,mode,bind_ok,v] at success
      rw [success] at run
      cases run
      exact .published n step

def Covered (handlers : server.Handlers) (a : Assignment) : Prop :=
  ∀ id, a.grant.predicate = some id → id ∈ handlers.predicates.val

open scoped Classical in
private theorem predicate_scan (s : server.Server) (xs : List Assignment) :
    server.Server.check_predicates_loop ⟨xs⟩ s =
      if ∀ a ∈ xs, Covered s.handlers a then .ok (.Ok ()) else .ok (.Err .MissingHandler) := by
  induction xs with
  | nil => rw [ite_eq_left (by simp)]; rfl
  | cons a xs ih =>
    change iterate (server.Server.check_predicates_loop.body s) (xs.length+1+1) ⟨a::xs⟩ = _
    rw [iterate]
    change iterate (server.Server.check_predicates_loop.body s) (xs.length+1) ⟨xs⟩ = _ at ih
    simp only [server.Server.check_predicates_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
      bind_ok,alloc.vec.Vec.deref_eq,List.forall_mem_cons]
    cases pred : a.grant.predicate with
    | none =>
      have ok : Covered s.handlers a := by simp [Covered,pred]
      simp only [ok,true_and]
      exact ih
    | some id =>
      simp only [containsString,bind_ok]
      by_cases present : id ∈ s.handlers.predicates.val
      · have ok : Covered s.handlers a := by simp [Covered,pred,present]
        simp only [ok,true_and,decide_eq_true present,ite_true]
        exact ih
      · have bad : ¬ Covered s.handlers a := fun ok => present (ok id pred)
        simp [bad,present]

open scoped Classical in
theorem predicates (s : server.Server) (p : Policy) :
    server.Server.check_predicates s p =
      if ∀ a ∈ p.bindings.val, Covered s.handlers a then .ok (.Ok ()) else .ok (.Err .MissingHandler) :=
  predicate_scan s p.bindings.val

theorem missing_handler_preserves_server (s : server.Server) (p : Policy)
    (missing : ∃ a ∈ p.bindings.val, ¬ Covered s.handlers a) :
    server.Server.replace_policy s p = .ok (.Err .MissingHandler,s) := by
  obtain ⟨a,mem,h⟩ := missing
  rw [server.Server.replace_policy,predicates,ite_eq_right (fun all => h (all a mem))]
  rfl

theorem covered_publication (s : server.Server) (p : Policy)
    (all : ∀ a ∈ p.bindings.val, Covered s.handlers a) :
    server.Server.replace_policy s p = (do
      let (report,store) ← store.Store.replace s.store p
      .ok (report, { s with store })) := by
  rw [server.Server.replace_policy,predicates,ite_eq_left all]
  rfl

/-- Induction over every sequence of successful and rejected publications. -/
inductive History : store.Store → List (Policy × Report) → store.Store → Prop
  | initial : History s [] s
  | extend : History s xs t → store.Store.replace t p = .ok (report,u) →
      History s (xs ++ [(p,report)]) u

theorem History.invariants {s xs t} (steps : History s xs t) :
    t.catalog = s.catalog ∧ t.projection = s.projection ∧
    t.revision.val = s.revision.val +
      (xs.filter fun action => match action.2 with | .Ok _ => true | .Err _ => false).length := by
  induction steps with
  | initial => simp
  | extend _ run ih =>
    have step := atomic _ _ run
    cases step with
    | rejected => simpa using ih
    | published n succ =>
      simp [ih.1,ih.2.1,succ,ih.2.2,Nat.add_assoc]

#print axioms atomic
#print axioms missing_handler_preserves_server
#print axioms History.invariants
end AuthzProof.StoreLaws
