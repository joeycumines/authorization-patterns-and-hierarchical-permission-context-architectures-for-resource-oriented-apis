module
public import AuthzProof.BatchFinish

/-! Empty batches use the hypothetical blank item to decide what can
    be disclosed. For a nonempty batch the same parent denial is held
    until all earlier operation-level checks have completed. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants BatchSetup

def EmptyBatch (b : BatchSetup) : Pending → Prop :=
  let base := b.frame b.start
  match b.plan.blank with
  | none => (· = b.deferred base)
  | some blank => Pick (ReportsUnbindable b.region blank b.authority.rules.val (Boundaries b.server))
      (· = {base with invalid := true}) (· = b.deferred base)

def Batch (p : Pending) (s : server.Server) (a : server.Authority)
    (m : descriptor.Method) (plan : request.Plan) (q : Pending) :=
  ∃ key, Primary m key ∧
  ∃ denial, Denial.Issued p.domain key (Denial.BatchName plan) denial ∧
  ∃ mode : Bool, (mode = true ↔ IsPartial m plan) ∧
  ∃ region, BatchRegion m plan region ∧
    let b : BatchSetup := ⟨p,s,a,m,plan,key,denial,region,mode⟩
    Pick (plan.items.val = []) (EmptyBatch b) b.NonemptyBatch q

structure BatchInputs (p : Pending) (a : server.Authority)
    (m : descriptor.Method) (plan : request.Plan) (cost : Nat) : Prop where
  base : BeforeEffects a cost p
  parent : ∀ x, plan.parent = some x → CheckInput x
  checks : ∀ it ∈ plan.items.val, ∀ x ∈ it.checks.val, CheckInput x
  named : ∀ it ∈ plan.items.val, ∀ n, it.address = some (.Concrete n) → Canonical n
  size : KeyFits m
  rules : a.rules.val.length ≤ Storage.userEnd
  space : cost + Work plan ≤ TaskMax

theorem BatchInputs.ready {p a m plan cost} (h : BatchInputs p a m plan cost)
    (s : server.Server) {key} (primary : Primary m key) (denial region mode) (ne : plan.items.val ≠ []) :
    ReadyForItems ⟨p,s,a,m,plan,key,denial,region,mode⟩ cost :=
  ⟨h.base,List.length_pos_iff.mpr ne,h.checks,h.named,primary,h.size,h.rules,h.space⟩

theorem Batch.framed {p s a m plan q cost} (h : Batch p s a m plan q)
    (inputs : BatchInputs p a m plan cost) : Framed q := by
  obtain ⟨key,primary,diag,_,mode,_,region,_,h⟩ := h
  rcases h with ⟨_,empty⟩ | ⟨ne,done⟩
  · unfold EmptyBatch at empty
    dsimp only at empty
    have base := inputs.base
    cases blank : plan.blank <;> rw [blank] at empty <;> dsimp only at empty
    all_goals first | subst q | rcases empty with ⟨_,rfl⟩ | ⟨_,rfl⟩
    all_goals
      refine ⟨⟨?_,.inl base.statuses,?_⟩,fun _ => base.outer,base.fits (by have := inputs.space;omega),base.parents⟩
      · exact (List.length_eq_zero_iff.mpr base.order).trans (List.length_eq_zero_iff.mpr base.statuses).symm
      exact fun t mem => ((base.queue.all t mem).more (Nat.zero_le _) (Nat.le_refl _)).valid
  exact (screened (inputs.ready s primary diag region mode ne)).2 q done

set_option maxHeartbeats 1000000 in
theorem batch {p a m plan cost} (s : server.Server) (h : BatchInputs p a m plan cost) :
    Gives Eq (Pending.schedule_batch p s a m plan) (Batch p s a m plan) := by
  unfold Pending.schedule_batch Batch
  refine bind_fact (primary m) (fun key chosen => ?_)
  refine bind_fact (batch_denial _ _ _ (h.size _ chosen) h.parent) (fun diag _ => ?_)
  refine known (Handler.statusClone _) ?_
  refine bind_fact (test_result (is_partial m plan)) (fun mode _ => ?_)
  open_join resume
  suffices rest : Gives Eq (resume (BatchSetup.failure ⟨p,s,a,m,plan,key,diag,none,mode⟩)) _ by
    cases h : m.batch <;> simpa only [BatchSetup.failure,h,textClone,bind_ok] using rest
  refine bind_fact (batch_region m plan) (fun region _ => ?_)
  refine known (empty _) (pick_iff decide_eq_true_iff (fun _ => ?_) (fun ne => ?_))
  · unfold EmptyBatch
    dsimp only
    cases plan.blank with
    | none => exact ret rfl
    | some blank =>
      obtain ⟨_,run,meaning⟩ := may_report_unbindable region blank a.rules (Boundaries s)
      exact known (boundaries_for s) (known run (pick_iff meaning (fun _ => ret rfl) (fun _ => ret rfl)))
  obtain ⟨_,q,run,rfl,spec⟩ := (screened (h.ready s chosen diag region mode ne)).1
  refine known run ?_
  exact ⟨q,q,rfl,rfl,spec⟩

#print axioms batch
#print axioms Batch.framed
end AuthzProof.Enforcement
