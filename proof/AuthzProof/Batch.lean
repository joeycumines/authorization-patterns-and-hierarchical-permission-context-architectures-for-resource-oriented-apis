module
public import AuthzProof.BatchFinish

/-! Empty batches use the hypothetical blank item to decide what can
    be disclosed. For a nonempty batch the same parent denial is held
    until all earlier operation-level checks have completed. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants BatchSetup

/-- A request without items is malformed, but a resource that it names and that is not there is reported first. In a partial batch the
    parent belongs to the items, of which there are none. -/
def EmptyBatch (b : BatchSetup) : Pending → Prop :=
  let base := b.frame b.start
  match b.plan.blank with
  | none => (· = b.deferred base)
  | some blank => Pick (ReportsUnbindable b.region blank b.authority.rules.val (Boundaries b.server))
      (fun q => ∃ r, RequestsByOperation b.server.store.catalog b.method b.plan {base with invalid := true, unbound := true} r ∧
        Pick (r.partial = true) (· = r) (RequestsParent r b.server.store.catalog b.plan b.denial) q) (· = b.deferred base)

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
  operation : ∀ x ∈ plan.operation.val, CheckInput x
  parent : ∀ x, plan.parent = some x → CheckInput x
  checks : ∀ it ∈ plan.items.val, ∀ x ∈ it.checks.val, CheckInput x
  named : ∀ it ∈ plan.items.val, ∀ n, it.address = some (.Concrete n) → Canonical n
  size : KeyFits m
  rules : a.rules.val.length ≤ Storage.userEnd
  space : cost + Work plan ≤ TaskMax

theorem BatchInputs.ready {p a m plan cost} (h : BatchInputs p a m plan cost)
    (s : server.Server) {key} (primary : Primary m key) (denial region mode) (ne : plan.items.val ≠ []) :
    ReadyForItems ⟨p,s,a,m,plan,key,denial,region,mode⟩ cost :=
  ⟨h.base,List.length_pos_iff.mpr ne,h.operation,h.checks,h.named,primary,h.size,h.rules,h.space⟩

/-- A batch without items has no slots, so only checks and rows can be in its queue. -/
theorem Slotted.bare {a v p} (h : Slotted a 0 v p) (small : v ≤ TaskMax) (checks : ChecksOnly p.tasks) : Framed p :=
  ⟨⟨h.order.trans h.statuses.symm,.inl (List.length_eq_zero_iff.mp h.statuses),by
      rw [h.statuses]; exact fun t mem => (h.queue.all t mem).valid⟩,fun _ => checks,by
    have := h.queue.size; have := h.alerts; have := call_room; omega,h.parents⟩

theorem EmptyBatch.slotted {b : BatchSetup} {cost q} (h : EmptyBatch b q) (base : BeforeEffects b.authority cost b.initial) :
    Slotted b.authority 0 (cost + (b.plan.operation.val.length+2)) q ∧ ChecksOnly q.tasks := by
  have start : Slotted b.authority 0 cost (b.frame b.start) :=
    ⟨base.queue,List.length_eq_zero_iff.mpr base.statuses,List.length_eq_zero_iff.mpr base.order,
      List.length_eq_zero_iff.mpr base.effects,base.alerts,base.parents,base.opened⟩
  have stops : Slotted b.authority 0 (cost + (b.plan.operation.val.length+2)) (b.deferred (b.frame b.start)) ∧
      ChecksOnly (b.deferred (b.frame b.start)).tasks :=
    ⟨{ start.more (Nat.le_add_right _ _) with },base.outer⟩
  unfold EmptyBatch at h
  cases blank : b.plan.blank <;> rw [blank] at h <;> dsimp only at h
  · subst h; exact stops
  rcases h with ⟨_,r,operation,h⟩ | ⟨_,rfl⟩
  · have told : Slotted b.authority 0 cost {b.frame b.start with invalid := true, unbound := true} := { start with }
    have first := told.held (operation.keeps told.queue).held
    have checks : ChecksOnly r.tasks := operation.checks_only base.outer
    rcases h with ⟨_,rfl⟩ | ⟨_,h⟩
    · exact ⟨first.more (Nat.le_succ _),checks⟩
    · exact ⟨first.held (h.keeps first.queue).held,h.checks_only checks⟩
  · exact stops

theorem Batch.framed {p s a m plan q cost} (h : Batch p s a m plan q)
    (inputs : BatchInputs p a m plan cost) : Framed q := by
  obtain ⟨key,primary,diag,_,mode,_,region,_,h⟩ := h
  rcases h with ⟨_,empty⟩ | ⟨ne,done⟩
  · obtain ⟨slotted,checks⟩ := empty.slotted inputs.base
    exact slotted.bare (by have := inputs.space; unfold Work RowWork at this; dsimp only; omega) checks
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
      refine known (boundaries_for s) (known run (pick_iff meaning (fun _ => ?_) (fun _ => ret rfl)))
      let b : BatchSetup := ⟨p,s,a,m,plan,key,diag,region,mode⟩
      have cap := h.space; have := call_room
      unfold Work RowWork at cap
      have told : Slotted a 0 cost {b.frame b.start with invalid := true, unbound := true} :=
        ⟨h.base.queue,List.length_eq_zero_iff.mpr h.base.statuses,List.length_eq_zero_iff.mpr h.base.order,
          List.length_eq_zero_iff.mpr h.base.effects,h.base.alerts,h.base.parents,h.base.opened⟩
      refine bind_fact (request_by_operation s.store.catalog m plan h.size h.operation told.queue told.opened (by omega))
        (fun r asked => ?_)
      have first := told.held (asked.keeps told.queue).held
      exact pick (fun _ => ret rfl) (fun _ => request_parent s plan diag first.queue (by omega) first.opened)
  refine known (operation_fallback _) ?_
  obtain ⟨_,q,run,rfl,spec⟩ := (screened (h.ready s chosen diag region mode ne)).1
  refine known run ?_
  exact ⟨q,q,rfl,rfl,spec⟩

#print axioms batch
#print axioms Batch.framed
end AuthzProof.Enforcement
