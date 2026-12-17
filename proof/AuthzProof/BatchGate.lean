module
public import AuthzProof.Denial
public import AuthzProof.ServerScans

/-! Exact outcome of the outer batch gate loop under total denial, preview
    and credential checks. The gate returns `Ok ()` exactly when every
    operation check is bound, permitted and statically allowed; otherwise it
    stops at the first failing check with the corresponding denial status. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.BatchGate
open AuthzProof
open AuthzProof.ServerHelpers

def GatePass (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (check : request.Check) : Prop :=
  check.address ≠ .Unbound ∧
    policy.Ceiling.permits caller.credential check.permission = .ok true ∧
    server.method_check_preview method check rules errors = .ok .Allowed

private theorem gate_step (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (x : request.Check) (xs : List request.Check)
    (hden : ∃ st, server.check_denial domain x = .ok st)
    (hbatch : ∃ st, server.batch_denial domain plan key = .ok st)
    (hprev : ∃ p, server.method_check_preview method x rules errors = .ok p) :
    (GatePass method caller rules errors x ∧
      server.batch_outer_gate_loop.body method plan.operation plan.items plan.parent
        plan.partial plan.allow_missing plan.validate_only plan.invalid caller rules
        errors domain key ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) ∨
    (¬ GatePass method caller rules errors x ∧ ∃ st,
      server.batch_outer_gate_loop.body method plan.operation plan.items plan.parent
        plan.partial plan.allow_missing plan.validate_only plan.invalid caller rules
        errors domain key ⟨x :: xs⟩ = .ok (.done (.Err st))) := by
  rcases x with ⟨permission, target, supplied, address⟩
  cases address with
  | Unbound =>
    obtain ⟨st, hst⟩ := hden
    right
    refine ⟨?_, ⟨st, ?_⟩⟩
    · intro h; exact h.1 rfl
    · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons, hst]
  | Concrete value =>
    obtain ⟨st, hst⟩ := hden
    obtain ⟨bp, hbp⟩ := permits_total caller.credential
      { key := permission.key, resource_type := permission.resource_type,
        operation := permission.operation, «class» := permission.class,
        explicit_only := permission.explicit_only }
    obtain ⟨p, hp⟩ := hprev
    cases bp with
    | false =>
      right
      refine ⟨?_, ⟨st, ?_⟩⟩
      · intro h
        have hT := h.2.1
        rw [hbp] at hT
        cases hT
      · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
          hst, hbp]
    | true =>
      cases p with
      | Allowed =>
        left
        refine ⟨⟨?_, hbp, hp⟩, ?_⟩
        · intro h; cases h
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp]
      | Refuse =>
        right
        refine ⟨?_, ⟨st, ?_⟩⟩
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hst]
      | Pending =>
        obtain ⟨bst, hbst⟩ := hbatch
        right
        refine ⟨?_, ⟨bst, ?_⟩⟩
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hbst]
  | Wildcard pattern =>
    obtain ⟨st, hst⟩ := hden
    obtain ⟨bp, hbp⟩ := permits_total caller.credential
      { key := permission.key, resource_type := permission.resource_type,
        operation := permission.operation, «class» := permission.class,
        explicit_only := permission.explicit_only }
    obtain ⟨p, hp⟩ := hprev
    cases bp with
    | false =>
      right
      refine ⟨?_, ⟨st, ?_⟩⟩
      · intro h; have hT := h.2.1; rw [hbp] at hT; cases hT
      · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
          hst, hbp]
    | true =>
      cases p with
      | Allowed =>
        left
        refine ⟨⟨?_, hbp, hp⟩, ?_⟩
        · intro h; cases h
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp]
      | Refuse =>
        right
        refine ⟨?_, ⟨st, ?_⟩⟩
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hst]
      | Pending =>
        obtain ⟨bst, hbst⟩ := hbatch
        right
        refine ⟨?_, ⟨bst, ?_⟩⟩
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hbst]

private theorem gate_loop_aux (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hbatch : ∃ st, server.batch_denial domain plan key = .ok st) :
    ∀ rest : List request.Check,
      (∀ c ∈ rest, ∃ st, server.check_denial domain c = .ok st) →
      (∀ c ∈ rest, ∃ p, server.method_check_preview method c rules errors = .ok p) →
      ∃ n r, n ≤ rest.length + 1 ∧
        Runs (fun iter =>
          server.batch_outer_gate_loop.body method plan.operation plan.items plan.parent
            plan.partial plan.allow_missing plan.validate_only plan.invalid caller rules
            errors domain key iter) ⟨rest⟩ n (.ok r) ∧
        ((r = .Ok () ∧ ∀ c ∈ rest, GatePass method caller rules errors c) ∨
         (∃ st, r = .Err st ∧
           ∃ c ∈ rest, ¬ GatePass method caller rules errors c)) := by
  intro rest
  induction rest with
  | nil =>
    intro hden hprev
    refine ⟨1, .Ok (), Nat.le_refl _, .done ?_, Or.inl ⟨rfl, by simp⟩⟩
    simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_nil]
  | cons x xs ih =>
    intro hden hprev
    have hdenTail : ∀ c ∈ xs, ∃ st, server.check_denial domain c = .ok st :=
      fun c hc => hden c (List.mem_cons_of_mem x hc)
    have hprevTail : ∀ c ∈ xs, ∃ p,
        server.method_check_preview method c rules errors = .ok p :=
      fun c hc => hprev c (List.mem_cons_of_mem x hc)
    obtain ⟨stX, hstX⟩ := hden x List.mem_cons_self
    obtain ⟨pX, hpX⟩ := hprev x List.mem_cons_self
    rcases gate_step method plan caller rules errors domain key x xs
      ⟨stX, hstX⟩ hbatch ⟨pX, hpX⟩ with ⟨hpass, hstep⟩ | ⟨hfail, stY, hstep⟩
    · obtain ⟨n, r, bound, run, hres⟩ := ih hdenTail hprevTail
      refine ⟨n + 1, r, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      rcases hres with ⟨rOk, allTail⟩ | ⟨st, rErr, c, hc, hnot⟩
      · left
        refine ⟨rOk, ?_⟩
        intro c hc
        cases List.mem_cons.mp hc with
        | inl hcx => rw [hcx]; exact hpass
        | inr hct => exact allTail c hct
      · right
        exact ⟨st, rErr, c, List.mem_cons_of_mem _ hc, hnot⟩
    · refine ⟨1, .Err stY, Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_⟩
      exact Or.inr ⟨stY, rfl, x, List.mem_cons_self, hfail⟩

theorem batch_outer_gate_exact (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hden : ∀ c ∈ plan.operation.val, ∃ st, server.check_denial domain c = .ok st)
    (hbatch : ∃ st, server.batch_denial domain plan key = .ok st)
    (hprev : ∀ c ∈ plan.operation.val, ∃ p,
      server.method_check_preview method c rules errors = .ok p) :
    ∃ result, server.batch_outer_gate method plan caller rules errors domain key =
        .ok result ∧
      ((result = .Ok () ∧
          ∀ c ∈ plan.operation.val, GatePass method caller rules errors c) ∨
       (∃ st, result = .Err st ∧
          ∃ c ∈ plan.operation.val,
            ¬ GatePass method caller rules errors c)) := by
  obtain ⟨n, r, bound, run, hres⟩ :=
    gate_loop_aux method plan caller rules errors domain key hbatch
      plan.operation.val hden hprev
  have loopEq : server.batch_outer_gate_loop ⟨plan.operation.val⟩ method
      plan.operation plan.items plan.parent plan.partial plan.allow_missing
      plan.validate_only plan.invalid caller rules errors domain key = .ok r := by
    unfold server.batch_outer_gate_loop loop
    exact run.iterate_eq bound
  refine ⟨r, ?_, hres⟩
  simp only [server.batch_outer_gate, alloc.vec.Vec.deref_eq,
    core.slice.iter.iter_eq_ok, bind_ok, loopEq]

end AuthzProof.BatchGate
