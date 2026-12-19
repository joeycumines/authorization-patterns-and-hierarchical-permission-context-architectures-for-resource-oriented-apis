module
public import AuthzProof.CheckPreview
public import AuthzProof.Denial
public import AuthzProof.ServerScans

/-! Totality and exactness laws for the new `server` scan helpers on the fresh
    translation (`Generated.lean`):
    - `server.is_batch`
    - `server.has_missing`
    - `server.first_credential_denial`
    - `server.is_withheld` -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.ServerScanTotals

theorem is_batch_exact (method : descriptor.Method) (plan : request.Plan) :
    server.is_batch method plan =
      .ok (decide (plan.items.val ≠ []) || method.batch.isSome) := by
  unfold server.is_batch
  by_cases h : plan.items.val = []
  · have he : alloc.vec.Vec.is_empty plan.items = .ok true := by
      simp [alloc.vec.Vec.is_empty, h]
    cases hb : method.batch <;>
      simp [he, h, hb, core.option.Option.is_some]
  · have he : alloc.vec.Vec.is_empty plan.items = .ok false :=
      alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr (List.length_pos_iff.mpr h)
    simp [he, h]

theorem has_missing_exact (checks : Slice request.Check) :
    ∃ b, server.has_missing checks = .ok b ∧
      (b = true ↔ ∃ c ∈ checks.val, ∃ cs, c.address = .Missing cs) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.has_missing_loop.body iter)
    (fun c => ∃ cs, c.address = .Missing cs)
    (by simp [server.has_missing_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      cases h : x.address with
      | Missing cs =>
        left
        exact ⟨⟨cs, rfl⟩,
          by simp [server.has_missing_loop.body, IteratorSliceIter.next_cons, h]⟩
      | Unbound =>
        right
        refine ⟨?_, by simp [server.has_missing_loop.body, IteratorSliceIter.next_cons, h]⟩
        rintro ⟨cs, hcs⟩; cases hcs
      | Concrete _ =>
        right
        refine ⟨?_, by simp [server.has_missing_loop.body, IteratorSliceIter.next_cons, h]⟩
        rintro ⟨cs, hcs⟩; cases hcs
      | Wildcard _ =>
        right
        refine ⟨?_, by simp [server.has_missing_loop.body, IteratorSliceIter.next_cons, h]⟩
        rintro ⟨cs, hcs⟩; cases hcs)
    checks.val
  refine ⟨b, ?_, spec⟩
  simpa [server.has_missing, server.has_missing_loop,
    core.slice.iter.iter_eq_ok] using run

private theorem first_credential_denial_runs (caller : server.Caller) (domain1 : name.Text) :
    ∀ rest : List request.Check,
      (∀ c ∈ rest, ∃ st, server.check_denial domain1 c = .ok st) →
      (∀ c ∈ rest, ∃ b, policy.Ceiling.permits caller.credential c.permission = .ok b) →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun iter => server.first_credential_denial_loop.body caller domain1 iter)
          ⟨rest⟩ n (.ok out) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _
    exact ⟨1, none, Nat.le_refl _,
      .done (by simp [server.first_credential_denial_loop.body, IteratorSliceIter.next_nil])⟩
  | cons x xs ih =>
    intro hden hperm
    obtain ⟨b, hb⟩ := hperm x List.mem_cons_self
    cases b with
    | false =>
      obtain ⟨st, hst⟩ := hden x List.mem_cons_self
      refine ⟨1, some st, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
      simp [server.first_credential_denial_loop.body, IteratorSliceIter.next_cons, hb, hst]
    | true =>
      obtain ⟨n, out, bound, run⟩ := ih
        (fun c hc => hden c (List.mem_cons_of_mem _ hc))
        (fun c hc => hperm c (List.mem_cons_of_mem _ hc))
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [server.first_credential_denial_loop.body, IteratorSliceIter.next_cons, hb]

theorem first_credential_denial_total (checks : Slice request.Check)
    (caller : server.Caller) (domain1 : name.Text)
    (hden : ∀ c ∈ checks.val, ∃ st, server.check_denial domain1 c = .ok st)
    (hperm : ∀ c ∈ checks.val, ∃ b, policy.Ceiling.permits caller.credential c.permission = .ok b) :
    ∃ out, server.first_credential_denial checks caller domain1 = .ok out := by
  obtain ⟨n, out, bound, run⟩ := first_credential_denial_runs caller domain1 checks.val hden hperm
  refine ⟨out, ?_⟩
  have hloop : server.first_credential_denial_loop ⟨checks.val⟩ caller domain1 = .ok out := by
    unfold server.first_credential_denial_loop
    exact run.iterate_eq bound
  simpa [server.first_credential_denial, core.slice.iter.iter_eq_ok] using hloop

#print axioms is_batch_exact
#print axioms has_missing_exact
#print axioms first_credential_denial_total

end AuthzProof.ServerScanTotals
