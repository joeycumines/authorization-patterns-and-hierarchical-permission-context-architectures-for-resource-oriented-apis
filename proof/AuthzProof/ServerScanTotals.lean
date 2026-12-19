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

private theorem pending_index_after_runs (method : descriptor.Method)
    (checks : Slice request.Check) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) :
    ∀ (rest : List request.Check) (idx : Std.Usize),
      idx.val + rest.length = checks.val.length →
      checks.val.drop idx.val = rest →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun i => server.pending_index_after_loop.body method checks rules errors i)
          idx n (.ok out) ∧
        (∀ j, out = some j → idx.val ≤ j.val ∧ j.val < checks.val.length) := by
  intro rest
  induction rest with
  | nil =>
    intro idx hfit _
    have hnot : ¬ idx < Slice.len checks := by
      show ¬ idx.val < checks.val.length
      simp at hfit; omega
    exact ⟨1, none, Nat.le_refl _,
      .done (by simp [server.pending_index_after_loop.body, hnot]),
      fun _ h => by cases h⟩
  | cons x xs ih =>
    intro idx hfit hdrop
    have hlt : idx.val < checks.val.length := by simp at hfit; omega
    have hlt' : idx < Slice.len checks := hlt
    rw [List.drop_eq_getElem_cons hlt] at hdrop
    injection hdrop with hget htail
    have hidx : Slice.index_usize checks idx = .ok x := by
      rw [Slice.index_usize_of_lt checks idx hlt, hget]
    obtain ⟨p, hp, _⟩ := CheckPreview.method_check_preview_exact method x rules errors
    cases p with
    | Pending =>
      refine ⟨1, some idx, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.pending_index_after_loop.body, hlt', hidx, hp]
      · intro j hj; cases hj; exact ⟨Nat.le_refl _, hlt⟩
    | Refuse =>
      have hfit1 : idx.val + 1 < UScalarTy.Usize.size := by have := checks.bound; omega
      let next : Std.Usize := ⟨idx.val + 1, hfit1⟩
      have hadd : idx + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt idx _ hfit1
      obtain ⟨n, out, bound, run, hout⟩ := ih next
        (by dsimp [next]; simp at hfit; omega)
        (by dsimp [next]; exact htail)
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [server.pending_index_after_loop.body, hlt', hidx, hp, hadd]
      · intro j hj
        obtain ⟨hge, hlt2⟩ := hout j hj
        exact ⟨by dsimp [next] at hge; omega, hlt2⟩
    | Allowed =>
      have hfit1 : idx.val + 1 < UScalarTy.Usize.size := by have := checks.bound; omega
      let next : Std.Usize := ⟨idx.val + 1, hfit1⟩
      have hadd : idx + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt idx _ hfit1
      obtain ⟨n, out, bound, run, hout⟩ := ih next
        (by dsimp [next]; simp at hfit; omega)
        (by dsimp [next]; exact htail)
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [server.pending_index_after_loop.body, hlt', hidx, hp, hadd]
      · intro j hj
        obtain ⟨hge, hlt2⟩ := hout j hj
        exact ⟨by dsimp [next] at hge; omega, hlt2⟩

theorem pending_index_after_total (method : descriptor.Method)
    (checks : Slice request.Check) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (start : Std.Usize)
    (hstart : start.val ≤ checks.val.length) :
    ∃ out, server.pending_index_after method checks start rules errors = .ok out ∧
      (∀ j, out = some j → start.val ≤ j.val ∧ j.val < checks.val.length) := by
  obtain ⟨n, out, bound, run, hout⟩ := pending_index_after_runs method checks rules errors
    (checks.val.drop start.val) start
    (by rw [List.length_drop]; omega) rfl
  have hsteps : n ≤ LoopBound.steps start := by
    show n ≤ UScalarTy.Usize.size - start.val
    rw [List.length_drop] at bound
    have := checks.bound; omega
  refine ⟨out, ?_, hout⟩
  unfold server.pending_index_after server.pending_index_after_loop
  exact run.iterate_eq hsteps

theorem pending_index_total (method : descriptor.Method)
    (checks : Slice request.Check) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) :
    ∃ out, server.pending_index method checks rules errors = .ok out ∧
      (∀ j, out = some j → j.val < checks.val.length) := by
  obtain ⟨out, hout, hbound⟩ := pending_index_after_total method checks rules errors
    ⟨0, by decide⟩ (Nat.zero_le _)
  refine ⟨out, ?_, fun j hj => (hbound j hj).2⟩
  simpa [server.pending_index] using hout

private theorem first_static_denial_runs (method : descriptor.Method)
    (rules : Slice policy.Rule) (boundaries : Slice store.Boundary)
    (errors : policy.ErrorPolicy) (domain1 : name.Text) :
    ∀ rest : List request.Check,
      (∀ c ∈ rest, ∃ st, server.check_denial domain1 c = .ok st) →
      (∀ c ∈ rest, ∃ b, server.is_withheld method c boundaries = .ok b) →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun iter => server.first_static_denial_loop.body
          method rules boundaries errors domain1 iter) ⟨rest⟩ n (.ok out) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _
    exact ⟨1, none, Nat.le_refl _,
      .done (by simp [server.first_static_denial_loop.body, IteratorSliceIter.next_nil])⟩
  | cons x xs ih =>
    intro hden hwith
    have hdx : ∃ st, server.check_denial domain1 x = .ok st := hden x List.mem_cons_self
    cases haddr : x.address with
    | Unbound =>
      obtain ⟨st, hst⟩ := hdx
      have hupd : ({ x with address := request.Address.Unbound } : request.Check) = x := by
        cases x; simp_all
      refine ⟨1, some st, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
      simp [server.first_static_denial_loop.body, IteratorSliceIter.next_cons, haddr, hupd, hst]
    | Concrete _ | Wildcard _ | Missing _ =>
      have hstep_base : server.first_static_denial_loop.body
          method rules boundaries errors domain1 ⟨x :: xs⟩ = (do
            let b1 ← server.is_withheld method x boundaries
            if b1 then let s ← server.check_denial domain1 x; Result.ok (ControlFlow.done (some s))
            else
              let p ← server.method_check_preview method x rules errors
              match p with
              | policy.Preview.Refuse =>
                let s ← server.check_denial domain1 x; Result.ok (ControlFlow.done (some s))
              | policy.Preview.Pending => Result.ok (ControlFlow.cont ⟨xs⟩)
              | policy.Preview.Allowed => Result.ok (ControlFlow.cont ⟨xs⟩)) := by
        cases x with | mk perm tgt rep sup ind addr =>
        cases addr <;> simp [server.first_static_denial_loop.body, IteratorSliceIter.next_cons] at haddr ⊢ <;> rfl
      obtain ⟨bw, hbw⟩ := hwith x List.mem_cons_self
      cases bw with
      | true =>
        obtain ⟨st, hst⟩ := hdx
        refine ⟨1, some st, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        simp [hstep_base, hbw, hst]
      | false =>
        obtain ⟨p, hp, _⟩ := CheckPreview.method_check_preview_exact method x rules errors
        cases p with
        | Refuse =>
          obtain ⟨st, hst⟩ := hdx
          refine ⟨1, some st, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          simp [hstep_base, hbw, hp, hst]
        | Pending | Allowed =>
          obtain ⟨n, out, bound, run⟩ := ih
            (fun c hc => hden c (List.mem_cons_of_mem _ hc))
            (fun c hc => hwith c (List.mem_cons_of_mem _ hc))
          refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run⟩
          simp [hstep_base, hbw, hp]

theorem first_static_denial_total (method : descriptor.Method)
    (checks : Slice request.Check) (rules : Slice policy.Rule)
    (boundaries : Slice store.Boundary) (errors : policy.ErrorPolicy)
    (domain1 : name.Text)
    (hden : ∀ c ∈ checks.val, ∃ st, server.check_denial domain1 c = .ok st)
    (hwith : ∀ c ∈ checks.val, ∃ b, server.is_withheld method c boundaries = .ok b) :
    ∃ out, server.first_static_denial method checks rules boundaries errors domain1 = .ok out := by
  obtain ⟨n, out, bound, run⟩ := first_static_denial_runs method rules boundaries errors domain1
    checks.val hden hwith
  refine ⟨out, ?_⟩
  have hloop : server.first_static_denial_loop ⟨checks.val⟩ method rules boundaries errors domain1 =
      .ok out := by
    unfold server.first_static_denial_loop
    exact run.iterate_eq bound
  simpa [server.first_static_denial, core.slice.iter.iter_eq_ok] using hloop

#print axioms is_batch_exact
#print axioms has_missing_exact
#print axioms first_credential_denial_total
#print axioms pending_index_total
#print axioms first_static_denial_total

end AuthzProof.ServerScanTotals
