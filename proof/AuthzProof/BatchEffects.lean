module
public import AuthzProof.BatchGate
public import AuthzProof.ServerLaws

/-! Totality of `atomic_batch_effects` under a total batch denial and the
    finite vector bound, plus (in subsequent sections) `partial_batch_outcome`. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.BatchEffects
open AuthzProof
open AuthzProof.ServerHelpers
open AuthzProof.ServerScans

private theorem atomic_loop_total (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text)
    (hbatch : ∃ st, server.batch_denial domain1 plan key = .ok st) :
    ∀ (rest : List request.Item) (effects : alloc.vec.Vec server.Effect),
      effects.val.length + rest.length ≤ plan.items.val.length →
      ∃ n answer, n ≤ rest.length + 1 ∧
        Runs (fun state : core.slice.iter.Iter request.Item × alloc.vec.Vec server.Effect =>
          server.atomic_batch_effects_loop.body method plan.operation plan.items
            plan.parent plan.partial plan.allow_missing plan.validate_only plan.invalid
            rules errors domain1 key state.1 state.2)
          (⟨rest⟩, effects) n (.ok answer) := by
  intro rest
  induction rest with
  | nil =>
    intro effects _
    refine ⟨1, .Ok effects, Nat.le_refl _, .done ?_⟩
    simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_nil]
  | cons item tail ih =>
    intro effects hinv
    have hlenItems : plan.items.val.length < UScalarTy.Usize.size := plan.items.bound
    cases hi : item.invalid with
    | true =>
      have hst := invalid_argument_exact domain1
      refine ⟨1, .Err (invalidArgument domain1), Nat.succ_le_succ (Nat.zero_le _),
        .done ?_⟩
      simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
        hi, hst]
    | false =>
      obtain ⟨ba, hall, _⟩ := item_allowed_static_exact item rules errors
      cases ba with
      | false =>
        obtain ⟨bst, hbst⟩ := hbatch
        refine ⟨1, .Err bst, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
          hi, hall, hbst]
      | true =>
        have heff := item_effect_exact method item
        cases he : itemEffectSpec method item with
        | none =>
          have hinvTail : effects.val.length + tail.length ≤ plan.items.val.length := by
            simp only [List.length_cons] at hinv
            omega
          obtain ⟨n, answer, bound, run⟩ := ih effects hinvTail
          have hstep : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
              plan.invalid rules errors domain1 key
              (⟨item :: tail⟩ : core.slice.iter.Iter request.Item) effects =
              .ok (.cont (⟨tail⟩, effects)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hi, hall, heff, he]
          exact ⟨n + 1, answer, Nat.succ_le_succ bound, .cont hstep run⟩
        | some effect =>
          have hroom : effects.val.length + 1 < UScalarTy.Usize.size := by
            simp only [List.length_cons] at hinv
            omega
          let outEffects : alloc.vec.Vec server.Effect :=
            ⟨effects.val ++ [effect], by simpa using hroom⟩
          have hpush : alloc.vec.Vec.push effects effect = .ok outEffects :=
            alloc.vec.Vec.push_of_lt effects effect hroom
          have hinvTail : outEffects.val.length + tail.length ≤ plan.items.val.length := by
            change (effects.val ++ [effect]).length + tail.length ≤ plan.items.val.length
            simp only [List.length_append, List.length_cons, List.length_nil] at hinv ⊢
            omega
          obtain ⟨n, answer, bound, run⟩ := ih outEffects hinvTail
          have hstep : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
              plan.invalid rules errors domain1 key
              (⟨item :: tail⟩ : core.slice.iter.Iter request.Item) effects =
              .ok (.cont (⟨tail⟩, outEffects)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hi, hall, heff, he, hpush]
          exact ⟨n + 1, answer, Nat.succ_le_succ bound, .cont hstep run⟩

theorem atomic_batch_effects_total (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text)
    (hbatch : ∃ st, server.batch_denial domain1 plan key = .ok st) :
    ∃ answer, server.atomic_batch_effects method plan rules errors domain1 key =
      .ok answer := by
  have hinit : (alloc.vec.Vec.new server.Effect).val.length +
      plan.items.val.length ≤ plan.items.val.length := by simp
  obtain ⟨n, answer, bound, run⟩ :=
    atomic_loop_total method plan rules errors domain1 key hbatch
      plan.items.val (alloc.vec.Vec.new server.Effect) hinit
  have loopEq : server.atomic_batch_effects_loop ⟨plan.items.val⟩ method
      plan.operation plan.items plan.parent plan.partial plan.allow_missing
      plan.validate_only plan.invalid rules errors domain1 key
      (alloc.vec.Vec.new server.Effect) = .ok answer := by
    unfold server.atomic_batch_effects_loop loop
    exact run.iterate_eq bound
  refine ⟨answer, ?_⟩
  simp only [server.atomic_batch_effects, alloc.vec.Vec.deref_eq,
    core.slice.iter.iter_eq_ok, bind_ok, loopEq]

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem partial_loop_total (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain1 key : name.Text)
    (universal : Bool) :
    ∀ (rest : List request.Item) (index : Std.Usize)
      (effects : alloc.vec.Vec server.Effect)
      (failed : alloc.vec.Vec (Std.Usize × server.Status)),
      index.val + rest.length = plan.items.val.length →
      plan.items.val.drop index.val = rest →
      effects.val.length ≤ index.val →
      failed.val.length ≤ index.val →
      (∀ it ∈ rest, ∃ st,
        server.batch_item_denial domain1 it key = .ok st) →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun state : alloc.vec.Vec server.Effect ×
              alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize =>
          server.partial_batch_outcome_loop.body method plan caller rules errors domain1 key
            universal state.1 state.2.1 state.2.2)
          (effects, failed, index) n (.ok out) := by
  intro rest
  induction rest with
  | nil =>
    intro index effects failed hfit hdrop heff hfail hden
    have hnot : ¬ index < alloc.vec.Vec.len plan.items := by
      show ¬ index.val < plan.items.val.length
      simp at hfit
      omega
    refine ⟨1, (plan.items, effects, failed), Nat.le_refl _, .done ?_⟩
    simp [server.partial_batch_outcome_loop.body, hnot]
  | cons item tail ih =>
    intro index effects failed hfit hdrop heff hfail hden
    have hdenTail : ∀ it ∈ tail, ∃ st,
        server.batch_item_denial domain1 it key = .ok st :=
      fun it hit => hden it (List.mem_cons_of_mem item hit)
    have hlt : index.val < plan.items.val.length := by simp at hfit; omega
    have hcond : index < alloc.vec.Vec.len plan.items := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : plan.items.val[index.val] = item := hhead.1
    have htail : plan.items.val.drop (index.val + 1) = tail := hhead.2
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
        plan.items index = .ok item := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    have hboundNext : index.val + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    let next : Std.Usize := ⟨index.val + 1, hboundNext⟩
    have hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt index _ hboundNext
    have hfitNext : next.val + tail.length = plan.items.val.length := by
      show index.val + 1 + tail.length = plan.items.val.length
      simp at hfit; omega
    have hdropNext : plan.items.val.drop next.val = tail := by
      show plan.items.val.drop (index.val + 1) = tail
      exact htail
    have heffIdxNext : effects.val.length ≤ next.val := by
      show effects.val.length ≤ index.val + 1
      omega
    have hfailIdxNext : failed.val.length ≤ next.val := by
      show failed.val.length ≤ index.val + 1
      omega
    have hroomFail : failed.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    have hroomEff : effects.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    cases hi : item.invalid with
    | true =>
      have hst := invalid_argument_exact domain1
      let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
        ⟨failed.val ++ [(index, invalidArgument domain1)], by simpa using hroomFail⟩
      have hpushFail : alloc.vec.Vec.push failed (index, invalidArgument domain1) =
          .ok outFailed :=
        alloc.vec.Vec.push_of_lt failed (index, invalidArgument domain1) hroomFail
      have hfailNext : outFailed.val.length ≤ next.val := by
        simp only [outFailed, next, List.length_append, List.length_cons,
          List.length_nil]
        omega
      have hstep : server.partial_batch_outcome_loop.body method plan caller rules
          errors domain1 key universal effects failed index =
          .ok (.cont (effects, outFailed, next)) := by
        simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hst,
          hpushFail, hnext]
      obtain ⟨n, out, bound, run⟩ :=
        ih next effects outFailed hfitNext hdropNext heffIdxNext hfailNext hdenTail
      exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run⟩
    | false =>
      obtain ⟨bu, hu, _⟩ := item_unbound_exact item
      cases bu with
      | true =>
        by_cases huniv : universal = true
        · have hst := invalid_argument_exact domain1
          let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
            ⟨failed.val ++ [(index, invalidArgument domain1)],
              by simpa using hroomFail⟩
          have hpushFail : alloc.vec.Vec.push failed (index, invalidArgument domain1) =
              .ok outFailed :=
            alloc.vec.Vec.push_of_lt failed (index, invalidArgument domain1) hroomFail
          have hfailNext : outFailed.val.length ≤ next.val := by
            simp only [outFailed, next, List.length_append, List.length_cons,
              List.length_nil]
            omega
          have hstep : server.partial_batch_outcome_loop.body method plan caller rules
              errors domain1 key universal effects failed index =
              .ok (.cont (effects, outFailed, next)) := by
            simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
              huniv, hst, hpushFail, hnext]
          obtain ⟨n, out, bound, run⟩ :=
            ih next effects outFailed hfitNext hdropNext heffIdxNext hfailNext hdenTail
          exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run⟩
        · have hunivF : universal = false := by cases universal <;> simp_all
          obtain ⟨stItem, hstItem⟩ := hden item List.mem_cons_self
          let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
            ⟨failed.val ++ [(index, stItem)], by simpa using hroomFail⟩
          have hpushFail : alloc.vec.Vec.push failed (index, stItem) = .ok outFailed :=
            alloc.vec.Vec.push_of_lt failed (index, stItem) hroomFail
          have hfailNext : outFailed.val.length ≤ next.val := by
            simp only [outFailed, next, List.length_append, List.length_cons,
              List.length_nil]
            omega
          have hstep : server.partial_batch_outcome_loop.body method plan caller rules
              errors domain1 key universal effects failed index =
              .ok (.cont (effects, outFailed, next)) := by
            simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
              hunivF, hstItem, hpushFail, hnext]
          obtain ⟨n, out, bound, run⟩ :=
            ih next effects outFailed hfitNext hdropNext heffIdxNext hfailNext hdenTail
          exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run⟩
      | false =>
        obtain ⟨bc, hc, _⟩ := item_credential_denied_exact item caller
        cases bc with
        | true =>
          obtain ⟨stItem, hstItem⟩ := hden item List.mem_cons_self
          let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
            ⟨failed.val ++ [(index, stItem)], by simpa using hroomFail⟩
          have hpushFail : alloc.vec.Vec.push failed (index, stItem) = .ok outFailed :=
            alloc.vec.Vec.push_of_lt failed (index, stItem) hroomFail
          have hfailNext : outFailed.val.length ≤ next.val := by
            simp only [outFailed, next, List.length_append, List.length_cons,
              List.length_nil]
            omega
          have hstep : server.partial_batch_outcome_loop.body method plan caller rules
              errors domain1 key universal effects failed index =
              .ok (.cont (effects, outFailed, next)) := by
            simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
              hc, hstItem, hpushFail, hnext]
          obtain ⟨n, out, bound, run⟩ :=
            ih next effects outFailed hfitNext hdropNext heffIdxNext hfailNext hdenTail
          exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run⟩
        | false =>
          obtain ⟨ba, ha, _⟩ := item_allowed_static_exact item rules errors
          cases ba with
          | false =>
            obtain ⟨stItem, hstItem⟩ := hden item List.mem_cons_self
            let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
              ⟨failed.val ++ [(index, stItem)], by simpa using hroomFail⟩
            have hpushFail : alloc.vec.Vec.push failed (index, stItem) = .ok outFailed :=
              alloc.vec.Vec.push_of_lt failed (index, stItem) hroomFail
            have hfailNext : outFailed.val.length ≤ next.val := by
              simp only [outFailed, next, List.length_append, List.length_cons,
                List.length_nil]
              omega
            have hstep : server.partial_batch_outcome_loop.body method plan caller rules
                errors domain1 key universal effects failed index =
                .ok (.cont (effects, outFailed, next)) := by
              simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
                hc, ha, hstItem, hpushFail, hnext]
            obtain ⟨n, out, bound, run⟩ :=
              ih next effects outFailed hfitNext hdropNext heffIdxNext hfailNext hdenTail
            exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run⟩
          | true =>
            have heffect := item_effect_exact method item
            cases he : itemEffectSpec method item with
            | none =>
              have hstep : server.partial_batch_outcome_loop.body method plan caller rules
                  errors domain1 key universal effects failed index =
                  .ok (.cont (effects, failed, next)) := by
                simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
                  hc, ha, heffect, he, hnext]
              obtain ⟨n, out, bound, run⟩ :=
                ih next effects failed hfitNext hdropNext heffIdxNext hfailIdxNext hdenTail
              exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run⟩
            | some effect =>
              let outEffects : alloc.vec.Vec server.Effect :=
                ⟨effects.val ++ [effect], by simpa using hroomEff⟩
              have hpushEff : alloc.vec.Vec.push effects effect = .ok outEffects :=
                alloc.vec.Vec.push_of_lt effects effect hroomEff
              have heffNext : outEffects.val.length ≤ next.val := by
                simp only [outEffects, next, List.length_append, List.length_cons,
                  List.length_nil]
                omega
              have hstep : server.partial_batch_outcome_loop.body method plan caller rules
                  errors domain1 key universal effects failed index =
                  .ok (.cont (outEffects, failed, next)) := by
                simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
                  hc, ha, heffect, he, hpushEff, hnext]
              obtain ⟨n, out, bound, run⟩ :=
                ih next outEffects failed hfitNext hdropNext heffNext hfailIdxNext hdenTail
              exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run⟩

private theorem vec_is_empty_total {α : Type} (v : alloc.vec.Vec α) :
    ∃ b, alloc.vec.Vec.is_empty v = .ok b := by
  cases h : alloc.vec.Vec.is_empty v with
  | ok b => exact ⟨b, rfl⟩
  | fail e => exact False.elim (alloc.vec.Vec.is_empty_ne_fail v e h)
  | exhausted => exact False.elim (alloc.vec.Vec.is_empty_ne_exhausted v h)

theorem partial_batch_outcome_total (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain1 key : name.Text)
    (hden : ∀ it ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain1 it key = .ok st) :
    ∃ result, server.partial_batch_outcome method plan caller rules errors domain1 key =
      .ok result := by
  obtain ⟨universal, huniversal, _⟩ :=
    CheckPreview.universal_parent_ok_exact method plan rules errors
  have hinitFit : (⟨0, by decide⟩ : Std.Usize).val + plan.items.val.length =
      plan.items.val.length := by simp
  have hinitDrop : plan.items.val.drop (⟨0, by decide⟩ : Std.Usize).val =
      plan.items.val := by simp
  obtain ⟨n, out, bound, run⟩ :=
    partial_loop_total method plan caller rules errors domain1 key universal
      plan.items.val (⟨0, by decide⟩ : Std.Usize)
      (alloc.vec.Vec.new server.Effect)
      (alloc.vec.Vec.new (Std.Usize × server.Status))
      hinitFit hinitDrop (by simp) (by simp) hden
  let state0 : alloc.vec.Vec server.Effect ×
      alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize :=
    (alloc.vec.Vec.new server.Effect,
      alloc.vec.Vec.new (Std.Usize × server.Status),
      (⟨0, by decide⟩ : Std.Usize))
  have steps : n ≤ LoopBound.steps state0 := by
    show n ≤ UScalarTy.Usize.size - 0
    have := plan.items.bound
    omega
  have loopEq : server.partial_batch_outcome_loop method plan caller rules errors
      domain1 key (alloc.vec.Vec.new server.Effect)
      (alloc.vec.Vec.new (Std.Usize × server.Status)) universal
      (⟨0, by decide⟩ : Std.Usize) = .ok out := by
    unfold server.partial_batch_outcome_loop loop
    exact run.iterate_eq steps
  rcases out with ⟨v, effects, failed⟩
  obtain ⟨eb, heb⟩ := vec_is_empty_total v
  cases eb with
  | true =>
    refine ⟨.Ok { effects := effects, failed_requests := failed }, ?_⟩
    simp only [server.partial_batch_outcome, huniversal, bind_ok, loopEq, heb,
      ite_true]
  | false =>
    by_cases heq : alloc.vec.Vec.len failed = alloc.vec.Vec.len v
    · have hab := ServerLaws.aborted_exact domain1
      obtain ⟨stAbort, hstAbort⟩ : ∃ st : server.Status,
          server.Status.aborted domain1 = .ok st := ⟨_, hab⟩
      refine ⟨.Err stAbort, ?_⟩
      simp only [server.partial_batch_outcome, huniversal, bind_ok, loopEq, heb,
        Bool.false_eq_true, ite_false, heq, ite_true, hstAbort, bind_ok]
    · refine ⟨.Ok { effects := effects, failed_requests := failed }, ?_⟩
      simp only [server.partial_batch_outcome, huniversal, bind_ok, loopEq, heb,
        Bool.false_eq_true, ite_false, heq, ite_false]

end AuthzProof.BatchEffects
