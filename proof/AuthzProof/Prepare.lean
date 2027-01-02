module
public import AuthzProof.Preparation

/-! Totality and both directions for the interceptor's preparation
    phase, with disclosure and the complete continuation state. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

/-- The step that asks for the rows of a non-batch operation, written once. -/
private abbrev surveyCall (p : Pending) (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) :
    Result Pending :=
  if p.missing then Result.ok p else if p.verdict.absent then
    Pending.request_named_by_operation p cat m plan
  else if p.invalid then Pending.request_named_by_operation p cat m plan
  else if plan.hidden then Pending.request_named_by_operation p cat m plan
  else do
    let b ← server.flow.hides plan.operation
    if b then Pending.request_named_by_operation p cat m plan else Result.ok p

private theorem survey_call {a : server.Authority} {m : descriptor.Method} {plan : request.Plan} {p : Pending} (cat : descriptor.Catalog)
    (inputs : PreparedInputs a m plan) (base : BeforeEffects a (CheckWork plan) p) :
    Gives Eq (surveyCall p cat m plan) (Survey cat m plan p) := by
  have room : OuterWork plan < UScalarTy.Usize.size := by have := inputs.room.1; have := call_room; omega
  have asks := request_by_operation cat m plan inputs.size inputs.operation base.queue base.opened room
  obtain ⟨b,run,means⟩ := hides plan.operation
  have only : ∀ q, Survey cat m plan p q ↔
      Pick (p.missing = false ∧ (p.verdict.absent = true ∨ p.invalid = true ∨ plan.hidden = true ∨ b = true))
        (RequestsByOperation cat m plan p) (· = p) q := by
    intro q
    unfold Survey EndsCall
    simp only [means]
  refine Gives.same ?_ only
  unfold surveyCall
  cases p.missing with
  | true => exact (ret rfl).same fun q => by simp [Pick]
  | false =>
    simp only [Bool.false_eq_true,ite_false,true_and]
    rw [pick_or]
    refine pick (fun _ => asks) (fun _ => ?_)
    rw [pick_or]
    refine pick (fun _ => asks) (fun _ => ?_)
    rw [pick_or]
    exact pick (fun _ => asks) (fun _ => known run (pick (fun _ => asks) (fun _ => ret rfl)))

theorem aim {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan} {p : Pending}
    (inputs : PreparedInputs a m plan) (base : BeforeEffects a (CheckWork plan) p)
    (populated : ¬ IsBatch m plan → plan.operation.val ≠ []) (whole : p.batch = none) :
    Gives Eq (Pending.aim p s a m plan) (Aim s a m plan p) := by
  obtain ⟨batch,many,isMany⟩ := is_batch m plan
  obtain ⟨d,run,means⟩ := spares p
  obtain ⟨o,other,others⟩ := misses_another m plan.operation
  obtain ⟨v,veils,veiled⟩ := hides plan.operation
  let missing := p.missing || p.verdict.absent && (!d || o)
  have found : missing = true ↔ FoundMissing m plan p := by
    simp only [missing,FoundMissing,Unspared,← means,← others]
    cases p.missing <;> cases p.verdict.absent <;> cases d <;> cases o <;> decide
  let r : Pending := {p with missing, op_hides_missing := v || p.op_hides_missing, hides_missing := v || p.hides_missing}
  have told : AimFlags m plan p r := ⟨missing, found, v, veiled, rfl⟩
  have toldOnly : ∀ r', AimFlags m plan p r' ↔ r' = r := fun r' => by
    constructor
    · rintro ⟨m', hm', v', hv', rfl⟩
      cases Bool.eq_iff_iff.mpr (hm'.trans found.symm)
      cases Bool.eq_iff_iff.mpr (hv'.trans veiled.symm)
      rfl
    · rintro rfl; exact told
  have baseR : BeforeEffects a (CheckWork plan) r := told.before base
  have once : core.option.Option.is_some p.batch = false := by rw [whole]; rfl
  unfold Pending.aim Aim
  refine (Gives.same (Q := Pick (IsBatch m plan) (fun out => ∃ q, Batch r s a m plan q ∧ out = (.Ok (), q))
      (fun out => ∃ t, Survey s.store.catalog m plan r t ∧
        Pick (p.verdict.absent = true) (· = (.Ok (), Sole t .NoChange)) (Singular t s.store.catalog m plan) out)) ?_
      fun out => by simp only [toldOnly, exists_eq_left])
  have body : Pending.aim p s a m plan = (if batch = true then
      if core.option.Option.is_some p.batch = true then do
        let s1 ← descriptor.Method.primary_key m
        let denial ← server.batch_denial p.domain plan s1
        let t ← server.flow.Task.new server.Obligation.BatchAliases denial
        let v0 ← alloc.vec.Vec.push p.tasks t
        Result.ok (core.result.Result.Ok (), {r with tasks := v0})
      else do
        let self1 ← Pending.schedule_batch r s a m plan
        Result.ok (core.result.Result.Ok (), self1)
    else do
      let self1 ← surveyCall r s.store.catalog m plan
      if p.verdict.absent = true then do
        let v0 ← alloc.vec.Vec.push self1.effects server.Effect.NoChange
        Result.ok (core.result.Result.Ok (), {self1 with effects := v0})
      else Pending.singular self1 s m plan) := by
    unfold Pending.aim surveyCall
    simp only [verdict_is_absent, run, other, many, veils, alloc.vec.Vec.deref_eq, bind_ok, r, missing]
    cases p.verdict.absent <;> cases p.missing <;> cases d <;> cases o <;> cases v <;> cases batch <;>
      cases p.invalid <;> cases plan.hidden <;> rfl
  change Gives Eq (Pending.aim p s a m plan) _
  refine via body ?_
  refine pick_iff isMany (fun _ => ?_) (fun no => ?_)
  · simp only [once,Bool.false_eq_true,ite_false]
    exact bind_fact (Enforcement.batch s (inputs.batch (baseR.more (by unfold OuterWork; omega)))) (fun _ _ => ret rfl)
  refine bind_fact (survey_call s.store.catalog inputs baseR) (fun t surveyed => ?_)
  have before : BeforeEffects a (OuterWork plan) t := surveyed.before baseR
  refine pick (fun _ => known (before.push .NoChange) (ret rfl)) (fun _ => ?_)
  exact singular before s m plan (populated no) inputs.size inputs.operation (by have := inputs.room.1;have := call_room;omega)

theorem prepare (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (inputs : PreparedInputs a m plan) :
    Gives Eq (Pending.prepare s a m plan none) (Prepare s a m plan) := by
  unfold Pending.prepare Prepare
  refine known (server_domain _) (bind_fact (kind _ _) (fun k _ => ?_))
  refine known (start _ _ _ _) (bind_fact (test_result (is_malformed plan)) (fun invalid _ => ?_))
  refine bind_fact (test_result (allows_missing m plan)) (fun allow _ => ?_)
  obtain ⟨mode,run,meaning⟩ := is_batch m plan
  refine known run ?_
  extract_lets -underBinder +onlyGivenNames named
  have unnamed : (if mode then named false else do
      let none' ← alloc.vec.Vec.is_empty plan.operation
      named none') = named (!mode && decide (plan.operation.val = [])) := by cases mode <;> simp [empty]
  refine via unnamed (pick_iff (by rw [← meaning];cases mode <;> simp) (fun _ => ?_) (fun some => ?_))
  · exact known rfl (bind_fact (primary m) (fun key chosen => known rfl
      (refused _ _ (inputs.size key chosen))))
  have populated : ¬ IsBatch m plan → plan.operation.val ≠ [] := fun no nil => some ⟨no,nil⟩
  have room := inputs.room.1
  have cap := call_room
  unfold ScreenAndRun
  refine bind_fact (screen s m plan.operation a (Domain s) false inputs.operation) ?_
  rintro (_ | refusal) _
  case some => exact ret rfl
  let p := Outer s a k invalid allow
  have startQueue : Queue a 0 0 p.tasks := Queue.empty a 0 0
  refine follow (schedule_checks s a m plan.target plan.hidden plan.operation none p inputs.operation
    ⟨by simp [InSlot],by simp [InSlot],by simp [InSlot]⟩ startQueue (by simp [InSlot]) (by unfold OuterWork CheckWork at room;omega)
    inputs.authority.rules (Nat.zero_le _)) ?_ (fun _ _ => rfl)
  intro state scheduled
  have base : BeforeEffects a (CheckWork plan) state := scheduled.outer inputs.authority
  have whole : state.batch = none := scheduled.whole
  have kept : {state with batch := none} = state := by cases state; cases whole; rfl
  let tail : Update Pending → Result Reply := fun x => do
    match ← core.result.Result.Insts.CoreOpsTry.branch x.1 with
    | .Continue _ => Pending.launch {x.2 with plan := Option.some plan} s a
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step (core.convert.FromSame server.Status) residual
  exact via (y := Pending.aim state s a m plan >>= tail) (congrArg (fun q => Pending.aim q s a m plan >>= tail) kept)
    (follow (aim inputs base populated whole)
      (fun q made => launch s a _ ((made.framed base inputs).with_plan plan)) (fun _ _ => rfl))

#print axioms prepare
end AuthzProof.Enforcement
