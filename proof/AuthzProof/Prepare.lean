module
public import AuthzProof.Preparation

/-! Totality and both directions for the interceptor's preparation
    phase, with disclosure and the complete continuation state. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

/-- The step that asks for the rows of the operation, written once. -/
private abbrev surveyCall (p : Pending) (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (missing wrong : Bool) :
    Result Pending :=
  if missing then Result.ok {p with missing} else if p.verdict.absent then
    Pending.request_named_by_operation {p with missing} cat m plan
  else if wrong then Pending.request_named_by_operation {p with missing} cat m plan
  else do
    let b ← server.flow.hides plan.operation
    if b then Pending.request_named_by_operation {p with missing} cat m plan else Result.ok {p with missing}

private theorem survey_call {a : server.Authority} {m : descriptor.Method} {plan : request.Plan} {p : Pending} (cat : descriptor.Catalog)
    (inputs : PreparedInputs a m plan) (base : BeforeEffects a (CheckWork plan) p) {missing batch : Bool}
    (found : missing = true ↔ FoundMissing m plan p) (many : batch = true ↔ IsBatch m plan) :
    Gives Eq (surveyCall p cat m plan missing (p.invalid && !batch)) (Survey cat m plan p) := by
  have room : OuterWork plan < UScalarTy.Usize.size := by have := inputs.room.1; have := call_room; omega
  have told := base.told missing
  have asks := request_by_operation cat m plan inputs.size inputs.operation told.queue told.opened room
  obtain ⟨b,run,means⟩ := hides plan.operation
  have only : ∀ q, Survey cat m plan p q ↔
      Pick (missing = false ∧ (p.verdict.absent = true ∨ (p.invalid && !batch) = true ∨ b = true))
        (RequestsByOperation cat m plan {p with missing}) (· = {p with missing}) q := by
    intro q
    have ends : EndsCall m plan p ↔ p.verdict.absent = true ∨ (p.invalid && !batch) = true ∨ b = true := by
      unfold EndsCall
      rw [← many,means]
      cases p.invalid <;> cases batch <;> simp
    rw [← ends]
    constructor
    · rintro ⟨other,is,h⟩
      cases Bool.eq_iff_iff.mpr (is.trans found.symm);exact h
    · exact fun h => ⟨missing,found,h⟩
  refine Gives.same ?_ only
  unfold surveyCall
  cases missing with
  | true => exact (ret rfl).same fun q => by simp [Pick]
  | false =>
    simp only [Bool.false_eq_true,ite_false,true_and]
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
  let missing := p.missing || p.verdict.absent && (!d || o)
  have found : missing = true ↔ FoundMissing m plan p := by
    simp only [missing,FoundMissing,Unspared,← means,← others]
    cases p.missing <;> cases p.verdict.absent <;> cases d <;> cases o <;> decide
  unfold Pending.aim Aim
  refine known (verdict_is_absent _) ?_
  open_join go
  have same : (if p.verdict.absent = true then if p.missing = true then go (true,plan) else do
        let b ← Pending.spares p
        if b = true then do
          let o ← server.flow.misses_another m plan.operation.deref
          go (o,plan)
        else go (true,plan)
      else go (p.missing,plan)) = go (missing,plan) := by
    simp only [missing,run,other,alloc.vec.Vec.deref_eq,bind_ok]
    cases p.missing <;> cases p.verdict.absent <;> cases d <;> cases o <;> rfl
  refine via same ?_
  dsimp -zeta only [go]
  refine known many ?_
  open_join ends
  have wrong : (if p.invalid = true then ends (Bool.not batch) else ends false) = ends (p.invalid && !batch) := by
    cases p.invalid <;> rfl
  refine via wrong ?_
  dsimp -zeta only [ends]
  open_join next
  have joined : (if missing = true then next ({p with missing},s,plan) else if p.verdict.absent = true then do
        let q ← Pending.request_named_by_operation {p with missing} s.store.catalog m plan
        next (q,s,plan)
      else if (p.invalid && !batch) = true then do
        let q ← Pending.request_named_by_operation {p with missing} s.store.catalog m plan
        next (q,s,plan)
      else do
        let b ← server.flow.hides plan.operation
        if b = true then do
          let q ← Pending.request_named_by_operation {p with missing} s.store.catalog m plan
          next (q,s,plan)
        else next ({p with missing},s,plan)) =
      surveyCall p s.store.catalog m plan missing (p.invalid && !batch) >>= fun r => next (r,s,plan) := by
    obtain ⟨b,veils,_⟩ := hides plan.operation
    simp only [surveyCall,veils,bind_ok]
    cases missing <;> cases p.verdict.absent <;> cases (p.invalid && !batch) <;> cases b <;> rfl
  refine via joined (bind_fact (survey_call s.store.catalog inputs base found isMany) (fun r surveyed => ?_))
  have before : BeforeEffects a (OuterWork plan) r := surveyed.before base
  have once : core.option.Option.is_some r.batch = false := by rw [surveyed.same]; exact congrArg _ whole
  dsimp only [next]
  refine pick_iff isMany (fun _ => ?_) (fun no => ?_)
  · simp only [once,Bool.false_eq_true,ite_false]
    exact bind_fact (Enforcement.batch s (inputs.batch before)) (fun _ _ => ret rfl)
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
