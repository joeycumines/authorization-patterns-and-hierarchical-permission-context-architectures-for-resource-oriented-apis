module
public import AuthzProof.Preparation

/-! Totality and both directions for the interceptor's preparation
    phase, with disclosure and the complete continuation state. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

theorem aim {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan} {p : Pending}
    (inputs : PreparedInputs a m plan) (base : BeforeEffects a (OuterWork plan) p)
    (populated : ¬ IsBatch m plan → plan.operation.val ≠ []) (whole : p.batch = none) :
    Gives Eq (Pending.aim p s a m plan) (Aim s a m plan p) := by
  obtain ⟨_,many,isMany⟩ := is_batch m plan
  unfold Pending.aim Aim
  refine known many (pick_iff isMany (fun _ => ?_) (fun no => ?_))
  · refine known (verdict_is_absent _) ?_
    have once : core.option.Option.is_some p.batch = false := by rw [whole]; rfl
    simp only [once,Bool.false_eq_true,ite_false]
    exact (bind_fact (batch s (inputs.batch (base.told _))) (fun _ _ => ret rfl))
  refine known (verdict_is_absent _) (pick (fun _ => ?_) (fun _ => ?_))
  · obtain ⟨d,run,means⟩ := delete_kind p.kind
    obtain ⟨o,other,others⟩ := misses_another m plan.operation
    have push := base.push .NoChange
    let missing := p.missing || !(p.allow_missing && d) || o
    have told : missing = true ↔ Unspared m plan p := by
      simp only [missing,Unspared,← means,← others,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,or_assoc]
    refine via (y := .ok (.Ok (),{Sole p .NoChange with missing})) ?_
      ((ret rfl).same fun out => ⟨fun ⟨x,is,h⟩ => ?_,fun h => ⟨missing,told,h⟩⟩)
    · cases early : p.missing <;> cases allow : p.allow_missing <;> cases d <;>
        simp only [run,push,other,missing,early,allow,Sole,bind_ok,Bool.false_eq_true,ite_true,ite_false,alloc.vec.Vec.deref_eq,
          Bool.true_or,Bool.false_or,Bool.or_true,Bool.and_true,Bool.and_false,Bool.not_true,Bool.not_false]
    · cases Bool.eq_iff_iff.mpr (is.trans told.symm);exact h
  · exact singular base s m plan (populated no) inputs.size inputs.operation
      (by have := inputs.room.1;have := call_room;omega)

private theorem idempotent (m : descriptor.Method) (plan : request.Plan) {batch : Bool} (mode : batch = true ↔ IsBatch m plan) :
    Tests (if batch then Result.ok false else server.flow.allows_missing m plan) (Idempotent m plan) := by
  unfold Idempotent
  cases batch with
  | true => exact ⟨false,rfl,by simp [mode.mp rfl]⟩
  | false =>
    have no : ¬ IsBatch m plan := fun h => Bool.false_ne_true (mode.mpr h)
    exact (allows_missing m plan).same (by simp [no])

theorem prepare (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (inputs : PreparedInputs a m plan) :
    Gives Eq (Pending.prepare s a m plan none) (Prepare s a m plan) := by
  unfold Pending.prepare Prepare
  refine known (server_domain _) (bind_fact (kind _ _) (fun k _ => ?_))
  refine known (start _ _ _ _) (bind_fact (test_result (is_malformed plan)) (fun invalid _ => ?_))
  obtain ⟨mode,run,meaning⟩ := is_batch m plan
  refine known run ?_
  extract_lets -underBinder +onlyGivenNames next
  refine via (y := _ >>= next) (by cases mode <;> rfl) (bind_fact (test_result (idempotent m plan meaning)) (fun allow _ => ?_))
  dsimp -zeta -zetaHave only [next]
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
    ⟨by simp [InSlot],by simp [InSlot]⟩ startQueue (by simp [InSlot]) (by unfold OuterWork at room;omega)
    inputs.authority.rules (Nat.zero_le _)) ?_ (fun _ _ => rfl)
  intro state scheduled
  have base : BeforeEffects a (OuterWork plan) state := scheduled.outer inputs.authority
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
