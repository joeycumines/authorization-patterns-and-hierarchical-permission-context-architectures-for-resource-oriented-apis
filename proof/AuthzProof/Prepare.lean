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
  obtain ⟨d,run,means⟩ := spares p
  obtain ⟨o,other,others⟩ := misses_another m plan.operation
  let missing := p.missing || p.verdict.absent && (!d || o)
  have found : missing = true ↔ FoundMissing m plan p := by
    simp only [missing,FoundMissing,Unspared,← means,← others]
    cases p.missing <;> cases p.verdict.absent <;> cases d <;> cases o <;> decide
  have told (x : Bool) (is : x = true ↔ FoundMissing m plan p) : x = missing := Bool.eq_iff_iff.mpr (is.trans found.symm)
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
  dsimp only [go]
  refine known many (pick_iff isMany (fun _ => ?_) (fun no => ?_))
  · have once : core.option.Option.is_some p.batch = false := by rw [whole]; rfl
    simp only [once,Bool.false_eq_true,ite_false]
    exact (bind_fact (batch s (inputs.batch (base.told _))) (fun _ _ => ret rfl)).same fun out =>
      ⟨fun ⟨x,is,h⟩ => by cases told x is;exact h,fun h => ⟨missing,found,h⟩⟩
  refine pick (fun absent => ?_) (fun here => ?_)
  · have unspared : Unspared m plan p ↔ FoundMissing m plan p := ⟨fun h => .inr ⟨absent,h⟩,fun h => h.elim .inl (·.2)⟩
    refine known (base.push .NoChange) ((ret rfl).same fun out => ⟨fun ⟨x,is,h⟩ => ?_,fun h => ⟨missing,found.trans unspared.symm,h⟩⟩)
    cases told x (is.trans unspared);exact h
  · have same : missing = p.missing := by simp [missing,here]
    rw [same]
    exact singular base s m plan (populated no) inputs.size inputs.operation
      (by have := inputs.room.1;have := call_room;omega)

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
    ⟨by simp [InSlot],by simp [InSlot],by simp [InSlot]⟩ startQueue (by simp [InSlot]) (by unfold OuterWork at room;omega)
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
