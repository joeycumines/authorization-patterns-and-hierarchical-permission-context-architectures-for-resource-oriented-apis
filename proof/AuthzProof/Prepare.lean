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
    (populated : ¬ IsBatch m plan → plan.operation.val ≠ []) :
    Gives Eq (Pending.aim p s a m plan) (Aim s a m plan p) := by
  obtain ⟨_,target,isTarget⟩ := missing_target plan
  obtain ⟨_,among,isAmong⟩ := has_missing plan.operation
  obtain ⟨_,many,isMany⟩ := is_batch m plan
  unfold Pending.aim Aim
  refine known target (pick_iff isTarget (fun _ => ?_) (fun _ => ?_))
  · unfold MissedTarget
    obtain ⟨d,run,means⟩ := delete_kind p.kind
    cases allow : p.allow_missing <;> cases d <;>
      simp only [ite_true,ite_false,Bool.false_eq_true,run,bind_ok,base.push] <;>
      exact (ret rfl).same (by simp [Pick,allow,← means,Sole])
  refine known among (pick_iff isAmong (fun _ => known (base.push _) (ret rfl)) (fun _ => ?_))
  refine known many (pick_iff isMany (fun _ => ?_) (fun no => ?_))
  · exact bind_fact (batch s (inputs.batch base)) (fun _ _ => ret rfl)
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
    Gives Eq (Pending.prepare s a m plan) (Prepare s a m plan) := by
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
  refine follow (schedule_checks s a m plan.target plan.operation none p inputs.operation
    ⟨by simp [InSlot],by simp [InSlot]⟩ startQueue (by simp [InSlot]) (by unfold OuterWork at room;omega)
    inputs.authority.rules) ?_ (fun _ _ => rfl)
  intro state scheduled
  have base : BeforeEffects a (OuterWork plan) state := scheduled.outer inputs.authority
  exact follow (aim inputs base populated)
    (fun q made => launch s a _ ((made.framed base inputs).with_plan plan)) (fun _ _ => rfl)

#print axioms prepare
end AuthzProof.Enforcement
