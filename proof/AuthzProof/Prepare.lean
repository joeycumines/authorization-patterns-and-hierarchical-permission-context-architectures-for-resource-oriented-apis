module
public import AuthzProof.Preparation

/-! Totality and both directions for the interceptor's preparation
    phase, with disclosure and the complete continuation state. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

private theorem choose {P : Prop} {Q : Bool → Reply → Prop} {x : Result Reply} {b : Bool}
    (iff : b = true ↔ P) (h : Gives Eq x (Q b)) :
    Gives Eq x (fun out => ∃ v : Bool, (v = true ↔ P) ∧ Q v out) := by
  refine h.same (fun out => ⟨?_,fun q => ⟨b,iff,q⟩⟩)
  rintro ⟨v,same,q⟩
  rwa [show v = b from Bool.eq_iff_iff.mpr (same.trans iff.symm)] at q

private theorem allow_join (m : descriptor.Method) (plan : request.Plan)
    (batch : Bool) (mode : batch = true ↔ IsBatch m plan)
    (k : Bool → Result Reply) (Q : Bool → Reply → Prop)
    (next : ∀ b, (b = true ↔ Idempotent m plan) → Gives Eq (k b) (Q b)) :
    Gives Eq (if batch then k false else
      if plan.allow_missing then do
        let update ← descriptor.Method.is_standard m .Update
        if update then k true else
          let delete ← descriptor.Method.is_standard m .Delete
          k delete
      else k false) (fun out => ∃ b : Bool, (b = true ↔ Idempotent m plan) ∧ Q b out) := by
  obtain ⟨u,update,hu⟩ := shaped m .Update
  obtain ⟨d,delete,hd⟩ := shaped m .Delete
  have exactAt (b : Bool) (spec : b = true ↔ Idempotent m plan) := choose spec (next b spec)
  by_cases batchOnly : batch = true
  · rw [ite_eq_left batchOnly]
    exact exactAt false (by simp [Idempotent,mode.mp batchOnly])
  rw [ite_eq_right batchOnly]
  by_cases allowed : plan.allow_missing = true
  · rw [ite_eq_left allowed,update,bind_ok]
    cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true,delete,bind_ok] <;>
      exact exactAt _ (by simp [Idempotent,← mode,batchOnly,allowed,← hu,← hd])
  rw [ite_eq_right allowed]
  exact exactAt _ (by simp [Idempotent,allowed])

private theorem inspect_target {plan : request.Plan} {p : Pending}
    (k : Option request.Address × Pending × Bool → Result Reply)
    {yes no : Reply → Prop}
    (hit : MissingTarget plan → Gives Eq (k (plan.target,p,true)) yes)
    (miss : ¬ MissingTarget plan → Gives Eq (k (plan.target,p,false)) no) :
    Gives Eq (match plan.target with
      | none => k (none,p,false)
      | some addr =>
        match addr with
        | .Unbound => k (plan.target,p,false)
        | .Concrete _ => k (plan.target,p,false)
        | .Wildcard _ => k (plan.target,p,false)
        | .Missing _ => k (plan.target,p,true)
        | .Unknown => k (plan.target,p,false)) (Pick (MissingTarget plan) yes no) := by
  cases h : plan.target with
  | none =>
    have bad : ¬ MissingTarget plan := by simp [MissingTarget,h]
    rw [pick_false bad];simpa [h] using miss bad
  | some addr =>
    cases addr
    case Missing =>
      have good : MissingTarget plan := ⟨_,h⟩
      rw [pick_true good];simpa [h] using hit good
    all_goals
      have bad : ¬ MissingTarget plan := by simp [MissingTarget,h]
      rw [pick_false bad];simpa [h] using miss bad

private theorem allow_delete {plan : request.Plan} {p : Pending}
    (k : Option request.Address × Bool → Result Reply) {yes no : Reply → Prop}
    (hit : Gives Eq (k (plan.target,true)) yes)
    (miss : Gives Eq (k (plan.target,false)) no) :
    Gives Eq (if p.allow_missing then do
      let delete ← server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq p.kind .Delete
      if delete then
        match plan.target with
        | none => k (none,false)
        | some addr =>
          match addr with
          | .Unbound => k (plan.target,false)
          | .Concrete _ => k (plan.target,false)
          | .Wildcard _ => k (plan.target,false)
          | .Missing _ => k (plan.target,true)
          | .Unknown => k (plan.target,false)
      else k (plan.target,false)
      else k (plan.target,false))
      (Pick (p.allow_missing = true ∧ p.kind = .Delete ∧ MissingTarget plan) yes no) := by
  obtain ⟨d,run,meaning⟩ := delete_kind p.kind
  by_cases allow : p.allow_missing = true
  case neg => rw [ite_eq_right allow,pick_false (fun h => allow h.1)];exact miss
  rw [ite_eq_left allow,run,bind_ok]
  by_cases del : d = true
  case neg => rw [ite_eq_right del,pick_false (fun h => del (meaning.mpr h.2.1))];exact miss
  rw [ite_eq_left del]
  have same : (p.allow_missing = true ∧ p.kind = .Delete ∧ MissingTarget plan) = MissingTarget plan := by
    simp [allow,meaning.mp del]
  rw [same]
  exact inspect_target (p := p) (fun t => k (t.1,t.2.2)) (fun _ => hit) (fun _ => miss)

set_option hygiene false in
macro "allow_absence" : tactic => `(tactic| (
  open_join onMiss
  refine allow_delete (plan := plan) (p := state) onMiss ?_ ?_
  · dsimp only [onMiss]
    exact known (base.push _) (launch s a plan _ (base.miss false))
  · dsimp only [onMiss]
    exact known (base.push _) (launch s a plan _ (base.miss true))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem prepare (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (inputs : PreparedInputs a m plan) :
    Gives Eq (Pending.prepare s a m plan) (Prepare s a m plan) := by
  unfold Pending.prepare Prepare
  refine known (server_domain _) (bind_fact (kind _ _) (fun k _ => ?_))
  refine known (start _ _ _ _) (bind_fact (test_result (is_malformed plan)) (fun invalid _ => ?_))
  obtain ⟨mode,run,meaning⟩ := is_batch m plan
  refine known run ?_
  open_join checks
  refine allow_join m plan mode meaning checks _ ?_
  intro allow allowed
  let p := Outer s a k invalid allow
  have operationRoom := inputs.room.1
  unfold checks
  by_cases batchMode : mode = true
  case' pos =>
    rw [ite_eq_left batchMode,pick_false (fun h => h.1 (meaning.mp batchMode))]
    have populated : ¬ IsBatch m plan → plan.operation.val ≠ [] :=
      fun no => (no (meaning.mp batchMode)).elim
  case' neg =>
    rw [ite_eq_right batchMode,empty,bind_ok]
    have notBatch := mt meaning.mpr batchMode
    by_cases blank : plan.operation.val = []
    · rw [pick_true ⟨notBatch,blank⟩,ite_eq_left (decide_eq_true blank)]
      exact known rfl (bind_fact (primary m) (fun key chosen => known rfl
        (refused _ _ (inputs.size key chosen))))
    rw [pick_false (fun h => blank h.2),ite_eq_right (mt decide_eq_true_iff.mp blank)]
    have populated : ¬ IsBatch m plan → plan.operation.val ≠ [] := fun _ => blank
  all_goals
    unfold ScreenAndRun
    refine bind_fact (screen s m plan.operation a (Domain s) false inputs.operation) ?_
    rintro (_ | refusal) _
    case some => exact ret rfl
    have startQueue : Queue a 0 0 p.tasks := Queue.empty a 0 0
    refine follow (schedule_checks s a m plan.operation none p inputs.operation startQueue
      (by simp [InSlot]) (by omega) inputs.authority.rules) ?_ (fun _ _ => rfl)
    intro state scheduled
    have base : BeforeEffects a plan.operation.val.length state := scheduled.outer inputs.authority
    obtain ⟨_,test,absent⟩ := has_missing plan.operation
    unfold AfterOuter
    rw [pick_or]
    refine known rfl (known test (pick_iff absent (fun _ => ?_) (fun _ => ?_)))
    · unfold Absent
      allow_absence
    open_join addressed
    refine inspect_target (plan := plan) (p := state) addressed ?_ ?_
    · intro _
      dsimp -zeta only [addressed,ite_true,Absent]
      allow_absence
    intro _
    simp -zeta only [addressed,Bool.false_eq_true,ite_false]
    refine pick_iff meaning (fun _ => ?_) (fun no => ?_)
    · exact bind_fact (batch s (inputs.batch base)) fun q made =>
        launch s a plan q (made.framed (inputs.batch base))
    refine follow (singular base s m plan (populated no) inputs.size inputs.operation operationRoom)
      (fun q made => known rfl (launch s a plan q (made.framed base inputs.operation inputs.target))) (fun _ _ => rfl)

#print axioms prepare

end AuthzProof.Enforcement
