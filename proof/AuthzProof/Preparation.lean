module
public import AuthzProof.Launch

/-! Contract for turning a bound plan into an interceptor response.
    Distinguish a missing *addressed* delete from a missing independent
    permission. Neither skips the outstanding outer checks. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

/-- The outer and item vectors already exist together in a successful
    binding. Charge only one byte per occupied check or item slot. -/
def PlanResident (plan : request.Plan) :=
  plan.operation.val.length + CheckCount plan.items.val + plan.items.val.length ≤ Storage.userEnd

structure PreparedInputs (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) : Prop where
  authority : AuthorityFits a
  size : KeyFits m
  operation : ∀ c ∈ plan.operation.val, CheckInput c
  items : ∀ it ∈ plan.items.val, ∀ c ∈ it.checks.val, CheckInput c
  parent : ∀ c, plan.parent = some c → CheckInput c
  target : ∀ n, plan.target = some (.Concrete n) → Canonical n
  itemTargets : ∀ it ∈ plan.items.val, ∀ n, it.address = some (.Concrete n) → Canonical n
  live : PlanResident plan

/-- §4.2 rule 9. A standard method says so with its flag. A custom method declares an upsert by its requirements. -/
def Idempotent (m : descriptor.Method) (plan : request.Plan) :=
  if m.address = none then DeclaresUpsert plan.operation
    else plan.allow_missing = true ∧ (Shaped m .Update ∨ Shaped m .Delete)

theorem allows_missing (m : descriptor.Method) (plan : request.Plan) : Tests (server.flow.allows_missing m plan) (Idempotent m plan) := by
  unfold server.flow.allows_missing Idempotent
  cases addr : m.address with
  | none => simpa [core.option.Option.is_none] using declares_upsert plan.operation
  | some _ =>
    obtain ⟨u,update,hu⟩ := shaped m .Update
    obtain ⟨d,delete,hd⟩ := shaped m .Delete
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,reduceCtorEq,update,delete,
      bind_ok,← hu,← hd]
    cases plan.allow_missing <;> cases u <;> exact ⟨_,rfl,by simp⟩

def Outer (s : server.Server) (a : server.Authority) (kind : server.ReadKind) (invalid allow : Bool) :=
  {Initial a (Domain s) kind s.errors with invalid,allow_missing := allow}

def Follow (run : Update Pending → Prop) (next : Pending → Reply → Prop) (out : Reply) :=
  ∃ result, run result ∧
    match result.1 with
    | .Err e => out = .Err e
    | .Ok _ => next result.2 out

def AfterOuter (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (p : Pending) :=
  Follow (Aim s a m plan p) (fun q => Launch s a {q with plan := some plan})

def ScreenAndRun (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (p : Pending) (out : Reply) :=
  ∃ refusal, Screening s m plan.operation a (Domain s) false refusal ∧
    match refusal with
    | some e => out = .Err e
    | none => Follow (Scheduled s a m plan.target plan.hidden plan.operation none p) (AfterOuter s a m plan) out

def Prepare (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (out : Reply) :=
  ∃ k, Kind m plan.operation k ∧
  ∃ invalid : Bool, (invalid = true ↔ IsMalformed plan) ∧
  ∃ allow : Bool, (allow = true ↔ Idempotent m plan) ∧
    Pick (¬ IsBatch m plan ∧ plan.operation.val = [])
      (fun r => ∃ key, Primary m key ∧ Refused (Domain s) key r)
      (ScreenAndRun s a m plan (Outer s a k invalid allow)) out

/-- The work that the operation's own checks can add. -/
def CheckWork (plan : request.Plan) := 2*plan.operation.val.length

/-- The same, with the rows that have to be there for the operation. -/
def OuterWork (plan : request.Plan) := CheckWork plan + (plan.operation.val.length+1)

theorem PreparedInputs.room {a m plan} (h : PreparedInputs a m plan) :
    OuterWork plan + 2 ≤ TaskMax ∧ OuterWork plan + BatchSetup.Work plan ≤ TaskMax := by
  have live := h.live
  have cap : 4 ≤ Storage.userEnd := by decide
  unfold PlanResident at live
  unfold BatchSetup.Work RowWork OuterWork CheckWork TaskMax
  omega

theorem PreparedInputs.batch {a m plan} (h : PreparedInputs a m plan)
    {p} (base : BeforeEffects a (OuterWork plan) p) : BatchInputs p a m plan (OuterWork plan) :=
  ⟨base,h.operation,h.parent,h.items,h.itemTargets,h.size,h.authority.rules,h.room.2⟩

theorem Scheduled.outer {s a m target hidden cs k invalid allow result}
    (h : Scheduled s a m target hidden cs none (Outer s a k invalid allow) result) (fit : AuthorityFits a) :
    BeforeEffects a (2*cs.val.length) result.2 := by
  have before : Queue a 0 0 (Outer s a k invalid allow).tasks := Queue.empty a 0 0
  obtain ⟨queue,judged,_⟩ := h.keeps before (by simp [InSlot])
  rw [Nat.zero_add] at queue
  have checks := h.checks_only (by simp [ChecksOnly,Outer,Initial])
  have same := judged.same
  refine ⟨queue,checks,List.length_eq_zero_iff.mp judged.effects,List.length_eq_zero_iff.mp judged.statuses,
    List.length_eq_zero_iff.mp judged.verdicts,?_,?_,?_⟩
  · rw [same]; exact fit.alerts
  · rw [same]; nofun
  · unfold Opened; rw [same]; exact Nat.zero_le _

/-- The checks of the operation change nothing about how the items of a batch are bound. -/
theorem Scheduled.whole {s a m target hidden cs k invalid allow result}
    (h : Scheduled s a m target hidden cs none (Outer s a k invalid allow) result) : result.2.batch = none := by
  rw [(h.keeps (Queue.empty a 0 0) (by simp [InSlot])).2.1.same]; rfl

theorem Follow.accepted {run next step} (h : Follow run next (.Ok step)) :
    ∃ q, run (.Ok (),q) ∧ next q (.Ok step) := by
  obtain ⟨⟨_ | _,q⟩,prior,branch⟩ := h
  · exact ⟨q,prior,branch⟩
  cases branch

theorem Aim.framed {s a m plan p q} (h : Aim s a m plan p (.Ok (),q)) (base : BeforeEffects a (CheckWork plan) p)
    (inputs : PreparedInputs a m plan) : Framed q := by
  have small : OuterWork plan ≤ TaskMax := by have := inputs.room.1;omega
  obtain ⟨r,told,h⟩ := h
  have baseR : BeforeEffects a (CheckWork plan) r := told.before base
  rcases h with ⟨_,_,built,eq⟩ | ⟨_,t,survey,⟨_,eq⟩ | ⟨_,one⟩⟩
  · cases eq; exact built.framed (inputs.batch (baseR.more (by unfold OuterWork; omega)))
  · cases eq; exact (survey.before baseR).sole small _
  · exact one.framed (survey.before baseR) inputs.room.1 inputs.operation inputs.target

theorem Prepare.resumable {s a m plan next} (h : Prepare s a m plan (.Ok (.Pending next)))
    (inputs : PreparedInputs a m plan) : Resumable next := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,bad⟩ | ⟨_,(_ | _),_,step⟩⟩ := h
  case inl => cases bad
  case some => cases step
  obtain ⟨p,schedule,work⟩ := Follow.accepted step
  obtain ⟨q,aimed,launch⟩ := Follow.accepted work
  exact launch.resumable ((aimed.framed (schedule.outer inputs.authority) inputs).with_plan plan)

theorem follow {x : Result (Update Pending)} {run next} {g : Update Pending → Result Reply}
    (law : Gives Eq x run)
    (on : ∀ p, run (.Ok (),p) → Gives Eq (g (.Ok (),p)) (next p))
    (off : ∀ e p, g (.Err e,p) = .ok (.Err e)) :
    Gives Eq (x >>= g) (Follow run next) := by
  unfold Follow
  refine bind_fact law ?_
  rintro ⟨_ | e,p⟩ input
  · exact on p input
  rw [off];exact ret rfl

#print axioms Prepare.resumable
end AuthzProof.Enforcement
