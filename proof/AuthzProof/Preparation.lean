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

def Idempotent (m : descriptor.Method) (plan : request.Plan) :=
  ¬ IsBatch m plan ∧ plan.allow_missing = true ∧ (Shaped m .Update ∨ Shaped m .Delete)

def Outer (s : server.Server) (a : server.Authority) (kind : server.ReadKind) (invalid allow : Bool) :=
  {Initial a (Domain s) kind s.errors with invalid,allow_missing := allow}

def Follow (run : Update Pending → Prop) (next : Pending → Reply → Prop) (out : Reply) :=
  ∃ result, run result ∧
    match result.1 with
    | .Err e => out = .Err e
    | .Ok _ => next result.2 out

def AfterOuter (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (p : Pending) :=
  Pick (HasMissing plan.operation.val ∨ MissingTarget plan) (Absent s a plan p)
    (Pick (IsBatch m plan)
      (fun out => ∃ q, Batch p s a m plan q ∧ Launch s a plan q out)
      (Follow (Singular p s.store.catalog m plan) (Launch s a plan)))

def ScreenAndRun (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (p : Pending) (out : Reply) :=
  ∃ refusal, Screening s m plan.operation a (Domain s) false refusal ∧
    match refusal with
    | some e => out = .Err e
    | none => Follow (Scheduled s a m plan.operation none p) (AfterOuter s a m plan) out

def Prepare (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (out : Reply) :=
  ∃ k, Kind m plan.operation k ∧
  ∃ invalid : Bool, (invalid = true ↔ IsMalformed plan) ∧
  ∃ allow : Bool, (allow = true ↔ Idempotent m plan) ∧
    Pick (¬ IsBatch m plan ∧ plan.operation.val = [])
      (fun r => ∃ key, Primary m key ∧ Refused (Domain s) key r)
      (ScreenAndRun s a m plan (Outer s a k invalid allow)) out

theorem PreparedInputs.room {a m plan} (h : PreparedInputs a m plan) :
    plan.operation.val.length + 2 < UScalarTy.Usize.size ∧
      plan.operation.val.length + BatchSetup.Work plan < UScalarTy.Usize.size := by
  have live := h.live
  have cap : Storage.userEnd + 2 < UScalarTy.Usize.size := by decide
  unfold PlanResident at live
  unfold BatchSetup.Work
  omega

theorem PreparedInputs.batch {a m plan} (h : PreparedInputs a m plan)
    {p} (base : BeforeEffects a plan.operation.val.length p) :
    BatchInputs p a m plan plan.operation.val.length :=
  ⟨base,h.parent,h.items,h.itemTargets,h.size,h.authority.rules,h.room.2⟩

theorem Scheduled.outer {s a m cs k invalid allow result}
    (h : Scheduled s a m cs none (Outer s a k invalid allow) result) (fit : AuthorityFits a) :
    BeforeEffects a cs.val.length result.2 := by
  have before : Queue a 0 0 (Outer s a k invalid allow).tasks := Queue.empty a 0 0
  obtain ⟨queue,same⟩ := h.keeps before (by simp [InSlot])
  rw [Nat.zero_add] at queue
  have checks := h.checks_only (by simp [ChecksOnly,Outer,Initial])
  rw [same]
  exact ⟨queue,checks,rfl,rfl,rfl,fit.alerts,nofun⟩

theorem Follow.accepted {run next step} (h : Follow run next (.Ok step)) :
    ∃ q, run (.Ok (),q) ∧ next q (.Ok step) := by
  obtain ⟨⟨_ | _,q⟩,prior,branch⟩ := h
  · exact ⟨q,prior,branch⟩
  cases branch

theorem Prepare.resumable {s a m plan next} (h : Prepare s a m plan (.Ok (.Pending next)))
    (inputs : PreparedInputs a m plan) : Resumable next := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,bad⟩ | ⟨_,(_ | _),_,step⟩⟩ := h
  case inl => cases bad
  case some => cases step
  obtain ⟨p,schedule,work⟩ := Follow.accepted step
  have base : BeforeEffects a plan.operation.val.length p := schedule.outer inputs.authority
  rcases work with ⟨_,absent⟩ | ⟨_,⟨_,_,built,done⟩ | ⟨_,one⟩⟩
  · exact absent.resumable base
  · exact done.resumable (built.framed (inputs.batch base))
  obtain ⟨_,singular,launch⟩ := Follow.accepted one
  exact launch.resumable (singular.framed base inputs.operation inputs.target)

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
