module
public import AuthzProof.BatchRows
public import AuthzProof.BatchSlots

/-! After screening every item, schedule outstanding authorizations,
    then the rows that decide between a missing resource and a wrong request,
    then any Create collisions, then the host's indexed outcome. A
    partial outcome is itself an obligation, not authority to mutate. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement.BatchSetup
open Gives SchemaRules Grants

/-- The checks of the items, the rows that have to be there, the destinations and the host's outcome. -/
def Work (plan : request.Plan) :=
  2*CheckCount plan.items.val + RowWork plan + plan.items.val.length + 1

structure ReadyForItems (b : BatchSetup) (cost : Nat) : Prop where
  base : BeforeEffects b.authority cost b.initial
  nonempty : 0 < b.plan.items.val.length
  operation : ∀ x ∈ b.plan.operation.val, CheckInput x
  checks : ∀ it ∈ b.plan.items.val, ∀ x ∈ it.checks.val, CheckInput x
  named : ∀ it ∈ b.plan.items.val, ∀ n, it.address = some (.Concrete n) → Canonical n
  key : Primary b.method b.key
  size : KeyFits b.method
  rules : b.authority.rules.val.length ≤ Storage.userEnd
  space : cost + Work b.plan ≤ TaskMax

def AddPartial (b : BatchSetup) (p : Pending) :=
  Pick (p.partial = true)
    (fun q => ∃ ts : Tasks, ts.val = p.tasks.val ++ [TaskFor .PartialBatch b.denial] ∧
      q = {p with tasks := ts})
    (· = p)

def AfterScheduling (b : BatchSetup) (answer : Decisions) (out : Pending) :=
  if answer.1 then
    ∃ r, RequestsResources b.server b.authority b.method b.plan b.region b.denial answer.2 r ∧
    ∃ q, Pick (b.method.address = none ∨ Shaped b.method .BatchCreate)
      (Destinations b.server.store.catalog b.method b.plan r) (· = r) q ∧
      b.AddPartial q out
  else out = b.deferred answer.2

def Finish (b : BatchSetup) (v : Slots) (out : Pending) :=
  ∃ result, ScheduleItems b.server b.authority b.method b.plan (b.frame v) result ∧
    b.AfterScheduling result out

def NonemptyBatch (b : BatchSetup) :=
  Pass b.Turn b.Finish 0 b.plan.items.val b.start

theorem AddPartial.framed {b p out} {n cost} (step : AddPartial b p out)
    (h : Slotted b.authority n cost p) (ne : 0 < n) (small : cost+1 ≤ TaskMax) : Framed out := by
  rcases step with ⟨_,ts,append,rfl⟩ | ⟨_,rfl⟩
  · have valid : Queued b.authority n (cost+1) (TaskFor .PartialBatch b.denial) :=
      ⟨⟨by simp [TaskFor],by simp [TaskFor],by simp [TaskFor]⟩,Nat.zero_le _,by simp [TaskFor]⟩
    exact (Slotted.enqueued (q := {p with tasks := ts}) h ⟨h.queue.add valid append,.refl _,by simp [append]⟩).framed ne small
  exact h.framed ne (by omega)

theorem after_framed {b : BatchSetup} {cost} (ready : ReadyForItems b cost)
    {answer out} (prior : Slotted b.authority b.plan.items.val.length
      (cost + 2*CheckCount b.plan.items.val) answer.2)
    (step : AfterScheduling b answer out) : Framed out := by
  have room := ready.space
  unfold Work at room
  have := call_room
  unfold AfterScheduling at step
  split at step
  · obtain ⟨r,rows,q,⟨_,places⟩ | ⟨_,rfl⟩,done⟩ := step
    all_goals have read := (request_resources b.server b.authority b.method b.plan b.region b.denial prior ready.size
      ready.operation ready.checks (by omega)).2 _ rows
    · have post := (batch_destinations b.server.store.catalog b.method b.plan read ready.size ready.checks ready.named
        (by omega)).2 q places
      exact done.framed post ready.nonempty (by omega)
    exact done.framed read ready.nonempty (by omega)
  subst out
  have valid := prior.framed ready.nonempty (by omega)
  exact ⟨⟨valid.aligned.order,valid.aligned.effects,valid.aligned.tasks⟩,valid.slots,valid.alerts,valid.parents⟩

def AddPartialCall (b : BatchSetup) (q : Pending) :=
  do
    if q.partial then
      let t ← server.flow.Task.new .PartialBatch b.denial
      let ts ← alloc.vec.Vec.push q.tasks t
      Result.ok (ControlFlow.done (α := Cursor) (pack {q with tasks := ts}))
    else Result.ok (ControlFlow.done (α := Cursor) (pack q))

theorem add_partial {b : BatchSetup} {q : Pending} (room : q.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives (EndsAt pack) (b.AddPartialCall q) (b.AddPartial q) := by
  unfold AddPartialCall AddPartial
  exact pick (fun _ => known rfl (bind_fact (append_result _ _ room) (fun _ _ => ret rfl)))
    (fun _ => ret rfl)

/-- The step after both calls is written once in each branch. -/
private theorem destined {α β : Type} (made : Result α) (created : Result Bool) (state : α) (rest : α → Result β)
    {shapeless : Bool} :
    (if shapeless then made >>= rest
      else created >>= fun yes => if yes then made >>= rest else rest state) =
      (if shapeless then made else created >>= fun yes => if yes then made else .ok state) >>= rest := by
  cases shapeless
  · simp only [Bool.false_eq_true,ite_false,bind_assoc]
    exact congrArg (Bind.bind created) (funext fun yes => by cases yes <;> rfl)
  · rfl

set_option maxHeartbeats 1400000 in
theorem finish {b cost} (ready : ReadyForItems b cost)
    {v : Slots} {i : Std.Usize} (last : i.val = b.plan.items.val.length)
    (size : Sized i.val v) :
    Gives (EndsAt pack) (b.body (cursor v i)) (b.Finish v) ∧
      ∀ q, b.Finish v q → Framed q := by
  have stop : ¬ i < alloc.vec.Vec.len b.plan.items :=
    mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
  have prior : Slotted b.authority b.plan.items.val.length cost (b.frame v) :=
    ⟨ready.base.queue.more (Nat.zero_le _) (Nat.le_refl _),size.status.trans last,
      size.order.trans last,size.effects.trans last,ready.base.alerts,ready.base.parents,ready.base.opened⟩
  have cap := ready.space
  unfold Work at cap
  have := call_room
  obtain ⟨run,safe⟩ := schedule_items b.server b.authority b.method b.plan prior
    ready.checks ready.rules (by omega)
  refine ⟨?_,?_⟩
  · dsimp only [body,cursor]
    unfold Pending.schedule_batch_loop.body
    open_join itemCount
    have reached : ¬ i < itemCount := stop
    rw [ite_eq_right reached]
    unfold Finish
    refine bind_fact run ?_
    rintro ⟨flag,state⟩ outcome
    have staged := safe _ outcome
    cases flag with
    | false => exact ret rfl
    | true =>
      have bound := staged.queue.size
      dsimp only at bound
      obtain ⟨asks,asked⟩ := request_resources b.server b.authority b.method b.plan b.region b.denial staged ready.size
        ready.operation ready.checks (by omega)
      conv => arg 3;ext; simp only [AfterScheduling,ite_true]
      have join (q : Pending) (room : q.tasks.val.length+1 < UScalarTy.Usize.size) :
          Gives (EndsAt pack) (b.AddPartialCall q) (b.AddPartial q) := add_partial room
      dsimp only
      rw [ite_eq_left rfl]
      refine bind_fact asks (fun read rows => ?_)
      have readable := asked read rows
      have sized := readable.queue.size
      obtain ⟨dest,destReady⟩ := batch_destinations b.server.store.catalog b.method b.plan readable
        ready.size ready.checks ready.named (by omega)
      have places : Gives Eq (if core.option.Option.is_none b.method.address
          then Pending.batch_destinations read b.server.store.catalog b.method b.plan
          else do
            let created ← descriptor.Method.is_standard b.method .BatchCreate
            if created then Pending.batch_destinations read b.server.store.catalog b.method b.plan
            else Result.ok read)
          (Pick (b.method.address = none ∨ Shaped b.method .BatchCreate)
            (Destinations b.server.store.catalog b.method b.plan read) (· = read)) := by
        obtain ⟨created,check,meaning⟩ := shaped b.method .BatchCreate
        rw [pick_or]
        exact pick_iff (by cases b.method.address <;> simp [core.option.Option.is_none]) (fun _ => dest)
          (fun _ => known check (pick_iff meaning (fun _ => dest) (fun _ => ret rfl)))
      refine via (y := _ >>= b.AddPartialCall) ?_ (bind_fact places (fun q made => join q ?_))
      · exact destined (read.batch_destinations b.server.store.catalog b.method b.plan) _ read b.AddPartialCall
      rcases made with ⟨_,h⟩ | ⟨_,rfl⟩
      · have := (destReady q h).queue.size;omega
      · omega
  · rintro q ⟨answer,schedule,result⟩
    exact after_framed ready (safe _ schedule) result

theorem screened {b cost} (ready : ReadyForItems b cost) :
    Gives (fun result value => result = pack value)
      (loop b.body (cursor b.start ⟨0,by decide⟩)) b.NonemptyBatch ∧
      ∀ q, b.NonemptyBatch q → Framed q := by
  have startSize : Sized 0 b.start :=
    ⟨List.length_eq_zero_iff.mpr ready.base.effects,List.length_eq_zero_iff.mpr ready.base.statuses,
      List.length_eq_zero_iff.mpr ready.base.order⟩
  suffices law : PassLaw b.plan.items cursor pack b.body b.Turn b.Finish
      (fun i _ => Sized i) Framed by
    exact law.exact b.start startSize b.plan.items.bound
  refine ⟨fun _ _ => finish ready,?_⟩
  intro v i j it xs atItem inc size
  exact ⟨turn b atItem inc size (ready.checks it (List.mem_of_getElem? atItem)) (ready.size _ ready.key),
    fun _ h => h.more size inc,fun _ h => h.stop size ready.base (by have := ready.space;omega)⟩

#print axioms screened
end AuthzProof.Enforcement.BatchSetup
