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

/-- An unbindable item of a partial batch can never pass, so a hidden name on that same item ends it as an unknown name would. -/
def MaskUnboundItem (m : descriptor.Method) (fallback : Option server.Status) (i : Std.Usize) (it : request.Item) (p : Pending) :
    Pending → Prop :=
  Pick ((∃ o, p.statuses.val[i.val]? = some o ∧ Faulty o) ∧ ItemUnbound it)
    (Pick ((VerdictOf p (some i)).concealed = true)
      (fun q => match (VerdictOf p (some i)).reason with
        | none => q = p
        | some d => q = MarkItem p i (fallback.getD d))
      (Pick (ItemHidesMissing m it)
        (· = MarkItem p i (fallback.getD (Handler.absent p.domain)))
        (· = p)))
    (· = p)

def MaskUnboundTurn (m : descriptor.Method) (fallback : Option server.Status) (i : Std.Usize) (it : request.Item) (p : Pending)
    (out : Sum Pending Pending) : Prop :=
  ∃ q, MaskUnboundItem m fallback i it p q ∧ out = .inl q

def MaskUnboundItems (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Pending → Prop :=
  Pass (MaskUnboundTurn m (OperationFallback p)) (fun x y => y = x) 0 plan.items.val p

theorem MaskUnboundItem.judged {m fb i it p q} (h : MaskUnboundItem m fb i it p q) : Judged p q := by
  rcases h with ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨_, rfl⟩
  · cases hr : (VerdictOf p (some i)).reason with
    | none => rw [hr] at h; subst h; exact .refl _
    | some d => rw [hr] at h; subst h; exact ⟨rfl, rfl, by simp [MarkItem]⟩
  · exact ⟨rfl, rfl, by simp [MarkItem]⟩
  · exact .refl _
  · exact .refl _

theorem MaskUnboundItem.slotted {a n cost m fb i it p q} (prior : Slotted a n cost p) (h : MaskUnboundItem m fb i it p q) :
    Slotted a n cost q := by
  rcases h with ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨_, rfl⟩
  · cases hr : (VerdictOf p (some i)).reason with
    | none => rw [hr] at h; subst h; exact prior
    | some d => rw [hr] at h; subst h; exact prior.mark i _
  · exact prior.mark i _
  · exact prior
  · exact prior

theorem MaskUnboundItems.judged {m plan p q} (h : MaskUnboundItems m plan p q) : Judged p q := by
  suffices go : ∀ {n xs x y}, Pass (MaskUnboundTurn m (OperationFallback p)) (fun a b => b = a) n xs x y → Judged x y from go h
  intro n xs x y h
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
  | more _ step _ ih =>
    obtain ⟨_, one, e⟩ := step
    cases e
    exact one.judged.trans ih

theorem MaskUnboundItems.slotted {a n cost m plan p q} (prior : Slotted a n cost p) (h : MaskUnboundItems m plan p q) :
    Slotted a n cost q := by
  suffices go : ∀ {k xs x y}, Pass (MaskUnboundTurn m (OperationFallback p)) (fun a b => b = a) k xs x y → Slotted a n cost x → Slotted a n cost y from
    go h prior
  intro k xs x y h
  induction h with
  | endAt e => cases e; exact id
  | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
  | more _ step _ ih =>
    obtain ⟨_, one, e⟩ := step
    cases e
    exact fun s => ih (one.slotted s)

private theorem choose_fallback (fb : Option server.Status) (st : server.Status) :
    server.flow.choose_fallback fb st = .ok (fb.getD st) := by
  cases fb with
  | none => rfl
  | some op => simp [server.flow.choose_fallback, Handler.statusClone]

private theorem mask_unbound_item {a n cost} (m : descriptor.Method) (fb : Option server.Status) {p : Pending}
    (prior : Slotted a n cost p) {i : Std.Usize} (lt : i.val < n) (it : request.Item) :
    Gives Eq (Pending.mask_unbound_item p m it i fb) (MaskUnboundItem m fb i it p) := by
  have ltS : i.val < p.statuses.val.length := by rw [prior.statuses]; exact lt
  have ltV : i.val < p.verdicts.val.length := by rw [prior.order]; exact lt
  have atS := List.getElem?_eq_getElem ltS
  have atV := List.getElem?_eq_getElem ltV
  obtain ⟨w, wrun, wmeans⟩ := is_invalid p.statuses.val[i.val]
  obtain ⟨u, urun, umeans⟩ := item_unbound it
  obtain ⟨h, hrun, hmeans⟩ := item_hides_missing m it
  unfold Pending.mask_unbound_item MaskUnboundItem
  simp only [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq, Slice.index_usize_of_lt p.statuses i ltS, wrun, bind_ok]
  cases w with
  | false =>
    have no : ¬ ((∃ o, p.statuses.val[i.val]? = some o ∧ Faulty o) ∧ ItemUnbound it) := by
      simp [atS, ← wmeans]
    simp only [Bool.false_eq_true, ite_false]
    rw [pick_false no]; exact ret rfl
  | true =>
    simp only [ite_true, urun, bind_ok]
    cases u with
    | false =>
      have no : ¬ ((∃ o, p.statuses.val[i.val]? = some o ∧ Faulty o) ∧ ItemUnbound it) := by
        simp [← umeans]
      simp only [Bool.false_eq_true, ite_false]
      rw [pick_false no]; exact ret rfl
    | true =>
      have yes : (∃ o, p.statuses.val[i.val]? = some o ∧ Faulty o) ∧ ItemUnbound it :=
        ⟨⟨_, atS, wmeans.mp rfl⟩, umeans.mp rfl⟩
      simp only [ite_true]
      rw [pick_true yes]
      simp only [Slice.index_usize_of_lt p.verdicts i ltV, verdict_is_concealed, bind_ok, VerdictOf, atV, Option.getD_some]
      refine pick (fun _ => ?_) (fun _ => ?_)
      · simp only [verdict_cause, bind_ok]
        cases p.verdicts.val[i.val].reason with
        | none => exact ret rfl
        | some d =>
          simp only [Handler.statusClone, choose_fallback, bind_ok, alloc.vec.Vec.index_mut_usize_eq,
            alloc.vec.Vec.deref_eq, Slice.index_mut_usize_of_lt p.statuses i ltS, MarkItem]
          exact ret rfl
      · simp only [hrun, bind_ok]
        refine pick_iff hmeans (fun _ => ?_) (fun _ => ret rfl)
        simp only [alloc.string.String.deref, alloc.string.String.as_str, Handler.missing, choose_fallback, bind_ok,
          alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq, Slice.index_mut_usize_of_lt p.statuses i ltS, MarkItem]
        exact ret rfl

theorem mask_unbound_items {a cost} (m : descriptor.Method) (plan : request.Plan) {p : Pending}
    (start : Slotted a plan.items.val.length cost p) :
    Gives Eq (Pending.mask_unbound_items p m plan) (MaskUnboundItems m plan p) := by
  unfold Pending.mask_unbound_items MaskUnboundItems
  simp only [operation_fallback, bind_ok]
  let fb := OperationFallback p
  let inv := fun (_ : Nat) (_ : List request.Item) (x : Pending) => Slotted a plan.items.val.length cost x
  have law : PassLaw plan.items Prod.mk id (fun x => Pending.mask_unbound_items_loop.body m plan fb x.1 x.2)
      (MaskUnboundTurn m fb) (fun x y => y = x) inv (Slotted a plan.items.val.length cost) := by
    constructor
    · rintro x i last prior
      have stop : ¬ i < alloc.vec.Vec.len plan.items :=
        mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
      exact ⟨by simp only [Pending.mask_unbound_items_loop.body, stop, ite_false]; exact ret rfl, fun _ e => e ▸ prior⟩
    rintro x i j it xs atX inc prior
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atX
    have test : i < alloc.vec.Vec.len plan.items := ShapeBound.below.mpr lt
    refine ⟨?_, fun _ ⟨_, one, e⟩ => by cases e; exact one.slotted prior, fun _ ⟨_, _, bad⟩ => by cases bad⟩
    unfold MaskUnboundTurn
    simp only [Pending.mask_unbound_items_loop.body, test, ite_true, index_known atX, bind_ok]
    exact bind_fact (mask_unbound_item m fb prior lt it) (fun _ _ => known (advance_known i j inc) (ret .more))
  exact (law.exact p start plan.items.bound).1

def AfterScheduling (b : BatchSetup) (answer : Decisions) (out : Pending) :=
  if answer.1 then
    ∃ m0, Pick (answer.2.partial = true) (MaskUnboundItems b.method b.plan answer.2) (· = answer.2) m0 ∧
    ∃ r, RequestsResources b.server b.authority b.method b.plan b.region b.denial m0 r ∧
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
  · obtain ⟨m0, masked, r, rows, q, ⟨_, places⟩ | ⟨_, rfl⟩, done⟩ := step
    all_goals have pre : Slotted b.authority b.plan.items.val.length (cost + 2*CheckCount b.plan.items.val) m0 :=
      masked.elim (fun h => h.2.slotted prior) (fun h => h.2 ▸ prior)
    all_goals have read := (request_resources b.server b.authority b.method b.plan b.region b.denial pre ready.size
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
      conv => arg 3;ext; simp only [AfterScheduling,ite_true]
      dsimp only
      rw [ite_eq_left rfl]
      have masked : Gives Eq (if state.partial then Pending.mask_unbound_items state b.method b.plan else Result.ok state)
          (Pick (state.partial = true) (MaskUnboundItems b.method b.plan state) (· = state)) :=
        pick (fun _ => mask_unbound_items b.method b.plan staged) (fun _ => ret rfl)
      let afterMask : Pending → Result (ControlFlow Cursor _) := fun m0 => do
        let self2 ← Pending.request_resources m0 b.server b.authority b.method b.plan b.region b.denial
        let self3 ←
          if core.option.Option.is_none b.method.address then
            Pending.batch_destinations self2 b.server.store.catalog b.method b.plan
          else do
            let b15 ← descriptor.Method.is_standard b.method .BatchCreate
            if b15 then Pending.batch_destinations self2 b.server.store.catalog b.method b.plan
            else Result.ok self2
        b.AddPartialCall self3
      refine via (y := (if state.partial then Pending.mask_unbound_items state b.method b.plan else Result.ok state) >>= afterMask)
        (by cases state.partial <;> simp [afterMask, AddPartialCall, pack, destined]) (bind_fact masked (fun m0 hmask => ?_))
      dsimp only [afterMask]
      clear afterMask
      have pre : Slotted b.authority b.plan.items.val.length (cost + 2*CheckCount b.plan.items.val) m0 :=
        hmask.elim (fun h => h.2.slotted staged) (fun h => h.2 ▸ staged)
      have bound := pre.queue.size
      obtain ⟨asks,asked⟩ := request_resources b.server b.authority b.method b.plan b.region b.denial pre ready.size
        ready.operation ready.checks (by omega)
      have join (q : Pending) (room : q.tasks.val.length+1 < UScalarTy.Usize.size) :
          Gives (EndsAt pack) (b.AddPartialCall q) (b.AddPartial q) := add_partial room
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
