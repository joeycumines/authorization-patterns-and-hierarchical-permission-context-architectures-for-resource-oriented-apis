module
public import AuthzProof.BatchPass
public import AuthzProof.Singular

/-! §4.3. All item results have a slot before any item is scheduled.
    A validation error is not an authorization decision; it does not
    suppress the item's remaining authorization checks. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

abbrev Decisions := Bool × Pending

def CheckCount (xs : List request.Item) := (xs.map fun it => it.checks.val.length).sum

theorem count_cons (x : request.Item) (xs : List request.Item) :
    CheckCount (x::xs) = x.checks.val.length + CheckCount xs := rfl

structure Slotted (a : server.Authority) (n cost : Nat) (p : Pending) : Prop where
  queue : Queue a n cost p.tasks
  statuses : p.statuses.val.length = n
  order : p.verdicts.val.length = n
  effects : p.effects.val.length = n
  alerts : p.alerts.val.length ≤ AlertMax
  parents : KnownParents p.parents
  opened : Opened p

theorem Slotted.more {a n v w p} (h : Slotted a n v p) (le : v ≤ w) : Slotted a n w p :=
  { h with queue := h.queue.more (Nat.le_refl _) le }

theorem Slotted.placed {a n v p} {i : Std.Usize} (h : Slotted a n v p) (lt : i.val < n) : Placed p (some i) :=
  ⟨by simpa [InSlot,h.order] using lt,by simpa [InSlot,h.statuses] using lt,by simpa [InSlot,h.effects] using lt⟩

theorem Slotted.enqueued {a n v w p q} (h : Slotted a n v p) (add : Enqueued a n w p q) :
    Slotted a n w q := by
  have opened := add.opened h.opened
  obtain ⟨queue,judged,_⟩ := add
  have same := judged.same
  exact ⟨queue,judged.statuses.trans h.statuses,judged.verdicts.trans h.order,judged.effects.trans h.effects,
    by rw [same];exact h.alerts,by rw [same];exact h.parents,opened⟩

theorem Slotted.held {a n v w p q} (h : Slotted a n v p) (add : Held a n w p q) :
    Slotted a n w q := by
  obtain ⟨queue,count,grows,same⟩ := add
  have effects := count.trans h.effects
  rw [same]
  exact ⟨queue,h.statuses,h.order,effects,h.alerts,h.parents,Nat.le_trans h.opened grows⟩

theorem Slotted.framed {a n v p} (h : Slotted a n v p) (nonempty : 0 < n) (small : v ≤ TaskMax) : Framed p := by
  refine ⟨⟨h.order.trans h.statuses.symm,.inr (h.effects.trans h.statuses.symm),?_⟩,
    fun eq => (Nat.ne_of_gt nonempty (h.effects.symm.trans eq)).elim,?_,h.parents⟩
  · rw [h.statuses];exact fun t mem => (h.queue.all t mem).valid
  · have := h.queue.size; have := h.alerts; have := call_room; omega

def Review : Option server.Status → Prop
  | none => True
  | some s => Handler.reason s.failure = .InvalidArgument ∨ Handler.reason s.failure = .NotFound

theorem review (st : Option server.Status) : Tests (server.flow.needs_screening st) (Review st) := by
  cases st with
  | none => exact ⟨true,rfl,by simp [Review]⟩
  | some s =>
    unfold Review server.flow.needs_screening server.Status.code
    simp only [Handler.status_reason,bind_ok]
    cases Handler.reason s.failure <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

def MarkItem (p : Pending) (i : Std.Usize) (e : server.Status) :=
  {p with statuses := p.statuses.set i (some e)}

theorem Slotted.mark {a n cost p} (h : Slotted a n cost p) (i : Std.Usize) (e : server.Status) :
    Slotted a n cost (MarkItem p i e) :=
  ⟨h.queue,by simpa [MarkItem] using h.statuses,h.order,h.effects,h.alerts,h.parents,h.opened⟩

def ScheduleItem (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (i : Std.Usize) (it : request.Item) (p : Pending) (out : Sum Pending Decisions) :=
  ∃ status, p.statuses.val[i.val]? = some status ∧
    Pick (Review status)
      (fun result => ∃ u, Scheduled s a m it.address it.hidden it.checks (some i) p u ∧
        match u.1 with
        | .Ok _ => result = .inl u.2
        | .Err e => result = if u.2.partial then .inl (MarkItem u.2 i ((OperationFallback u.2).getD e)) else .inr (false,u.2))
      (· = .inl p) out

def ScheduleItems (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (p : Pending) :=
  Pass (ScheduleItem s a m) (fun q => (· = (true,q))) 0 plan.items.val p

theorem ScheduleItem.keeps {s a m i it p result n cost}
    (step : ScheduleItem s a m i it p result) (prior : Slotted a n cost p) (lt : i.val < n) :
    Slotted a n (cost+2*it.checks.val.length) (Sum.elim id Prod.snd result) := by
  obtain ⟨_,_,⟨_,⟨r,q⟩,h,same⟩ | ⟨_,rfl⟩⟩ := step
  · have post := prior.enqueued (h.keeps prior.queue (by simpa [InSlot] using lt))
    cases r with
    | Ok _ => cases same;exact post
    | Err e =>
      simp only at same
      split at same <;> cases same
      · exact post.mark _ _
      exact post
  exact prior.more (Nat.le_add_right ..)

theorem schedule_item (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) {p cost} (prior : Slotted a plan.items.val.length cost p)
    {i j : Std.Usize} {it} (atItem : plan.items.val[i.val]? = some it)
    (inc : j.val = i.val+1) (inputs : ∀ c ∈ it.checks.val, CheckInput c)
    (rules : a.rules.val.length ≤ Storage.userEnd)
    (room : cost + 2*it.checks.val.length < UScalarTy.Usize.size) :
    Gives (PassView Prod.mk (id : Decisions → Decisions) j)
      (Pending.schedule_items_loop.body s a m plan p i) (ScheduleItem s a m i it p) := by
  obtain ⟨lt,element⟩ := List.getElem?_eq_some_iff.mp atItem
  have test : i < alloc.vec.Vec.len plan.items := ShapeBound.below.mpr lt
  have valid : i.val < p.statuses.val.length := by rw [prior.statuses];exact lt
  obtain ⟨b,run,meaning⟩ := review p.statuses.val[i.val]
  unfold Pending.schedule_items_loop.body ScheduleItem
  simp only [test,ite_true,ShapeBound.index_eq _ _ valid,ShapeBound.index_eq _ _ lt,element,
    alloc.vec.Vec.deref_eq,run,bind_ok,advance_known i j inc,List.getElem?_eq_getElem valid,
    Option.some.injEq,exists_eq_left']
  refine pick_iff meaning (fun _ => ?_) (fun _ => ret .more)
  refine bind_fact (schedule_checks s a m _ _ _ _ _ inputs (prior.placed lt) prior.queue
    (by simpa [InSlot] using lt) room rules prior.opened) ?_
  rintro ⟨r,q⟩ done
  cases r with
  | Ok _ => exact ret .more
  | Err e =>
    have sl := prior.enqueued (done.keeps prior.queue (by simpa [InSlot] using lt))
    dsimp only
    by_cases mode : q.partial = true
    · have left : i.val < q.statuses.val.length := by rw [sl.statuses];exact lt
      rw [ite_eq_left mode, ite_eq_left mode]
      simp only [operation_fallback, bind_ok]
      cases OperationFallback q with
      | none =>
        simp only [Option.getD_none, alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq,
          Slice.index_mut_usize_of_lt _ _ left, bind_ok, MarkItem]
        exact ret .more
      | some fb =>
        simp only [Option.getD_some, alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq,
          Slice.index_mut_usize_of_lt _ _ left, bind_ok, MarkItem]
        exact ret .more
    · rw [ite_eq_right mode, ite_eq_right mode]
      exact ret .stop

theorem schedule_items (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) {p cost} (start : Slotted a plan.items.val.length cost p)
    (inputs : ∀ it ∈ plan.items.val, ∀ c ∈ it.checks.val, CheckInput c)
    (rules : a.rules.val.length ≤ Storage.userEnd)
    (room : cost + 2*CheckCount plan.items.val < UScalarTy.Usize.size) :
    Gives Eq (Pending.schedule_items p s a m plan) (ScheduleItems s a m plan p) ∧
      ∀ r, ScheduleItems s a m plan p r →
        Slotted a plan.items.val.length (cost + 2*CheckCount plan.items.val) r.2 := by
  let n := plan.items.val.length
  let total := cost + 2*CheckCount plan.items.val
  let inv := fun (_ : Nat) xs w => ∃ k, k + 2*CheckCount xs ≤ total ∧ Slotted a n k w
  let body := fun x : Pending × Std.Usize => Pending.schedule_items_loop.body s a m plan x.1 x.2
  suffices law : PassLaw plan.items Prod.mk id body (ScheduleItem s a m) (fun q => (· = (true,q)))
      inv (fun r => Slotted a n total r.2) by
    exact law.exact p ⟨cost,Nat.le_refl _,start⟩ plan.items.bound
  constructor
  · rintro w i last ⟨k,le,prior⟩
    have stop : ¬ i < alloc.vec.Vec.len plan.items :=
      mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
    constructor
    · simp only [body,Pending.schedule_items_loop.body,stop,ite_false]
      exact ret rfl
    rintro _ rfl;exact prior.more le
  rintro w i j x xs atX inc ⟨k,le,prior⟩
  rw [count_cons] at le
  have lt := (List.getElem?_eq_some_iff.mp atX).1
  change total < _ at room
  exact ⟨schedule_item s a m plan prior atX inc (inputs _ (List.mem_of_getElem? atX)) rules (by omega),
    fun t h => ⟨k+2*x.checks.val.length,by omega,h.keeps prior lt⟩,
    fun r h => (h.keeps prior lt).more (by omega)⟩

#print axioms schedule_items
end AuthzProof.Enforcement
