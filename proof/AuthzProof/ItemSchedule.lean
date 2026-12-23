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
  order : p.failed_at.val.length = n
  effects : p.effects.val.length = n
  alerts : p.alerts.val.length + 1 < UScalarTy.Usize.size
  parents : KnownParents p.parents

theorem Slotted.more {a n v w p} (h : Slotted a n v p) (le : v ≤ w) : Slotted a n w p :=
  { h with queue := h.queue.more (Nat.le_refl _) le }

theorem Slotted.enqueued {a n v w p q} (h : Slotted a n v p) (add : Enqueued a n w p q) :
    Slotted a n w q := by
  rw [add.2]
  exact ⟨add.1,h.statuses,h.order,h.effects,h.alerts,h.parents⟩

theorem Slotted.framed {a n v p} (h : Slotted a n v p) (nonempty : 0 < n) : Framed p := by
  refine ⟨⟨h.order.trans h.statuses.symm,.inr (h.effects.trans h.statuses.symm),?_⟩,
    fun eq => (Nat.ne_of_gt nonempty (h.effects.symm.trans eq)).elim,h.alerts,h.parents⟩
  rw [h.statuses];exact fun t mem => (h.queue.all t mem).valid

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

def MarkFirst (p : Pending) (i : Std.Usize) (e : server.Status) :=
  {p with statuses := p.statuses.set i (some e),failed_at := p.failed_at.set i ⟨0,by decide⟩}

def ScheduleItem (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (i : Std.Usize) (it : request.Item) (p : Pending) (out : Sum Pending Decisions) :=
  ∃ status, p.statuses.val[i.val]? = some status ∧
    Pick (Review status)
      (fun result => ∃ u, Scheduled s a m it.checks (some i) p u ∧
        match u.1 with
        | .Ok _ => result = .inl u.2
        | .Err e => result = if u.2.partial then .inl (MarkFirst u.2 i e) else .inr (false,u.2))
      (· = .inl p) out

def ScheduleItems (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (p : Pending) :=
  Pass (ScheduleItem s a m) (fun q => (· = (true,q))) 0 plan.items.val p

theorem ScheduleItem.keeps {s a m i it p result n cost}
    (step : ScheduleItem s a m i it p result) (prior : Slotted a n cost p) (lt : i.val < n) :
    Slotted a n (cost+it.checks.val.length) (Sum.elim id Prod.snd result) := by
  obtain ⟨_,_,⟨_,⟨r,q⟩,h,same⟩ | ⟨_,rfl⟩⟩ := step
  · have post := prior.enqueued (h.keeps prior.queue (by simpa [InSlot] using lt))
    cases r with
    | Ok _ => cases same;exact post
    | Err e =>
      simp only at same
      split at same <;> cases same
      · exact ⟨post.queue,by simpa [MarkFirst] using post.statuses,by simpa [MarkFirst] using post.order,
          post.effects,post.alerts,post.parents⟩
      exact post
  exact prior.more (Nat.le_add_right ..)

theorem schedule_item (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) {p cost} (prior : Slotted a plan.items.val.length cost p)
    {i j : Std.Usize} {it} (atItem : plan.items.val[i.val]? = some it)
    (inc : j.val = i.val+1) (inputs : ∀ c ∈ it.checks.val, CheckInput c)
    (rules : a.rules.val.length ≤ Storage.userEnd)
    (room : cost + it.checks.val.length < UScalarTy.Usize.size) :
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
  refine bind_fact (schedule_checks s a m _ _ _ inputs prior.queue
    (by simpa [InSlot] using lt) room rules) ?_
  rintro ⟨r,q⟩ done
  cases r with
  | Ok _ => exact ret .more
  | Err e =>
    have sl := prior.enqueued (done.keeps prior.queue (by simpa [InSlot] using lt))
    cases mode : q.partial with
    | false => exact ret .stop
    | true =>
      have left : i.val < q.statuses.val.length := by rw [sl.statuses];exact lt
      have right : i.val < q.failed_at.val.length := by rw [sl.order];exact lt
      simp only [alloc.vec.Vec.index_mut_usize_eq,alloc.vec.Vec.deref_eq,
        Slice.index_mut_usize_of_lt _ _ left,Slice.index_mut_usize_of_lt _ _ right,bind_ok,
        mode,MarkFirst,ite_true]
      exact ret .more

theorem schedule_items (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) {p cost} (start : Slotted a plan.items.val.length cost p)
    (inputs : ∀ it ∈ plan.items.val, ∀ c ∈ it.checks.val, CheckInput c)
    (rules : a.rules.val.length ≤ Storage.userEnd)
    (room : cost + CheckCount plan.items.val < UScalarTy.Usize.size) :
    Gives Eq (Pending.schedule_items p s a m plan) (ScheduleItems s a m plan p) ∧
      ∀ r, ScheduleItems s a m plan p r →
        Slotted a plan.items.val.length (cost + CheckCount plan.items.val) r.2 := by
  let n := plan.items.val.length
  let total := cost + CheckCount plan.items.val
  let inv := fun (_ : Nat) xs w => ∃ k, k + CheckCount xs ≤ total ∧ Slotted a n k w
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
    fun t h => ⟨k+x.checks.val.length,by omega,h.keeps prior lt⟩,
    fun r h => (h.keeps prior lt).more (by omega)⟩

#print axioms schedule_items
end AuthzProof.Enforcement
