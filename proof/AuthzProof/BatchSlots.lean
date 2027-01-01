module
public import AuthzProof.ItemDestination

/-! The first pass over a batch. Static screening precedes item I/O.
    In atomic mode stop at the first denial, but do not expose its item
    number or skip outstanding requirements of the outer operation. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

def IsDenial : Option server.Status → Prop
  | none => False
  | some s => ∃ text key target, Handler.reason s.failure = .Denied text key target

theorem is_denial (st : Option server.Status) : Tests (server.flow.is_denial st) (IsDenial st) := by
  cases st with
  | none => exact ⟨false,rfl,by simp [IsDenial]⟩
  | some s =>
    unfold IsDenial server.flow.is_denial server.Status.code
    simp only [Handler.status_reason,bind_ok]
    cases Handler.reason s.failure <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

structure BatchSetup where
  initial : Pending
  server : server.Server
  authority : authz.server.Authority
  method : descriptor.Method
  plan : request.Plan
  key : Str
  denial : authz.server.Status
  region : Option domain.Pattern
  partialMode : Bool

namespace BatchSetup
abbrev Slots := Slice server.Effect × Slice (Option server.Status) × Slice server.verdict.Verdict

def start (b : BatchSetup) : Slots :=
  (b.initial.effects,b.initial.statuses,b.initial.verdicts)

/-- What the batch says when every item fails, as registered. -/
def failure (b : BatchSetup) : Str :=
  match b.method.batch with
  | none => b.initial.all_failed
  | some batch => batch.all_failed

def frame (b : BatchSetup) (v : Slots) : Pending :=
  {b.initial with
    effects := v.1,statuses := v.2.1,verdicts := v.2.2,
    batch_denial := some b.denial,outer := b.initial.tasks.len,«partial» := b.partialMode,
    all_failed := b.failure}

def deferred (b : BatchSetup) (p : Pending) : Pending :=
  {p with refuse_after := some b.initial.tasks.len}

def pack (p : Pending) :=
  (p.revision,p.subject,p.domain,p.alerts,p.rules,p.predicates,p.errors,p.plan,p.tasks,
    p.cursor,p.effects,p.statuses,p.verdict,p.verdicts,p.batch_denial,p.outer,p.refuse_after,p.missing,
    p.partial,p.all_failed,p.invalid,p.allow_missing,p.kind,p.parents,p.selected,p.open,p.batch)

abbrev Cursor := Slice server.Effect × Slice (Option server.Status) × Slice server.verdict.Verdict × Std.Usize
def cursor (v : Slots) (i : Std.Usize) : Cursor := (v.1,v.2.1,v.2.2,i)

abbrev body (b : BatchSetup) (x : Cursor) :=
  let p := b.initial
  let plan := b.plan
  let m := b.method
  Pending.schedule_batch_loop.body p.revision p.subject p.domain p.alerts p.rules p.predicates p.errors
    p.plan p.tasks p.cursor p.verdict b.denial p.tasks.len p.refuse_after p.missing b.partialMode b.failure
    p.invalid p.allow_missing p.kind p.parents p.selected p.open p.batch b.server b.authority m.rpc m.input
    m.disposition m.effect m.requirements m.address m.batch m.item_filter m.server_streaming m.writer plan.operation
    plan.items plan.chosen_id plan.writes plan.batch_mask plan.blank plan.target plan.hidden plan.parent plan.partial plan.allow_missing
    plan.validate_only plan.invalid b.key b.denial p.tasks.len b.region x.1 x.2.1 x.2.2.1 x.2.2.2

structure Sized (i : Nat) (v : Slots) : Prop where
  effects : v.1.val.length = i
  status : v.2.1.val.length = i
  order : v.2.2.val.length = i

def Append (b : BatchSetup) (it : request.Item) (v : Slots) (st : Option server.Status)
    (out : Sum Slots Pending) :=
  ∃ statuses : Slice (Option server.Status), statuses.val = v.2.1.val ++ [st] ∧
  ∃ order : Slice server.verdict.Verdict, order.val = v.2.2.val ++ [Unheard it.allow_missing] ∧
  ∃ e, ItemEffect b.method it e ∧
  ∃ effects : Slice server.Effect, effects.val = v.1.val ++ [e] ∧ out = .inl (effects,statuses,order)

def Turn (b : BatchSetup) (_ : Std.Usize) (it : request.Item) (v : Slots)
    (out : Sum Slots Pending) :=
  ∃ st, ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key st ∧
    Pick (b.partialMode = false ∧ IsDenial st) (· = .inr (b.deferred (b.frame v)))
      (b.Append it v st) out

theorem Turn.more {b i it v w j} (step : Turn b i it v (.inl w)) (size : Sized i.val v)
    (inc : j = i.val + 1) : Sized j w := by
  obtain ⟨_,_,⟨_,bad⟩ | ⟨_,_,statuses,_,order,_,_,_,effects,eq⟩⟩ := step
  · cases bad
  cases eq
  constructor <;> simp [statuses,order,effects,size.effects,size.status,size.order,inc]

theorem Turn.stop {b i it v q cost} (step : Turn b i it v (.inr q)) (size : Sized i.val v)
    (base : BeforeEffects b.authority cost b.initial) (small : cost ≤ TaskMax) : Framed q := by
  obtain ⟨_,_,⟨_,eq⟩ | ⟨_,_,_,_,_,_,_,_,_,bad⟩⟩ := step
  · cases eq
    refine ⟨⟨size.order.trans size.status.symm,.inr (size.effects.trans size.status.symm),?_⟩,
      fun _ => base.outer,base.fits small,base.parents⟩
    exact fun t mem => ((base.queue.all t mem).more (Nat.zero_le _) (Nat.le_refl _)).valid
  cases bad

private theorem append (b : BatchSetup) (it : request.Item) (v : Slots) (st : Option server.Status)
    (i j : Std.Usize) (inc : j.val = i.val + 1) (size : Sized i.val v) :
    Gives (PassView cursor pack j) (do
      let statuses ← alloc.vec.Vec.push v.2.1 st
      let fresh ← server.verdict.Verdict.open it.allow_missing
      let order ← alloc.vec.Vec.push v.2.2 fresh
      let e ← server.flow.item_effect b.method it
      let effects ← alloc.vec.Vec.push v.1 e
      let k ← i + (⟨1,by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (effects,statuses,order,k))) (b.Append it v st) := by
  have limit := j.bound
  unfold Append
  refine bind_fact (append_result _ _ (by rw [size.status];omega)) (fun _ _ => ?_)
  refine known (verdict_open _) (bind_fact (append_result _ _ (by rw [size.order];omega)) (fun _ _ => ?_))
  refine bind_fact (item_effect _ _) (fun _ _ => ?_)
  refine bind_fact (append_result _ _ (by rw [size.effects];omega)) (fun _ _ => ?_)
  exact known (advance_known i j inc) (ret (PassView.more (t := (_,_,_))))

theorem turn (b : BatchSetup) {v : Slots} {i j : Std.Usize} {it}
    (read : b.plan.items.val[i.val]? = some it) (inc : j.val = i.val+1) (size : Sized i.val v)
    (inputs : ∀ x ∈ it.checks.val, CheckInput x) (key : b.key.bytes.val.length ≤ Storage.userEnd) :
    Gives (PassView cursor pack j) (b.body (cursor v i)) (b.Turn i it v) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp read
  have test : i < alloc.vec.Vec.len b.plan.items := ShapeBound.below.mpr lt
  simp only [body,cursor,Pending.schedule_batch_loop.body,test,ite_true,ShapeBound.index_eq _ _ lt,eq,bind_ok]
  unfold Turn
  refine bind_fact (item_status _ _ _ _ _ _ _ inputs key) (fun st _ => ?_)
  by_cases mode : b.partialMode = true
  · rw [ite_eq_left mode,pick_false (by simp [mode])]
    exact append b it v st i j inc size
  rw [ite_eq_right mode]
  obtain ⟨_,run,meaning⟩ := is_denial st
  exact known run (pick_iff (meaning.trans (by simp [Bool.eq_false_iff.mpr mode]))
    (fun _ => ret (PassView.stop (cursor := cursor) (pack := pack) (j := j)
      (y := b.deferred (b.frame v)))) (fun _ => append b it v st i j inc size))

#print axioms turn
end BatchSetup
end AuthzProof.Enforcement
