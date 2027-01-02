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

def ItemHidesMissing (m : descriptor.Method) (it : request.Item) : Prop :=
  ∃ c ∈ it.checks.val, c.hidden ≠ none ∧ ¬ (it.allow_missing = true ∧ Addressed m c)

theorem item_hides_missing (m : descriptor.Method) (it : request.Item) :
    Tests (server.flow.item_hides_missing m it) (ItemHidesMissing m it) := by
  unfold server.flow.item_hides_missing ItemHidesMissing
  simp only [core.slice.Slice.iter, alloc.vec.Vec.deref_eq, bind_ok]
  refine Scan.any (fun iter => server.flow.item_hides_missing_loop.body m it.allow_missing iter)
    (fun c : request.Check => c.hidden ≠ none ∧ ¬ (it.allow_missing = true ∧ Addressed m c)) rfl (fun c rest => ?_) it.checks.val
  obtain ⟨a, addr, means⟩ := addressed m c
  cases seen : c.hidden with
  | none => simp [server.flow.item_hides_missing_loop.body, core.slice.iter.IteratorSliceIter.next_cons, seen, core.option.Option.is_some]
  | some _ =>
    cases allow : it.allow_missing <;> cases a <;>
      simp [server.flow.item_hides_missing_loop.body, core.slice.iter.IteratorSliceIter.next_cons, seen, core.option.Option.is_some, addr, ← means]

open Classical in
noncomputable def ItemFallback (opFallback : Option server.Status) (st : Option server.Status) (it : request.Item) (unbound : Bool) : Option server.Status :=
  match opFallback with
  | none => st
  | some fb =>
    let missing := match st with
      | none => False
      | some s => Handler.reason s.failure = .NotFound
    if IsDenial st ∨ missing ∨ unbound = true ∨ NamesNothing it.address it.checks.val then some fb else st

private theorem is_not_found (st : Option server.Status) :
    Tests (match st with
      | none => Result.ok false
      | some s => do
        let c ← server.Status.code s
        let b ← server.Code.Insts.CoreCmpPartialEqCode.eq c server.Code.NotFound
        if b then Result.ok true else Result.ok false)
      (match st with | none => False | some s => Handler.reason s.failure = .NotFound) := by
  cases st with
  | none => exact ⟨false, rfl, by simp⟩
  | some s =>
    cases h : Handler.reason s.failure <;>
      simp [Tests, server.Status.code, Handler.status_reason, h, server.Code.Insts.CoreCmpPartialEqCode.eq, server.Code.read_discriminant]

theorem item_fallback (opFallback : Option server.Status) (st : Option server.Status) (it : request.Item) (unbound : Bool) :
    server.flow.item_fallback opFallback st it unbound = .ok (ItemFallback opFallback st it unbound) := by
  unfold server.flow.item_fallback ItemFallback
  cases opFallback with
  | none => rfl
  | some fb =>
    dsimp only
    obtain ⟨d, drun, dmeans⟩ := is_denial st
    obtain ⟨n, nrun, nmeans⟩ := names_nothing it.address it.checks
    cases st with
    | none =>
      simp only [drun, alloc.vec.Vec.deref_eq, nrun, bind_ok]
      cases d <;> cases unbound <;> cases n <;> simp [Handler.statusClone, ← dmeans, ← nmeans]
    | some s =>
      cases h : Handler.reason s.failure <;>
        (simp only [server.Status.code, Handler.status_reason, h, server.Code.Insts.CoreCmpPartialEqCode.eq,
           server.Code.read_discriminant, drun, alloc.vec.Vec.deref_eq, nrun, bind_ok]
         cases d <;> cases unbound <;> cases n <;> simp [Handler.statusClone, h, ← dmeans, ← nmeans])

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
abbrev Slots := Slice server.Effect × Slice (Option server.Status) × Slice server.verdict.Verdict × Bool × Bool

def start (b : BatchSetup) : Slots :=
  (b.initial.effects,b.initial.statuses,b.initial.verdicts,b.initial.unbound,b.initial.hides_missing)

/-- What the batch says when every item fails, as registered. -/
def failure (b : BatchSetup) : Str :=
  match b.method.batch with
  | none => b.initial.all_failed
  | some batch => batch.all_failed

def frame (b : BatchSetup) (v : Slots) : Pending :=
  {b.initial with
    effects := v.1,statuses := v.2.1,verdicts := v.2.2.1,
    batch_denial := some b.denial,outer := b.initial.tasks.len,«partial» := b.partialMode,
    unbound := v.2.2.2.1,hides_missing := v.2.2.2.2,
    all_failed := b.failure}

def deferred (b : BatchSetup) (p : Pending) : Pending :=
  {p with refuse_after := some b.initial.tasks.len}

def opFallback (b : BatchSetup) : Option server.Status :=
  OperationFallback (b.frame b.start)

def pack (p : Pending) :=
  (p.revision,p.subject,p.domain,p.alerts,p.rules,p.predicates,p.errors,p.plan,p.tasks,
    p.cursor,p.effects,p.statuses,p.verdict,p.verdicts,p.batch_denial,p.outer,p.refuse_after,p.missing,
    p.partial,p.unbound,p.op_hides_missing,p.hides_missing,p.all_failed,p.invalid,p.allow_missing,p.kind,p.parents,p.selected,p.open,p.batch)

abbrev Cursor := Slice server.Effect × Slice (Option server.Status) × Slice server.verdict.Verdict × Bool × Bool × Std.Usize
def cursor (v : Slots) (i : Std.Usize) : Cursor := (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2,i)

abbrev body (b : BatchSetup) (x : Cursor) :=
  let p := b.initial
  let plan := b.plan
  let m := b.method
  Pending.schedule_batch_loop.body p.revision p.subject p.domain p.alerts p.rules p.predicates p.errors
    p.plan p.tasks p.cursor p.verdict b.denial p.tasks.len p.refuse_after p.missing b.partialMode p.op_hides_missing b.failure
    p.invalid p.allow_missing p.kind p.parents p.selected p.open p.batch b.server b.authority m.rpc m.input
    m.disposition m.effect m.requirements m.address m.batch m.item_filter m.server_streaming m.writer plan.operation
    plan.items plan.chosen_id plan.writes plan.batch_mask plan.blank plan.target plan.hidden plan.parent plan.partial plan.allow_missing
    plan.validate_only plan.invalid b.key b.denial p.tasks.len b.region b.opFallback x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

structure Sized (i : Nat) (v : Slots) : Prop where
  effects : v.1.val.length = i
  status : v.2.1.val.length = i
  order : v.2.2.1.val.length = i

def Append (b : BatchSetup) (it : request.Item) (v : Slots) (st : Option server.Status)
    (unbound hides : Bool) (out : Sum Slots Pending) :=
  let st' := ItemFallback b.opFallback st it unbound
  ∃ statuses : Slice (Option server.Status), statuses.val = v.2.1.val ++ [st'] ∧
  ∃ order : Slice server.verdict.Verdict, order.val = v.2.2.1.val ++ [Unheard it.allow_missing] ∧
  ∃ e, ItemEffect b.method it e ∧
  ∃ effects : Slice server.Effect, effects.val = v.1.val ++ [e] ∧
    out = .inl (effects,statuses,order,unbound || v.2.2.2.1,hides || v.2.2.2.2)

def Turn (b : BatchSetup) (_ : Std.Usize) (it : request.Item) (v : Slots)
    (out : Sum Slots Pending) :=
  ∃ unbound : Bool, (unbound = true ↔ ItemUnbound it) ∧
  ∃ hides : Bool, (hides = true ↔ ItemHidesMissing b.method it) ∧
  ∃ st, ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key st ∧
    Pick (b.partialMode = false ∧ IsDenial st)
      (· = .inr (b.deferred (b.frame (v.1,v.2.1,v.2.2.1,v.2.2.2.1,hides || v.2.2.2.2))))
      (b.Append it v st unbound hides) out

theorem Turn.more {b i it v w j} (step : Turn b i it v (.inl w)) (size : Sized i.val v)
    (inc : j = i.val + 1) : Sized j w := by
  obtain ⟨_,_,_,_,_,_,⟨_,bad⟩ | ⟨_,statuses,es,order,eo,_,_,effects,ee,eq⟩⟩ := step
  · cases bad
  cases eq
  constructor <;> simp [es,eo,ee,size.effects,size.status,size.order,inc]

theorem Turn.stop {b i it v q cost} (step : Turn b i it v (.inr q)) (size : Sized i.val v)
    (base : BeforeEffects b.authority cost b.initial) (small : cost ≤ TaskMax) : Framed q := by
  obtain ⟨_,_,_,_,_,_,⟨_,eq⟩ | ⟨_,_,_,_,_,_,_,_,_,bad⟩⟩ := step
  · cases eq
    refine ⟨⟨size.order.trans size.status.symm,.inr (size.effects.trans size.status.symm),?_⟩,
      fun _ => base.outer,base.fits small,base.parents⟩
    exact fun t mem => ((base.queue.all t mem).more (Nat.zero_le _) (Nat.le_refl _)).valid
  cases bad

private theorem append (b : BatchSetup) (it : request.Item) (v : Slots) (st : Option server.Status)
    (unbound hides : Bool) (i j : Std.Usize) (inc : j.val = i.val + 1) (size : Sized i.val v) :
    Gives (PassView cursor pack j) (do
      let u ← if unbound then Result.ok true else Result.ok v.2.2.2.1
      let st1 ← server.flow.item_fallback b.opFallback st it unbound
      let statuses ← alloc.vec.Vec.push v.2.1 st1
      let fresh ← server.verdict.Verdict.open it.allow_missing
      let order ← alloc.vec.Vec.push v.2.2.1 fresh
      let e ← server.flow.item_effect b.method it
      let effects ← alloc.vec.Vec.push v.1 e
      let k ← i + (⟨1,by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (effects,statuses,order,u,hides || v.2.2.2.2,k)))
      (b.Append it v st unbound hides) := by
  have limit := j.bound
  have step : Gives (PassView cursor pack j) (do
      let st1 ← server.flow.item_fallback b.opFallback st it unbound
      let statuses ← alloc.vec.Vec.push v.2.1 st1
      let fresh ← server.verdict.Verdict.open it.allow_missing
      let order ← alloc.vec.Vec.push v.2.2.1 fresh
      let e ← server.flow.item_effect b.method it
      let effects ← alloc.vec.Vec.push v.1 e
      let k ← i + (⟨1,by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (effects,statuses,order,unbound || v.2.2.2.1,hides || v.2.2.2.2,k)))
      (b.Append it v st unbound hides) := by
    unfold Append
    refine known (item_fallback b.opFallback st it unbound) ?_
    refine bind_fact (append_result _ _ (by rw [size.status];omega)) (fun _ _ => ?_)
    refine known (verdict_open _) (bind_fact (append_result _ _ (by rw [size.order];omega)) (fun _ _ => ?_))
    refine bind_fact (item_effect _ _) (fun _ _ => ?_)
    refine bind_fact (append_result _ _ (by rw [size.effects];omega)) (fun _ _ => ?_)
    exact known (advance_known i j inc) (ret (PassView.more (t := (_,_,_,_,_))))
  refine via ?_ step
  cases unbound <;> rfl

theorem turn (b : BatchSetup) {v : Slots} {i j : Std.Usize} {it}
    (read : b.plan.items.val[i.val]? = some it) (inc : j.val = i.val+1) (size : Sized i.val v)
    (inputs : ∀ x ∈ it.checks.val, CheckInput x) (key : b.key.bytes.val.length ≤ Storage.userEnd) :
    Gives (PassView cursor pack j) (b.body (cursor v i)) (b.Turn i it v) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp read
  have test : i < alloc.vec.Vec.len b.plan.items := ShapeBound.below.mpr lt
  obtain ⟨u, urun, umeans⟩ := item_unbound it
  obtain ⟨h, hrun, hmeans⟩ := item_hides_missing b.method it
  simp only [body,cursor,Pending.schedule_batch_loop.body,test,ite_true,ShapeBound.index_eq _ _ lt,eq,urun,hrun,bind_ok]
  refine Gives.same (Q := fun out => ∃ st, ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key st ∧
      Pick (b.partialMode = false ∧ IsDenial st)
        (· = .inr (b.deferred (b.frame (v.1,v.2.1,v.2.2.1,v.2.2.2.1,h || v.2.2.2.2))))
        (b.Append it v st u h) out) ?_ fun out => by
    unfold Turn
    refine ⟨fun ⟨u',hu',h',hh',rest⟩ => ?_, fun h' => ⟨u,umeans,h,hmeans,h'⟩⟩
    cases Bool.eq_iff_iff.mpr (hu'.trans umeans.symm)
    cases Bool.eq_iff_iff.mpr (hh'.trans hmeans.symm)
    exact rest
  refine via (y := do
      let st ← server.item_status b.server b.method b.region it b.authority b.initial.domain b.key
      if b.partialMode then do
        let u1 ← if u then Result.ok true else Result.ok v.2.2.2.1
        let st1 ← server.flow.item_fallback b.opFallback st it u
        let statuses ← alloc.vec.Vec.push v.2.1 st1
        let fresh ← server.verdict.Verdict.open it.allow_missing
        let order ← alloc.vec.Vec.push v.2.2.1 fresh
        let e ← server.flow.item_effect b.method it
        let effects ← alloc.vec.Vec.push v.1 e
        let k ← i + (⟨1,by decide⟩ : Std.Usize)
        Result.ok (ControlFlow.cont (effects,statuses,order,u1,h || v.2.2.2.2,k))
      else do
        let d ← server.flow.is_denial st
        if d then Result.ok (ControlFlow.done (pack (b.deferred (b.frame (v.1,v.2.1,v.2.2.1,v.2.2.2.1,h || v.2.2.2.2)))))
        else do
          let u1 ← if u then Result.ok true else Result.ok v.2.2.2.1
          let st1 ← server.flow.item_fallback b.opFallback st it u
          let statuses ← alloc.vec.Vec.push v.2.1 st1
          let fresh ← server.verdict.Verdict.open it.allow_missing
          let order ← alloc.vec.Vec.push v.2.2.1 fresh
          let e ← server.flow.item_effect b.method it
          let effects ← alloc.vec.Vec.push v.1 e
          let k ← i + (⟨1,by decide⟩ : Std.Usize)
          Result.ok (ControlFlow.cont (effects,statuses,order,u1,h || v.2.2.2.2,k))) ?joined ?_
  case joined => cases h <;> rfl
  refine bind_fact (item_status _ _ _ _ _ _ _ inputs key) (fun st _ => ?_)
  by_cases mode : b.partialMode = true
  · rw [ite_eq_left mode,pick_false (by simp [mode])]
    exact append b it v st u h i j inc size
  rw [ite_eq_right mode]
  obtain ⟨_,run,meaning⟩ := is_denial st
  exact known run (pick_iff (meaning.trans (by simp [Bool.eq_false_iff.mpr mode]))
    (fun _ => ret (PassView.stop (cursor := cursor) (pack := pack) (j := j)
      (y := b.deferred (b.frame (v.1,v.2.1,v.2.2.1,v.2.2.2.1,h || v.2.2.2.2)))))
    (fun _ => append b it v st u h i j inc size))

#print axioms turn
end BatchSetup
end AuthzProof.Enforcement
