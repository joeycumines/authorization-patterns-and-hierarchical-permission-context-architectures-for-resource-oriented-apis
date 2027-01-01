module
public import AuthzProof.FlowState
import AuthzProof.Alternation

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement

def ValidateOnly (p : Pending) : Bool :=
  match p.plan with | none => false | some plan => plan.validate_only

/-- A call changes nothing if it is a dry run, or a delete whose resource may be gone, and is. It fails for the absence of
any other row of its own. -/
def NoEffects (p : Pending) : Bool := p.verdict.absent || ValidateOnly p

/-- Partition the original effect slots in request order. A failed slot
retains its original index and its complete status, and authorizes no effect. -/
inductive ReleasedSlots (dry : Bool) (statuses : List (Option server.Status)) :
    Nat → List server.Effect → List server.Effect → List (Std.Usize × server.Status) → Prop
  | nil : ReleasedSlots dry statuses i [] [] []
  | permitted : statuses[i]?.join = none → ReleasedSlots dry statuses (i+1) xs effects failures →
      ReleasedSlots dry statuses i (e::xs) ((if dry then .NoChange else e)::effects) failures
  | failed : j.val = i → statuses[i]?.join = some s → ReleasedSlots dry statuses (i+1) xs effects failures →
      ReleasedSlots dry statuses i (e::xs) effects ((j,s)::failures)

theorem ReleasedSlots.unique {dry statuses i xs e f e' f'}
    (left : ReleasedSlots dry statuses i xs e f) (right : ReleasedSlots dry statuses i xs e' f') :
    e = e' ∧ f = f' := by
  induction left generalizing e' f' with
  | nil => cases right; exact ⟨rfl, rfl⟩
  | permitted live _ ih =>
    cases right with
    | permitted _ tail =>
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩
    | failed _ h _ => rw [live] at h; contradiction
  | failed index dead _ ih =>
    cases right with
    | permitted h _ => rw [dead] at h; contradiction
    | failed index' dead' tail =>
      cases Option.some.inj (dead.symm.trans dead')
      cases UScalar.val_inj (index.trans index'.symm)
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

def Releases (p : Pending) (ready : Ready) : Prop :=
  ready.alerts = p.alerts ∧ ready.plan = p.plan ∧ ready.selected = p.selected ∧
    ReleasedSlots (NoEffects p) p.statuses.val 0 p.effects.val ready.effects.val ready.failed.val

private theorem effect_clone (e : server.Effect) :
    server.Effect.Insts.CoreCloneClone.clone e = .ok e := by
  cases e <;> simp [server.Effect.Insts.CoreCloneClone.clone, nameClone, Alternation.pattern_same]

private abbrev ReleaseState := Vec server.Effect × Vec (Std.Usize × server.Status) × Std.Usize
private abbrev Released := Vec server.Effect × Vec (Std.Usize × server.Status)
private abbrev releaseBody (p : Pending) (dry : Bool) (x : ReleaseState) :
    Result (ControlFlow ReleaseState Released) :=
  Pending.advance_loop.body p.effects p.statuses dry x.1 x.2.1 x.2.2

private theorem release_scan (p : Pending) (aligned : Aligned p) (dry : Bool)
    (xs : List server.Effect) (i : Std.Usize) (prior : Released)
    (start : p.effects.val.drop i.val = xs) (fit : i.val + xs.length = p.effects.val.length)
    (small : prior.1.val.length + prior.2.val.length ≤ i.val) :
    ∃ steps out effects failures, steps ≤ xs.length + 1 ∧
      Runs (releaseBody p dry) (prior.1,prior.2,i) steps (.ok out) ∧
      out.1.val = prior.1.val ++ effects ∧ out.2.val = prior.2.val ++ failures ∧
      ReleasedSlots dry p.statuses.val i.val xs effects failures := by
  induction xs generalizing i prior with
  | nil =>
    have stop : ¬ i < Vec.len p.effects := by change ¬ i.val < (Vec.len p.effects).val; simp at fit ⊢; omega
    exact ⟨1, prior, [], [], by decide, .done (by simp [releaseBody, Pending.advance_loop.body, stop]),
      by simp, by simp, .nil⟩
  | cons e xs ih =>
    rw [List.length_cons] at fit
    have lt : i.val < p.effects.val.length := by omega
    have more : i < Vec.len p.effects := by change i.val < (Vec.len p.effects).val; simpa
    have room : i.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt lt p.effects.bound
    let next : Std.Usize := ⟨i.val + 1, room⟩
    have inc : (i + (⟨1,by decide⟩ : Std.Usize)) = Result.ok next := UScalar.add_of_lt _ _ room
    have readEffect := Slice.index_usize_of_lt p.effects i lt
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at start
    have remaining : next.val + xs.length = p.effects.val.length := by change i.val + 1 + _ = _; omega
    let released := if dry then server.Effect.NoChange else e
    let kept : Vec server.Effect := ⟨prior.1.val ++ [released], by simp; omega⟩
    have put : Vec.push prior.1 released = .ok kept := Vec.push_eq_ok_iff.mpr rfl
    have putEffect : (if dry then do
        let out ← Vec.push prior.1 server.Effect.NoChange
        Result.ok (ControlFlow.cont (out,prior.2,next) : ControlFlow ReleaseState Released)
      else do
        let e' ← Vec.index (core.slice.index.SliceIndexUsizeSlice server.Effect) p.effects i
        let e'' ← server.Effect.Insts.CoreCloneClone.clone e'
        let out ← Vec.push prior.1 e''
        Result.ok (ControlFlow.cont (out,prior.2,next))) = .ok (.cont (kept,prior.2,next)) := by
      cases dry <;>
        simpa [released, Vec.index_usize_eq, readEffect, start.1, effect_clone] using
          congrArg (fun x : Result (Vec server.Effect) => x >>= fun v =>
            Result.ok (ControlFlow.cont (v,prior.2,next) : ControlFlow ReleaseState Released)) put
    have keep (live : p.statuses.val[i.val]?.join = none)
        (step : releaseBody p dry (prior.1,prior.2,i) = .ok (.cont (kept,prior.2,next))) :
        ∃ steps out effects failures, steps ≤ (e::xs).length + 1 ∧
          Runs (releaseBody p dry) (prior.1,prior.2,i) steps (.ok out) ∧
          out.1.val = prior.1.val ++ effects ∧ out.2.val = prior.2.val ++ failures ∧
          ReleasedSlots dry p.statuses.val i.val (e::xs) effects failures := by
      have small' : kept.val.length + prior.2.val.length ≤ next.val := by
        change kept.val.length + prior.2.val.length ≤ i.val + 1
        simp [kept]
        omega
      obtain ⟨steps, out, es, fs, bound, run, effects, failures, spec⟩ :=
        ih next (kept,prior.2) start.2 remaining small'
      exact ⟨steps+1, out, released::es, fs, by simp; omega, .cont step run,
        by simpa [kept] using effects, failures, .permitted live spec⟩
    by_cases nil : p.statuses.val = []
    · apply keep (by simp [nil])
      simp only [releaseBody, Pending.advance_loop.body, more, ite_true, empty, nil, decide_true, bind_ok, inc]
      exact putEffect
    · have same := aligned.effects.resolve_left nil
      have inRange : i.val < p.statuses.val.length := by omega
      have readStatus := Slice.index_usize_of_lt p.statuses i inRange
      have presentAt := List.getElem?_eq_getElem inRange
      cases slot : p.statuses.val[i.val] with
      | none =>
        apply keep (by rw [presentAt, slot]; rfl)
        simp only [releaseBody, Pending.advance_loop.body, more, ite_true, empty, nil, decide_false,
          Bool.false_eq_true, ite_false, bind_ok, Vec.index_usize_eq, Vec.deref, readStatus, slot, inc]
        simpa only [Vec.index_usize_eq, Vec.deref] using putEffect
      | some s =>
        let failed : Vec (Std.Usize × server.Status) := ⟨prior.2.val ++ [(i,s)], by simp; omega⟩
        have putFailure : Vec.push prior.2 (i,s) = .ok failed := Vec.push_eq_ok_iff.mpr rfl
        have small' : prior.1.val.length + failed.val.length ≤ next.val := by
          change prior.1.val.length + failed.val.length ≤ i.val + 1
          simp [failed]
          omega
        obtain ⟨steps, out, es, fs, bound, run, effects, failures, spec⟩ :=
          ih next (prior.1,failed) start.2 remaining small'
        refine ⟨steps+1, out, es, (i,s)::fs, by simp; omega, .cont ?_ run,
          effects, by simpa [failed] using failures, .failed rfl (by rw [presentAt, slot]; rfl) spec⟩
        simp only [releaseBody, Pending.advance_loop.body, more, ite_true, empty, nil, decide_false,
          Bool.false_eq_true, ite_false, bind_ok, Vec.index_usize_eq, Vec.deref, readStatus, slot, Handler.statusClone,
          putFailure, inc]

theorem release_slots {p : Pending} (aligned : Aligned p) (dry : Bool) :
    Gives Eq (Pending.advance_loop p.effects p.statuses (Vec.new _) (Vec.new _) dry ⟨0,by decide⟩)
      (fun out => ReleasedSlots dry p.statuses.val 0 p.effects.val out.1.val out.2.val) := by
  obtain ⟨_, out, _, _, bound, run, es, fs, spec⟩ := release_scan p aligned dry p.effects.val
    ⟨0,by decide⟩ (Vec.new _, Vec.new _) rfl (Nat.zero_add _) (Nat.le_refl _)
  have call : Pending.advance_loop p.effects p.statuses (Vec.new _) (Vec.new _) dry ⟨0,by decide⟩ = .ok out :=
    run.iterate_eq (Nat.le_trans bound p.effects.bound)
  refine Gives.of_total ⟨out, call, ?_⟩ (fun a b ha hb => ?_)
  · simpa only [es, fs, Vec.new_val, List.nil_append] using spec
  · obtain ⟨e,f⟩ := ha.unique hb
    exact Prod.ext (Slice.val_inj e) (Slice.val_inj f)

end AuthzProof.Enforcement
