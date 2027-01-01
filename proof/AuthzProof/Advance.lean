module
public import AuthzProof.AdvanceCursor
public import AuthzProof.AdvancePreflight
public import AuthzProof.AdvanceRelease

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives

def Advances (p : Pending) (reply : Reply) : Prop :=
  ∃ i : Std.Usize, NextCursor p p.cursor.val i.val ∧
    match reply with
    | .Err reported => ∃ s, Preflights {p with cursor := i} (.Err s) ∧
        reported = {s with alerts := p.alerts}
    | .Ok (.Pending next) => Preflights {p with cursor := i} (.Ok ()) ∧
        i.val < p.tasks.val.length ∧ next = {p with cursor := i}
    | .Ok (.Ready ready) => Preflights {p with cursor := i} (.Ok ()) ∧
        p.tasks.val.length ≤ i.val ∧ Releases p ready

private theorem releases_unique {p : Pending} {a b : Ready}
    (left : Releases p a) (right : Releases p b) : a = b := by
  obtain ⟨alerts, plan, selected, slots⟩ := left
  obtain ⟨alerts', plan', selected', slots'⟩ := right
  obtain ⟨effects, failures⟩ := slots.unique slots'
  cases a
  cases b
  simp only [Ready.mk.injEq]
  exact ⟨Slice.val_inj effects, Slice.val_inj failures,
    alerts.trans alerts'.symm, plan.trans plan'.symm, selected.trans selected'.symm⟩

theorem advance {p : Pending} (aligned : Aligned p) :
    Gives Eq (Pending.advance p) (Advances p) := by
  obtain ⟨i, _, nextCall, rfl, nextSpec⟩ := next_task aligned
  obtain ⟨r, _, preCall, rfl, preSpec⟩ := preflight {p with cursor := i}
  have cursorSpec (j : Std.Usize) : NextCursor p p.cursor.val j.val ↔ j = i := nextSpec j
  simp only [Pending.advance, nextCall, bind_ok, preCall]
  cases r with
  | Err s =>
    apply (ret rfl).same
    intro reply
    cases reply with
    | Err reported => simp [Advances, cursorSpec, preSpec]
    | Ok step => cases step <;> simp [Advances, cursorSpec, preSpec]
  | Ok u =>
    cases u
    by_cases live : i.val < p.tasks.val.length
    · have more : i < Vec.len p.tasks := by change i.val < (Vec.len p.tasks).val; simpa
      simp only [more, ite_true]
      apply (ret rfl).same
      intro reply
      cases reply with
      | Err s => simp [Advances, cursorSpec, preSpec]
      | Ok step => cases step <;> simp [Advances, cursorSpec, preSpec, live, Nat.not_le.mpr live]
    · have stop : ¬ i < Vec.len p.tasks := by change ¬ i.val < (Vec.len p.tasks).val; simpa only [Vec.len_val] using live
      have endAt : p.tasks.val.length ≤ i.val := Nat.le_of_not_gt live
      obtain ⟨out, _, slotsCall, rfl, slotsSpec⟩ := release_slots aligned (NoEffects p)
      let ready : Ready := ⟨out.1, out.2, p.alerts, p.plan, p.selected⟩
      have releaseSpec (other : Ready) : Releases p other ↔ other = ready := by
        have good : Releases p ready := ⟨rfl, rfl, rfl, (slotsSpec out).mpr rfl⟩
        exact ⟨fun h => releases_unique h good, fun e => e.symm ▸ good⟩
      have doneCase : Gives Eq (.ok (.Ok (.Ready ready))) (Advances p) := by
        refine (ret rfl).same ?_
        intro reply
        cases reply with
        | Err s => simp [Advances, cursorSpec, preSpec]
        | Ok step => cases step <;> simp [Advances, cursorSpec, preSpec, live, endAt, releaseSpec]
      simp only [stop, ite_false, verdict_is_absent, bind_ok]
      cases gone : p.verdict.absent <;> cases plan : p.plan <;>
        simp only [NoEffects, ValidateOnly, gone, plan, Bool.true_or, Bool.false_or] at slotsCall <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, slotsCall, bind_ok] <;>
        simpa only [ready, plan] using doneCase

theorem Advances.pending {p next : Pending} (aligned : Aligned p)
    (result : Advances p (.Ok (.Pending next))) :
    Aligned next ∧ next.cursor.val < next.tasks.val.length ∧
      next = {p with cursor := next.cursor} ∧ NextCursor p p.cursor.val next.cursor.val ∧
      Preflights next (.Ok ()) := by
  obtain ⟨i, ordered, good, live, same⟩ := result
  subst next
  exact ⟨⟨aligned.order, aligned.effects, aligned.tasks⟩, live, rfl, ordered, good⟩

/-- The only change to a continuation is its cursor. The skipped interval
and the first surviving obligation are both specified by `NextCursor`. -/
theorem advance_pending {p next : Pending} (aligned : Aligned p)
    (result : Pending.advance p = .ok (.Ok (.Pending next))) :
    Aligned next ∧ next.cursor.val < next.tasks.val.length ∧
      next = {p with cursor := next.cursor} ∧ NextCursor p p.cursor.val next.cursor.val ∧
      Preflights next (.Ok ()) :=
  Advances.pending aligned (((advance aligned).iff _).mp result)

theorem advance_ready_iff {p : Pending} {ready : Ready} (aligned : Aligned p) :
    Pending.advance p = .ok (.Ok (.Ready ready)) ↔
      ∃ i : Std.Usize, NextCursor p p.cursor.val i.val ∧
        Preflights {p with cursor := i} (.Ok ()) ∧ p.tasks.val.length ≤ i.val ∧ Releases p ready :=
  (advance aligned).iff _

theorem advance_refusal_iff {p : Pending} {reported : server.Status} (aligned : Aligned p) :
    Pending.advance p = .ok (.Err reported) ↔
      ∃ i : Std.Usize, NextCursor p p.cursor.val i.val ∧
        ∃ s, Preflights {p with cursor := i} (.Err s) ∧ reported = {s with alerts := p.alerts} :=
  (advance aligned).iff _

#print axioms advance
#print axioms advance_pending
end AuthzProof.Enforcement
