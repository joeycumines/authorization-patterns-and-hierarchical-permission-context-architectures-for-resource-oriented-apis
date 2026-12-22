module
public import AuthzProof.FlowState

@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement

abbrev FirstSlot : Std.Usize := ⟨0, by decide⟩

/-- Representation and capacity needed by any still-live handler task.
`Aligned` already covers destinations with an item and all indexed needs.
Singular destinations and idempotent deletes with no needs write slot zero. -/
structure Resumable (p : Pending) : Prop where
  aligned : Aligned p
  live : p.cursor.val < p.tasks.val.length
  singularDestination : ∀ t ∈ p.tasks.val, ∀ parent id ps,
    t.work = .Destination parent id ps none → 0 < p.effects.val.length
  emptyDelete : ∀ t ∈ p.tasks.val, ∀ demand, t.work = .Read demand →
    t.needs.val = [] → p.kind = .Delete → p.allow_missing = true → 0 < p.effects.val.length
  alertRoom : ∀ t ∈ p.tasks.val, ∀ key candidates, t.work = .Resolve key candidates →
    p.alerts.val.length + 1 < UScalarTy.Usize.size

/-- A safe Rust `Name` has a joined spelling and a segment representation.
Only evidence on which the handler computes `Name::parent` needs this
representation law. It says nothing about its identity, revision, or facts. -/
def EvidenceRepresentation : Evidence → Prop
  | .Items _ rows => ∀ row ∈ rows.val, Represented row.name
  | .Destination row => Represented row.name
  | _ => True

/-- The parts of a successful application that subsequent tasks rely on.
Slot contents and provisional effects can change while their lengths stay put. -/
structure ResumeFrame (p q : Pending) : Prop where
  tasks : q.tasks = p.tasks
  cursor : q.cursor = p.cursor
  statuses : q.statuses.val.length = p.statuses.val.length
  effects : q.effects.val.length = p.effects.val.length
  order : q.failed_at.val.length = p.failed_at.val.length
  alerts : q.alerts = p.alerts
  kind : q.kind = p.kind
  allowMissing : q.allow_missing = p.allow_missing

theorem ResumeFrame.refl (p : Pending) : ResumeFrame p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ResumeFrame.trans {p q r : Pending} (a : ResumeFrame p q) (b : ResumeFrame q r) :
    ResumeFrame p r :=
  ⟨b.tasks.trans a.tasks, b.cursor.trans a.cursor, b.statuses.trans a.statuses,
    b.effects.trans a.effects, b.order.trans a.order, b.alerts.trans a.alerts,
    b.kind.trans a.kind, b.allowMissing.trans a.allowMissing⟩

theorem Resumable.move {p q : Pending} (h : Resumable p) (frame : ResumeFrame p q) :
    Resumable q := by
  constructor
  · constructor
    · rw [frame.order, frame.statuses]; exact h.aligned.order
    · rcases h.aligned.effects with nil | fit
      · exact .inl (List.length_eq_zero_iff.mp (frame.statuses.trans (List.length_eq_zero_iff.mpr nil)))
      · exact .inr (frame.effects.trans (fit.trans frame.statuses.symm))
    · rw [frame.tasks, frame.statuses]; exact h.aligned.tasks
  · rw [frame.cursor, frame.tasks]; exact h.live
  · rw [frame.tasks, frame.effects]; exact h.singularDestination
  · rw [frame.tasks, frame.effects, frame.kind, frame.allowMissing]; exact h.emptyDelete
  · rw [frame.tasks, frame.alerts]; exact h.alertRoom

theorem Resumable.atCursor {p : Pending} (h : Resumable p) (i : Std.Usize)
    (live : i.val < p.tasks.val.length) : Resumable {p with cursor := i} :=
  ⟨⟨h.aligned.order, h.aligned.effects, h.aligned.tasks⟩, live,
    h.singularDestination, h.emptyDelete, h.alertRoom⟩

theorem Resumable.destinationSlot {p : Pending} (h : Resumable p) {t parent id ps item}
    (mem : t ∈ p.tasks.val) (work : t.work = .Destination parent id ps item) :
    (item.getD FirstSlot).val < p.effects.val.length := by
  cases item with
  | none => exact h.singularDestination t mem parent id ps work
  | some i =>
    have valid := (h.aligned.tasks t mem).destination parent id ps (some i) work i rfl
    rcases h.aligned.effects with nil | fit
    · simp [nil] at valid
    · simpa [fit] using valid

theorem Resumable.nextFits {p : Pending} (h : Resumable p) :
    p.cursor.val + 1 < UScalarTy.Usize.size :=
  Nat.lt_of_le_of_lt h.live p.tasks.bound

abbrev ApplyResult := core.result.Result Unit server.Status × Pending

def HostFault (p : Pending) : ApplyResult := (.Err (Handler.unavailable p.domain),p)

def WithFinding (p : Pending) (i : Std.Usize) (s : server.Status) : Pending :=
  {p with statuses := p.statuses.set i (some s)}

def WithEffect (p : Pending) (i : Std.Usize) (effect : server.Effect) : Pending :=
  {p with effects := p.effects.set i effect}

theorem finding_frame (p : Pending) (i : Std.Usize) (s : server.Status) :
    ResumeFrame p (WithFinding p i s) :=
  ⟨rfl,rfl,by simp [WithFinding],rfl,rfl,rfl,rfl,rfl⟩

theorem effect_frame (p : Pending) (i : Std.Usize) (e : server.Effect) :
    ResumeFrame p (WithEffect p i e) :=
  ⟨rfl,rfl,rfl,by simp [WithEffect],rfl,rfl,rfl,rfl⟩

end AuthzProof.Enforcement
