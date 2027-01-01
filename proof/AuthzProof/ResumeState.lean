module
public import AuthzProof.Explain
public import AuthzProof.NamedPolicy

@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement

/-- Representation and capacity needed by any still-live handler task.
`Aligned` already covers destinations with an item and all indexed needs.
Singular destinations write slot zero. Each task left can record one alert. -/
structure Resumable (p : Pending) : Prop where
  aligned : Aligned p
  live : p.cursor.val < p.tasks.val.length
  singularDestination : ∀ t ∈ p.tasks.val, ∀ parent id ps,
    t.work = .Destination parent id ps none → 0 < p.effects.val.length
  alertRoom : p.alerts.val.length + (p.tasks.val.length - p.cursor.val) < UScalarTy.Usize.size

/-- A safe Rust `Name` has a joined spelling and a segment representation.
Only evidence on which the handler computes `Name::parent` needs this
representation law. It says nothing about its identity, revision, or facts. -/
def EvidenceRepresentation : Evidence → Prop
  | .Items _ rows => ∀ row ∈ rows.val, Represented row.name
  | .Destination row => Represented row.name
  | .Policy _ _ (.Denied permission resource) => NamedPolicy.Represented permission resource
  | _ => True

/-- The parts of a successful application that subsequent tasks rely on.
Slot contents and provisional effects can change while their lengths stay put. -/
structure ResumeFrame (p q : Pending) : Prop where
  tasks : q.tasks = p.tasks
  cursor : q.cursor = p.cursor
  statuses : q.statuses.val.length = p.statuses.val.length
  effects : q.effects.val.length = p.effects.val.length
  order : q.verdicts.val.length = p.verdicts.val.length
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

theorem Judged.frame {p q : Pending} (h : Judged p q) : ResumeFrame p q := by
  have same := h.same
  exact ⟨by rw [same],by rw [same],h.statuses,by rw [same],h.verdicts,by rw [same],by rw [same],by rw [same]⟩

theorem Reported.frame {p q : Pending} (h : Reported p q) : ResumeFrame p q := by
  have same := h.same
  exact ⟨by rw [same],by rw [same],h.statuses,h.effects,h.verdicts,by rw [same],by rw [same],by rw [same]⟩

theorem Lacks.frame {p item addressed q} (h : Lacks p item addressed q) : ResumeFrame p q := h.reported.frame
theorem Loses.frame {p item addressed q} (h : Loses p item addressed q) : ResumeFrame p q := h.reported.frame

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
  · rw [frame.tasks, frame.alerts, frame.cursor]; exact h.alertRoom

/-- What a whole answer can do. It moves nothing that a later task relies on, and records one alert at most. -/
structure Answered (p q : Pending) : Prop where
  tasks : q.tasks = p.tasks
  cursor : q.cursor = p.cursor
  statuses : q.statuses.val.length = p.statuses.val.length
  effects : q.effects.val.length = p.effects.val.length
  order : q.verdicts.val.length = p.verdicts.val.length
  alerts : q.alerts.val.length ≤ p.alerts.val.length + 1

theorem ResumeFrame.answered {p q : Pending} (h : ResumeFrame p q) : Answered p q :=
  ⟨h.tasks, h.cursor, h.statuses, h.effects, h.order, by rw [h.alerts]; omega⟩

theorem Answered.then {p q r : Pending} (a : Answered p q) (b : ResumeFrame q r) : Answered p r :=
  ⟨b.tasks.trans a.tasks, b.cursor.trans a.cursor, b.statuses.trans a.statuses,
    b.effects.trans a.effects, b.order.trans a.order, by rw [b.alerts]; exact a.alerts⟩

theorem Answered.aligned {p q : Pending} (h : Answered p q) (valid : Aligned p) : Aligned q := by
  constructor
  · rw [h.order, h.statuses]; exact valid.order
  · rcases valid.effects with nil | fit
    · exact .inl (List.length_eq_zero_iff.mp (h.statuses.trans (List.length_eq_zero_iff.mpr nil)))
    · exact .inr (h.effects.trans (fit.trans h.statuses.symm))
  · rw [h.tasks, h.statuses]; exact valid.tasks

theorem Resumable.later {p q : Pending} (h : Resumable p) (step : Answered p q) (i : Std.Usize)
    (later : p.cursor.val < i.val) (live : i.val < p.tasks.val.length) : Resumable {q with cursor := i} := by
  have valid := step.aligned h.aligned
  refine ⟨⟨valid.order, valid.effects, valid.tasks⟩, by rw [step.tasks]; exact live, ?_, ?_⟩
  · dsimp only
    rw [step.tasks, step.effects]; exact h.singularDestination
  · dsimp only
    have room := h.alertRoom
    have grown := step.alerts
    rw [step.tasks]
    omega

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
