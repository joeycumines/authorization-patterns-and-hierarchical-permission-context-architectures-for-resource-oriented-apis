module
public import AuthzProof.ResumeApply
public import AuthzProof.Advance

@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives

def Resumes (p : Pending) (evidence : Evidence) (reply : Reply) : Prop :=
  ∃ applied, AppliesEvidence p evidence applied ∧
    match applied with
    | (.Err status,next) => reply = .Err {status with alerts := next.alerts}
    | (.Ok _,next) => ∃ i : Std.Usize, i.val = next.cursor.val + 1 ∧
        Advances {next with cursor := i} reply

theorem resume {p : Pending} (safe : Resumable p) (evidence : Evidence)
    (rep : EvidenceRepresentation evidence) :
    Gives Eq (Pending.resume p evidence) (Resumes p evidence) := by
  obtain ⟨⟨r,next⟩,_,applyCall,rfl,applied⟩ := apply_evidence safe evidence rep
  have law := (applied _).mpr rfl
  simp only [Pending.resume, applyCall, bind_ok]
  cases r with
  | Err s => exact (ret rfl).same (fun out => by simp [Resumes, applied])
  | Ok u =>
    cases u
    have safeNext := safe.move law.frame
    let i : Std.Usize := ⟨next.cursor.val+1, safeNext.nextFits⟩
    have inc : (next.cursor + (⟨1,by decide⟩ : Std.Usize)) = Result.ok i :=
      UScalar.add_of_lt _ _ safeNext.nextFits
    rw [inc,bind_ok]
    have align : Aligned {next with cursor := i} :=
      ⟨safeNext.aligned.order,safeNext.aligned.effects,safeNext.aligned.tasks⟩
    exact (advance align).same (fun out => by
      have index (j : Std.Usize) : j.val = next.cursor.val + 1 ↔ j = i :=
        ⟨fun h => UScalar.val_inj (show j.val = i.val from h), fun h => congrArg UScalar.val h⟩
      simp [Resumes, applied, index])

theorem Resumes.pending {p : Pending} (safe : Resumable p) {evidence next}
    (law : Resumes p evidence (.Ok (.Pending next))) :
    Resumable next ∧ p.cursor.val < next.cursor.val ∧ next.tasks = p.tasks := by
  obtain ⟨⟨r,current⟩,applied,continuation⟩ := law
  cases r with
  | Err s => cases continuation
  | Ok u =>
    cases u
    obtain ⟨i,inc,adv⟩ := continuation
    have frame := applied.frame
    have currentSafe := safe.move frame
    have align : Aligned {current with cursor := i} :=
      ⟨currentSafe.aligned.order,currentSafe.aligned.effects,currentSafe.aligned.tasks⟩
    obtain ⟨_,live,same,ordered,_⟩ := adv.pending align
    have sameTasks : next.tasks = p.tasks := by rw [same]; exact frame.tasks
    have liveCurrent : next.cursor.val < current.tasks.val.length := by
      rw [sameTasks] at live
      simpa only [frame.tasks] using live
    refine ⟨same.symm ▸ currentSafe.atCursor next.cursor liveCurrent, ?_, sameTasks⟩
    have on := ordered.forward
    change i.val ≤ next.cursor.val at on
    rw [frame.cursor] at inc
    omega

theorem resume_pending {p : Pending} (safe : Resumable p) {evidence next}
    (rep : EvidenceRepresentation evidence) (call : Pending.resume p evidence = .ok (.Ok (.Pending next))) :
    Resumable next ∧ p.cursor.val < next.cursor.val ∧ next.tasks = p.tasks :=
  Resumes.pending safe (((resume safe evidence rep).iff _).mp call)

abbrev ReadyReply := core.result.Result Ready server.Status

def RequiresReady (step : Step) (reply : ReadyReply) : Prop :=
  match step with
  | .Ready ready => reply = .Ok ready
  | .Pending p => ∃ t, p.tasks.val[p.cursor.val]? = some t ∧
      reply = .Err {t.denial with alerts := p.alerts}

def LiveStep : Step → Prop
  | .Ready _ => True
  | .Pending p => Resumable p

def CanRequireReady : Step → Prop
  | .Ready _ => True
  | .Pending p => p.cursor.val < p.tasks.val.length

theorem LiveStep.canRequireReady {step : Step} (live : LiveStep step) : CanRequireReady step := by
  cases step
  · trivial
  · exact Resumable.live live

theorem require_ready {step : Step} (live : CanRequireReady step) :
    Gives Eq (Step.require_ready step) (RequiresReady step) := by
  cases step with
  | Ready _ => exact ret rfl
  | Pending p =>
    have lt : p.cursor.val < p.tasks.val.length := live
    let t := p.tasks.val[p.cursor.val]'lt
    have read : p.tasks.val[p.cursor.val]? = some t := List.getElem?_eq_getElem lt
    simp only [Step.require_ready, Pending.deny, SchemaRules.index_known read, bind_ok, Handler.statusClone]
    exact (ret rfl).same (fun out => by simp [RequiresReady, read])

#print axioms resume
#print axioms resume_pending
#print axioms require_ready
end AuthzProof.Enforcement
