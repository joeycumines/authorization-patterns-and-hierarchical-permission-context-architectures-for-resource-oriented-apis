module
public import AuthzProof.Resume

@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement

/-- A finite input history stops on the first terminal reply. Evidence
after that reply belongs to no continuation and is left unconsumed. -/
inductive HistoryThrough (uses : Pending → Evidence → Reply → Prop) :
    Pending → List Evidence → Reply → List Evidence → Prop
  | waiting : HistoryThrough uses p [] (.Ok (.Pending p)) []
  | released : uses p evidence (.Ok (.Ready ready)) →
      HistoryThrough uses p (evidence::tail) (.Ok (.Ready ready)) tail
  | refused : uses p evidence (.Err status) →
      HistoryThrough uses p (evidence::tail) (.Err status) tail
  | advanced : uses p evidence (.Ok (.Pending next)) → HistoryThrough uses next tail reply remaining →
      HistoryThrough uses p (evidence::tail) reply remaining

abbrev Histories := HistoryThrough Resumes
abbrev RunsHistory :=
  HistoryThrough (fun p evidence reply => Pending.resume p evidence = .ok reply)

def HistoryRepresentation (evidence : List Evidence) : Prop :=
  ∀ e ∈ evidence, EvidenceRepresentation e

private theorem HistoryThrough.transport {before after : Pending → Evidence → Reply → Prop}
    (convert : ∀ {p e r}, Resumable p → EvidenceRepresentation e → before p e r → after p e r)
    (keep : ∀ {p e next}, Resumable p → EvidenceRepresentation e → before p e (.Ok (.Pending next)) → Resumable next)
    {p evidence reply remaining} (h : HistoryThrough before p evidence reply remaining) :
    Resumable p → HistoryRepresentation evidence → HistoryThrough after p evidence reply remaining := by
  induction h with
  | waiting => exact fun _ _ => .waiting
  | released call => exact fun safe rep => .released (convert safe (rep _ List.mem_cons_self) call)
  | refused call => exact fun safe rep => .refused (convert safe (rep _ List.mem_cons_self) call)
  | advanced call _ ih =>
    intro safe rep
    have first := rep _ List.mem_cons_self
    exact .advanced (convert safe first call) (ih (keep safe first call) (fun _ mem => rep _ (.tail _ mem)))

theorem history_exact {p evidence reply remaining} (safe : Resumable p)
    (rep : HistoryRepresentation evidence) :
    RunsHistory p evidence reply remaining ↔ Histories p evidence reply remaining :=
  ⟨fun trace => trace.transport (before := fun p e r => Pending.resume p e = .ok r) (after := Resumes)
    (fun {_ e r} safe rep call => ((resume safe e rep).iff r).mp call)
    (fun safe rep call => (resume_pending safe rep call).1) safe rep,
   fun trace => trace.transport (before := Resumes) (after := fun p e r => Pending.resume p e = .ok r)
    (fun {_ e r} safe rep law => ((resume safe e rep).iff r).mpr law)
    (fun safe _ law => (Resumes.pending safe law).1) safe rep⟩

theorem history_total {p evidence} (safe : Resumable p) (rep : HistoryRepresentation evidence) :
    ∃ reply remaining, RunsHistory p evidence reply remaining := by
  induction evidence generalizing p with
  | nil => exact ⟨_,_,.waiting⟩
  | cons e rest ih =>
    have first := rep e List.mem_cons_self
    obtain ⟨reply, call⟩ := (resume safe e first).total
    cases reply with
    | Err s => exact ⟨_,_,.refused call⟩
    | Ok step =>
      cases step with
      | Ready ready => exact ⟨_,_,.released call⟩
      | Pending next =>
        obtain ⟨out,left,walked⟩ :=
          ih (resume_pending safe first call).1 (fun v mem => rep v (.tail _ mem))
        exact ⟨out,left,.advanced call walked⟩

theorem RunsHistory.unique {p evidence reply remaining other left}
    (a : RunsHistory p evidence reply remaining) (b : RunsHistory p evidence other left) :
    reply = other ∧ remaining = left := by
  induction a generalizing other left with
  | waiting => cases b; exact ⟨rfl,rfl⟩
  | released call =>
    cases b with
    | released call' => exact ⟨Result.ok.inj (call.symm.trans call'),rfl⟩
    | refused call' => cases Result.ok.inj (call.symm.trans call')
    | advanced call' _ => cases Result.ok.inj (call.symm.trans call')
  | refused call =>
    cases b with
    | released call' => cases Result.ok.inj (call.symm.trans call')
    | refused call' => exact ⟨Result.ok.inj (call.symm.trans call'),rfl⟩
    | advanced call' _ => cases Result.ok.inj (call.symm.trans call')
  | advanced call _ ih =>
    cases b with
    | released call' => cases Result.ok.inj (call.symm.trans call')
    | refused call' => cases Result.ok.inj (call.symm.trans call')
    | advanced call' tail => cases Result.ok.inj (call.symm.trans call'); exact ih tail

theorem history {p evidence} (safe : Resumable p) (rep : HistoryRepresentation evidence) :
    ∃ reply remaining, RunsHistory p evidence reply remaining ∧
      ∀ r rest, Histories p evidence r rest ↔ r = reply ∧ rest = remaining := by
  obtain ⟨reply,remaining,trace⟩ := history_total safe rep
  refine ⟨reply,remaining,trace,fun r rest => ?_⟩
  rw [← history_exact safe rep]
  exact ⟨fun h => h.unique trace, by rintro ⟨rfl,rfl⟩; exact trace⟩

def LiveReply : Reply → Prop
  | .Err _ => True
  | .Ok step => LiveStep step

theorem Histories.bounds {p evidence reply remaining} (trace : Histories p evidence reply remaining) :
    Resumable p → LiveReply reply ∧ remaining <:+ evidence ∧
      evidence.length - remaining.length ≤ p.tasks.val.length - p.cursor.val := by
  induction trace with
  | waiting => exact fun safe => ⟨safe,List.suffix_rfl,by simp⟩
  | released call => exact fun safe => ⟨trivial,⟨[_],rfl⟩,by simp; have := safe.live; omega⟩
  | refused call => exact fun safe => ⟨trivial,⟨[_],rfl⟩,by simp; have := safe.live; omega⟩
  | advanced call _ ih =>
    intro safe
    obtain ⟨next,progress,tasks⟩ := Resumes.pending safe call
    obtain ⟨last,suffix,bound⟩ := ih next
    have remains := suffix.length_le
    refine ⟨last, suffix.trans (List.suffix_cons _ _), ?_⟩
    have cursor := next.live
    rw [tasks] at cursor bound
    simp only [List.length_cons]
    omega

theorem require_ready_after_history {p evidence step remaining} (safe : Resumable p)
    (rep : HistoryRepresentation evidence) (trace : RunsHistory p evidence (.Ok step) remaining) :
    Gives Eq (Step.require_ready step) (RequiresReady step) :=
  require_ready (LiveStep.canRequireReady (((history_exact safe rep).mp trace).bounds safe).1)

#print axioms history_exact
#print axioms history
#print axioms require_ready_after_history
end AuthzProof.Enforcement
