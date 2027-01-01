module
public import AuthzProof.ResumeObserve
public import AuthzProof.ResumeResolve
public import AuthzProof.ResumeDestination
public import AuthzProof.ResumeBatch

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives

/-- The answer of the policy that was asked, for the pinned version. A denial says no more than the policy could learn. -/
def PolicyReport (p : Pending) (expected supplied revision : Str) (outcome : server.named.PolicyOutcome) : ApplyResult → Prop :=
  Pick (supplied = expected ∧ revision = p.revision)
    (fun out => match outcome with
      | .Allowed => out = (.Ok (),p)
      | .Denied permission resource => ∃ s, NamedPolicy.Refusal p.domain permission resource s ∧ out = (.Err s,p))
    (· = HostFault p)

theorem PolicyReport.passed {p expected supplied revision outcome q}
    (h : PolicyReport p expected supplied revision outcome (.Ok (),q)) :
    supplied = expected ∧ revision = p.revision ∧ outcome = .Allowed ∧ q = p := by
  rcases h with ⟨⟨same,rev⟩,h⟩ | ⟨_,h⟩
  · cases outcome with
    | Allowed => cases h; exact ⟨same,rev,rfl,rfl⟩
    | Denied => obtain ⟨_,_,h⟩ := h; cases h
  · cases h

/-- A policy never says more than that it refused, or that the host is at fault. -/
theorem PolicyReport.refused {p expected supplied revision outcome s q}
    (h : PolicyReport p expected supplied revision outcome (.Err s,q)) :
    q = p ∧ ((∃ key shown, Denial.Issued p.domain key shown s) ∨ s = Handler.unavailable p.domain) := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · cases outcome with
    | Allowed => cases h
    | Denied permission resource =>
      obtain ⟨_,said,h⟩ := h
      cases h
      refine ⟨rfl,?_⟩
      cases permission with
      | none => exact .inl ⟨_,_,said⟩
      | some point => exact said.elim (fun h => .inl ⟨_,_,h.2⟩) (fun h => .inr h.2)
  · cases h; exact ⟨rfl,.inr rfl⟩

def FilterUpdate (p : Pending) (valid visible : server.Observation → Prop)
    (rows : List server.Observation) (update : Vec name.Name → Pending) (out : ApplyResult) : Prop :=
  ∃ r, Filters p.domain valid visible rows r ∧
    out = match r with | .Ok names => (.Ok (),update names) | .Err s => (.Err s,p)

def BatchUpdateResult (p : Pending) (failures : BatchFailures) (out : ApplyResult) : Prop :=
  ∃ r statuses, RecordsFailures p.domain p.statuses failures.val (r,statuses) ∧
    out = (r,{p with statuses})

def AppliesFor (p : Pending) (t : Task) (evidence : Evidence) : ApplyResult → Prop :=
  match t.work, evidence with
  | .Read demand, .Row row =>
    Pick (row.name.path = demand.target.path ∧ row.revision = p.revision)
      (fun out => ∃ q, ObservesRow t row p q ∧ out = (.Ok (),q))
      (· = HostFault p)
  | .HandlerPolicy expected, .Policy name revision outcome
  | .DeploymentPolicy expected, .Policy name revision outcome => PolicyReport p expected name revision outcome
  | .Resolve key range, .Matches revision rows =>
    Pick (revision = p.revision) (ResolvesMatches t p key range rows.val) (· = HostFault p)
  | .FilterParents key range, .Parents revision rows =>
    Pick (revision = p.revision)
      (FilterUpdate p (ParentCandidate p range) (Passes p key) rows.val (fun names => {p with parents := some names}))
      (· = HostFault p)
  | .FilterItems key ranges, .Items revision rows =>
    Pick (revision = p.revision)
      (FilterUpdate p (ItemCandidate p ranges) (VisibleItem p key) rows.val (fun names => {p with selected := names}))
      (· = HostFault p)
  | .Destination parent id ranges item, .Destination row => DestinationUpdate t p parent id ranges item row
  | .PartialBatch, .Batch revision failures =>
    Pick (revision = p.revision) (BatchUpdateResult p failures) (· = HostFault p)
  | _, _ => (· = HostFault p)

def AppliesEvidence (p : Pending) (evidence : Evidence) (out : ApplyResult) : Prop :=
  ∃ t, p.tasks.val[p.cursor.val]? = some t ∧ AppliesFor p t evidence out

private theorem policy_frame {p expected supplied revision outcome q}
    (law : PolicyReport p expected supplied revision outcome (.Ok (),q)) : ResumeFrame p q := by
  rw [law.passed.2.2.2]; exact .refl _

private theorem filter_frame {p valid visible rows update q}
    (law : FilterUpdate p valid visible rows update (.Ok (),q)) (frame : ∀ names, ResumeFrame p (update names)) :
    ResumeFrame p q := by
  obtain ⟨r,_,eq⟩ := law
  cases r with
  | Ok names => cases eq; exact frame names
  | Err _ => cases eq

theorem AppliesEvidence.answered {p evidence q} (law : AppliesEvidence p evidence (.Ok (),q)) : Answered p q := by
  obtain ⟨t,_,h⟩ := law
  cases work : t.work <;> cases evidence <;> simp only [AppliesFor, work] at h <;>
    first | (solve | cases h) | exact (policy_frame h).answered | exact (DestinationUpdate.frame h).answered | skip
  all_goals
    rcases h with ⟨_,h⟩ | ⟨_,h⟩
  all_goals first
    | (solve | cases h)
    | (obtain ⟨_,seen,eq⟩ := h; cases eq; exact seen.frame.answered)
    | exact ResolvesMatches.answered h
    | exact (filter_frame h (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)).answered
    | obtain ⟨r,statuses,batch,eq⟩ := h
      cases eq
      exact ⟨rfl,rfl,batch.length,rfl,rfl,Nat.le_succ _⟩

set_option linter.unusedSimpArgs false in
theorem apply_evidence {p : Pending} (safe : Resumable p) (evidence : Evidence)
    (rep : EvidenceRepresentation evidence) :
    Gives Eq (Pending.apply p evidence) (AppliesEvidence p evidence) := by
  let t := p.tasks.val[p.cursor.val]'safe.live
  have atTask : p.tasks.val[p.cursor.val]? = some t := List.getElem?_eq_getElem safe.live
  have only (out : ApplyResult) : AppliesEvidence p evidence out ↔ AppliesFor p t evidence out := by
    simp [AppliesEvidence, atTask]
  refine Gives.same ?_ only
  cases work : t.work <;> cases evidence <;>
    first
    | simpa only [AppliesFor,work] using apply_matches safe atTask work _ _
    | simpa only [AppliesFor,work] using apply_destination safe atTask work _ rep
    | skip
  all_goals
    simp only [Pending.apply, SchemaRules.index_known atTask, bind_ok, work, AppliesFor,
      alloc.string.String.deref, alloc.string.String.as_str, Handler.fault, Lookup.equal]
  all_goals first | exact ret rfl | skip
  case Read.Row demand row =>
    by_cases name : row.name.path = demand.target.path <;> by_cases rev : row.revision = p.revision <;>
      simp [name_ne, name, stringNe, rev, alloc.string.String.deref, alloc.string.String.as_str, Handler.fault] <;>
      first
      | exact (observe_exact safe atTask row).same (fun out => by simp [Pick,name,rev])
      | exact (ret rfl).same (fun out => by simp [Pick,name,rev,HostFault])
  case FilterParents.Parents key range revision rows =>
    by_cases rev : revision = p.revision <;> simp [rev]
    · obtain ⟨r,_,call,rfl,spec⟩ := filter_parents_exact rows range key p
      simp only [Vec.deref_eq,call,bind_ok]
      cases r <;> exact (ret rfl).same (fun out => by simp [Pick,rev,FilterUpdate,spec])
    · exact (ret rfl).same (fun out => by simp [Pick,rev,HostFault])
  case FilterItems.Items key ranges revision rows =>
    by_cases rev : revision = p.revision <;> simp [rev]
    · obtain ⟨r,_,call,rfl,spec⟩ := filter_items_exact rows ranges key p rep
      simp only [Vec.deref_eq,call,bind_ok]
      cases r <;> exact (ret rfl).same (fun out => by simp [Pick,rev,FilterUpdate,spec])
    · exact (ret rfl).same (fun out => by simp [Pick,rev,HostFault])
  case PartialBatch.Batch revision failures =>
    by_cases rev : revision = p.revision <;> simp [rev]
    · obtain ⟨⟨r,slots⟩,_,call,rfl,spec⟩ := records_failures p.domain p.statuses failures
      simp only [call,bind_ok]
      exact (ret rfl).same (fun out => by
        simp only [Pick, rev, true_and, not_true_eq_false, false_and, or_false, BatchUpdateResult, spec]
        constructor
        · rintro ⟨_,_,eq,rfl⟩; cases eq; rfl
        · rintro rfl; exact ⟨r,slots,rfl,rfl⟩)
    · exact (ret rfl).same (fun out => by simp [Pick,rev,HostFault])
  all_goals
    rename_i expected supplied revision outcome
    by_cases both : supplied = expected ∧ revision = p.revision
    · obtain ⟨same,rev⟩ := both
      cases outcome with
      | Allowed =>
        simp only [same,rev,decide_true,bind_ok,ite_true]
        exact (ret rfl).same (fun out => by simp [PolicyReport,Pick,same,rev])
      | Denied permission resource =>
        simp only [same,rev,decide_true,bind_ok,ite_true]
        exact (SchemaRules.bind_fact (NamedPolicy.denial_exact p.domain permission resource rep) fun _ _ => ret rfl).same
          (fun out => by simp [PolicyReport,Pick,same,rev])
    · by_cases same : supplied = expected <;> by_cases rev : revision = p.revision
      · exact (both ⟨same,rev⟩).elim
      all_goals
        simp [same,rev]
        exact (ret rfl).same (fun out => by simp [PolicyReport,Pick,same,rev,HostFault])

#print axioms apply_evidence
end AuthzProof.Enforcement
