module
public import AuthzProof.PolicyDecision
public import AuthzProof.Status

/-! §1.2 and §4.3. A point continuation belongs to a particular storage
version and canonical spelling. In particular a missing or conflicting
report is not a reported evaluation error. A mismatched observation is
a host error; an absent or nonmember row cannot establish a permit. -/
@[expose] public section
open Aeneas.Bounded authz server.point
namespace AuthzProof.PointFinish

abbrev Answer := core.result.Result Point server.Status

def Coherent (d : PointRead) (o : server.Observation) : Prop :=
  d.revision = o.revision ∧ d.demand.target.path = o.name.path

def Grants (d : PointRead) (o : server.Observation) : Prop :=
  ∃ f, o.row = .Member f ∧
    Decision.Allows d.rules.val (Handler.publicFields d.refusal).permission d.demand.target f d.errors d.subject d.revision

def Fault (d : PointRead) : server.Status :=
  ⟨.Single .ServerFault,d.refusal.domain,d.refusal.alerts⟩

inductive Responds (d : PointRead) (o : server.Observation) : Answer → Prop
  | mismatch (wrong : ¬ Coherent d o) : Responds d o (.Err (Fault d))
  | granted (same : Coherent d o) (witness : Grants d o) :
      Responds d o (.Ok (.Allowed d.refusal.alerts))
  | refused (same : Coherent d o) (no : ¬ Grants d o) :
      Responds d o (.Ok (.Denied d.refusal))

theorem total (d : PointRead) (o : server.Observation) :
    ∃ a, PointRead.finish d o = .ok a ∧ Responds d o a := by
  unfold PointRead.finish
  rw [stringNe, bind_ok]
  by_cases rev : d.revision = o.revision
  · simp only [rev, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    have ne : core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName
        d.demand.target o.name = .ok (!decide (d.demand.target.path = o.name.path)) :=
      stringNe _ _
    rw [ne, bind_ok]
    by_cases target : d.demand.target.path = o.name.path
    · have same : Coherent d o := ⟨rev, target⟩
      simp only [target, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      cases row : o.row with
      | Absent | NonMember => exact ⟨_, rfl, .refused same (by simp [Grants, row])⟩
      | Member facts =>
        obtain ⟨decision, run, allow, deny⟩ := Decision.decision d.rules (Handler.publicFields d.refusal).permission
          d.demand.target facts d.errors d.subject d.revision
        rw [rev] at run
        simp only [alloc.vec.Vec.deref, (Handler.status_views d.refusal).2.2.2.2.1,
          alloc.string.String.deref,alloc.string.String.as_str,run,bind_ok]
        cases decision with
        | Allow => exact ⟨_, rfl, .granted same ⟨facts, row, allow.mp rfl⟩⟩
        | Deny => exact ⟨_, rfl, .refused same (by simp [Grants, row, deny.mp rfl])⟩
    · simp only [target, decide_false, Bool.not_false, ite_true]
      exact ⟨_, rfl, .mismatch (fun h => target h.2)⟩
  · simp only [rev, decide_false, Bool.not_false, ite_true]
    exact ⟨_, rfl, .mismatch (fun h => rev h.1)⟩

theorem exact_answer (d : PointRead) (o : server.Observation) (a : Answer) :
    PointRead.finish d o = .ok a ↔ Responds d o a := by
  obtain ⟨b, run, spec⟩ := total d o
  rw [run, Result.ok.injEq]
  constructor
  · rintro rfl; exact spec
  · intro h
    cases spec <;> cases h <;> first | rfl | contradiction

#print axioms exact_answer
end AuthzProof.PointFinish
