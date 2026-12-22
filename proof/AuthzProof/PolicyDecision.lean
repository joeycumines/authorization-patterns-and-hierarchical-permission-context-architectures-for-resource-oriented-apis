module
public import AuthzProof.Cover
public import AuthzProof.Preview

/-! §1.2: exact permit and forbid semantics with no implementation
premises on matching, observation, or the length of the rule set. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof

namespace Decision

theorem ruleLaws : RuleLaws := RuleLaws.of_names textEquality prefixTest

theorem decision (rules : Slice policy.Rule) (k : Str) (t : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    ∃ d, policy.decide rules k t facts errors subject revision = .ok d ∧
      (d = .Allow ↔ Allows rules.val k t facts errors subject revision) ∧
      (d = .Deny ↔ ¬ Allows rules.val k t facts errors subject revision) := by
  obtain ⟨d, eq, spec⟩ := total_of_laws ruleLaws rules k t facts errors subject revision
  exact ⟨d, eq, spec, by rw [← spec]; cases d <;> simp⟩

theorem allow_iff (rules : Slice policy.Rule) (k : Str) (t : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    policy.decide rules k t facts errors subject revision = .ok .Allow ↔ Allows rules.val k t facts errors subject revision := by
  obtain ⟨d, result, allow, _⟩ := decision rules k t facts errors subject revision
  rw [result, Result.ok.injEq, allow]

theorem deny_iff (rules : Slice policy.Rule) (k : Str) (t : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    policy.decide rules k t facts errors subject revision = .ok .Deny ↔ ¬ Allows rules.val k t facts errors subject revision := by
  obtain ⟨d, result, _, deny⟩ := decision rules k t facts errors subject revision
  rw [result, Result.ok.injEq, deny]

theorem screening (rules : Slice policy.Rule) (k : Str) (t : name.Name)
    (errors : policy.ErrorPolicy) :
    ∃ v, policy.preview rules k t errors = .ok v ∧
      (v = .Refuse ↔ Refused rules.val k t errors) ∧
      (v = .Allowed ↔ Established rules.val k t) ∧
      (v = .Pending ↔ ¬ Refused rules.val k t errors ∧ ¬ Established rules.val k t) :=
  preview_of_laws ruleLaws rules k t errors

theorem refusal_before_lookup {rules : Slice policy.Rule} {k t errors}
    (known : policy.preview rules k t errors = .ok .Refuse) (facts : policy.Facts) (subject revision : Str) :
    policy.decide rules k t facts errors subject revision = .ok .Deny := by
  obtain ⟨_, result, refused, _⟩ := screening rules k t errors
  rw [result] at known
  exact (deny_iff ..).mpr ((refused.mp (Result.ok.inj known)).excludes_allow facts subject revision)

theorem independent_of_row {rules : Slice policy.Rule} {k t errors}
    (known : policy.preview rules k t errors = .ok .Allowed) (facts : policy.Facts) (subject revision : Str) :
    policy.decide rules k t facts errors subject revision = .ok .Allow := by
  obtain ⟨_, result, _, established, _⟩ := screening rules k t errors
  rw [result] at known
  exact (allow_iff ..).mpr ((established.mp (Result.ok.inj known)).implies_allow facts errors subject revision)

end Decision

end AuthzProof
