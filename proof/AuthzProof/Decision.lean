module
public import AuthzProof.Evidence

/-!
§1.2. At a point, authorization requires a witness for a permit and
exclusion of *every* applicable forbid. A missing, contradictory, or
merely possible evaluation result is not an observation of failure.
-/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Decision

def Failed (q : Evidence.Point) (r : policy.Rule) (facts : policy.Facts) : Prop :=
  Evidence.Observed q r facts .Error

def Positive (q : Evidence.Point) (r : policy.Rule) (facts : policy.Facts) : Prop :=
  Evidence.Observed q r facts .Satisfied

def Negative (q : Evidence.Point) (r : policy.Rule) (facts : policy.Facts) : Prop :=
  Evidence.Observed q r facts .Unsatisfied

def Grants (key : Str) (target : name.Name) (facts : policy.Facts) (subject revision : Str)
    (r : policy.Rule) : Prop :=
  Matches r key target ∧ r.effect = .Permit ∧ Positive ⟨key,target,subject,revision⟩ r facts

def Blocks (key : Str) (target : name.Name) (facts : policy.Facts)
    (errors : policy.ErrorPolicy) (subject revision : Str) (r : policy.Rule) : Prop :=
  Matches r key target ∧ r.effect = .Forbid ∧ ¬ Negative ⟨key,target,subject,revision⟩ r facts ∧
    ¬ (errors = .SkipErrors ∧ Failed ⟨key,target,subject,revision⟩ r facts)

def Allows (rules : List policy.Rule) (key : Str) (target : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) : Prop :=
  (∃ r ∈ rules, Grants key target facts subject revision r) ∧
    ∀ r ∈ rules, ¬ Blocks key target facts errors subject revision r

structure RuleLaws : Prop where
  covers : PrefixTest
  selects : ∀ r key, policy.Rule.selects r key = .ok (decide (key ∈ r.keys.val))
  observation : ∀ (q : Evidence.Point) r facts, ∃ e, policy.Rule.observe r facts q.key q.target q.subject q.revision = .ok e ∧
    (e = .Satisfied ↔ Positive q r facts) ∧
    (e = .Unsatisfied ↔ Negative q r facts) ∧ (e = .Error ↔ Failed q r facts)

theorem RuleLaws.of_names (eq : TextEquality) (covers : PrefixTest) : RuleLaws := by
  refine ⟨covers, Evidence.selects eq, ?_⟩
  intro q rule facts
  obtain ⟨e, execution, spec⟩ := Evidence.observation eq q rule facts
  have iff_e (x : policy.Evidence) : e = x ↔ Evidence.Observed q rule facts x :=
    ⟨fun h => h ▸ spec, spec.unique⟩
  exact ⟨e, execution, iff_e _, iff_e _, iff_e _⟩

private theorem classify (laws : RuleLaws) (r : policy.Rule) (rs : List policy.Rule)
    (key : Str) (target : name.Name) (facts : policy.Facts)
    (errors : policy.ErrorPolicy) (subject revision : Str) (d : policy.Decision) :
    let step := policy.decide_loop.body key target facts errors subject revision ⟨r :: rs⟩ d
    (step = .ok (.done .Deny) ∧ Blocks key target facts errors subject revision r) ∨
    (∃ next, step = .ok (.cont (⟨rs⟩, next)) ∧ ¬ Blocks key target facts errors subject revision r ∧
      (next = .Allow ↔ d = .Allow ∨ Grants key target facts subject revision r)) := by
  obtain ⟨covered, lookup, hscope⟩ := laws.covers r.scope target
  obtain ⟨e, evaluated, yes, no, err⟩ := laws.observation ⟨key,target,subject,revision⟩ r facts
  have skip : policy.ErrorPolicy.Insts.CoreCmpPartialEqErrorPolicy.eq errors .SkipErrors =
      .ok (match errors with | .FailClosed => false | .SkipErrors => true) := by
    cases errors <;> rfl
  simp only [policy.decide_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok,
    lookup, laws.selects, evaluated, skip, Grants, Blocks, Matches, ← hscope, ← yes, ← no, ← err]
  cases covered with
  | false => exact .inr ⟨d, rfl, by simp, by simp⟩
  | true =>
    by_cases selected : key ∈ r.keys.val
    · cases errors <;> cases he : r.effect <;> cases e <;> simp [selected]
    · exact .inr ⟨d, by simp [selected], by simp [selected], by simp [selected]⟩

private theorem run (laws : RuleLaws) (rs : List policy.Rule) (key : Str)
    (target : name.Name) (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) (d : policy.Decision) :
    ∃ steps answer, steps ≤ rs.length + 1 ∧
    Runs (fun (it, a) => policy.decide_loop.body key target facts errors subject revision it a)
      (⟨rs⟩, d) steps (.ok answer) ∧
    (answer = .Allow ↔
      (d = .Allow ∨ ∃ r ∈ rs, Grants key target facts subject revision r) ∧
      ∀ r ∈ rs, ¬ Blocks key target facts errors subject revision r) := by
  induction rs generalizing d with
  | nil => exact ⟨1, d, Nat.le_refl _, .done rfl, by simp⟩
  | cons r rs ih =>
    rcases classify laws r rs key target facts errors subject revision d with ⟨halt, blocked⟩ |
      ⟨next, step, clear, granted⟩
    · exact ⟨1, .Deny, by omega, .done halt, by simp [blocked]⟩
    obtain ⟨steps, answer, bound, execution, spec⟩ := ih next
    refine ⟨steps + 1, answer, Nat.succ_le_succ bound, .cont step execution, ?_⟩
    rw [spec, granted]
    simp [clear, or_assoc]

theorem total_of_laws (laws : RuleLaws) (rules : Slice policy.Rule) (key : Str)
    (target : name.Name) (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    ∃ d, policy.decide rules key target facts errors subject revision = .ok d ∧
      (d = .Allow ↔ Allows rules.val key target facts errors subject revision) := by
  obtain ⟨_, answer, bound, execution, spec⟩ :=
    run laws rules.val key target facts errors subject revision .Deny
  exact ⟨answer, execution.iterate_eq bound, by simpa [Allows] using spec⟩

end AuthzProof.Decision
