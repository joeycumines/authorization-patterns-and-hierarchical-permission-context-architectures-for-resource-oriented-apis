module
public import AuthzProof.Decision

/-!
Request-only classification. An unconditional matching forbid that might
error still decides against the caller under fail-closed evaluation. A
positive answer cannot rely on any row predicate or possible fault.
-/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Decision

def Possible (k : Str) (t : name.Name) (r : policy.Rule) : Prop :=
  Matches r k t ∧ r.effect = .Permit

def Certain (k : Str) (t : name.Name) (r : policy.Rule) : Prop :=
  Possible k t r ∧ r.predicate = none ∧ r.may_error = false

def Objection (k : Str) (t : name.Name) (r : policy.Rule) : Prop :=
  Matches r k t ∧ r.effect = .Forbid

def Decisive (k : Str) (t : name.Name) (errors : policy.ErrorPolicy) (r : policy.Rule) : Prop :=
  Objection k t r ∧ r.predicate = none ∧ (r.may_error = false ∨ errors = .FailClosed)

def Refused (rs : List policy.Rule) (k : Str) (t : name.Name) (errors : policy.ErrorPolicy) :
    Prop := (¬ ∃ r ∈ rs, Possible k t r) ∨ ∃ r ∈ rs, Decisive k t errors r

def Established (rs : List policy.Rule) (k : Str) (t : name.Name) : Prop :=
  (∃ r ∈ rs, Certain k t r) ∧ ¬ ∃ r ∈ rs, Objection k t r

theorem Refused.excludes_allow {rs k t errors} (h : Refused rs k t errors) (f : policy.Facts) (subject revision : Str) :
    ¬ Allows rs k t f errors subject revision := by
  rintro ⟨⟨r, hr, seen, effect, _⟩, clear⟩
  rcases h with none | ⟨blocker, mem, hit, unconditional, stops⟩
  · exact none ⟨r, hr, seen, effect⟩
  apply clear blocker mem
  refine ⟨hit.1, hit.2, ?_, ?_⟩
  · simp [Negative, Evidence.Observed, Evidence.PredicateProven, unconditional]
  · rcases stops with never | strict
    · simp [Failed, Evidence.Observed, Evidence.EvaluationFailed, never]
    · simp [strict]

theorem Established.implies_allow {rs k t} (h : Established rs k t) (f : policy.Facts)
    (errors : policy.ErrorPolicy) (subject revision : Str) : Allows rs k t f errors subject revision := by
  obtain ⟨⟨r, hr, hit, unconditional, noError⟩, clear⟩ := h
  refine ⟨⟨r, hr, hit.1, hit.2, .inl noError, .inl ⟨unconditional, rfl⟩⟩, ?_⟩
  intro blocker mem block
  exact clear ⟨blocker, mem, block.1, block.2.1⟩

private theorem step (laws : RuleLaws) (r : policy.Rule) (rs : List policy.Rule)
    (k : Str) (t : name.Name) (errors : policy.ErrorPolicy) (p c b : Bool) :
    let next := policy.preview_loop.body k t errors ⟨r :: rs⟩ p c b
    (next = .ok (.done .Refuse) ∧ Decisive k t errors r) ∨
    (∃ p' c' b', next = .ok (.cont (⟨rs⟩, p', c', b')) ∧ ¬ Decisive k t errors r ∧
      (p' = true ↔ p = true ∨ Possible k t r) ∧
      (c' = true ↔ c = true ∨ Certain k t r) ∧
      (b' = true ↔ b = true ∨ Objection k t r)) := by
  obtain ⟨covered, lookup, hscope⟩ := laws.covers r.scope t
  have strict : policy.ErrorPolicy.Insts.CoreCmpPartialEqErrorPolicy.eq errors .FailClosed =
      .ok (match errors with | .FailClosed => true | .SkipErrors => false) := by
    cases errors <;> rfl
  simp only [policy.preview_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok,
    lookup, laws.selects, strict, Decisive, Objection, Certain, Possible, Matches, ← hscope]
  cases covered with
  | false => exact .inr ⟨p, c, b, rfl, by simp⟩
  | true =>
    by_cases h : k ∈ r.keys.val
    · cases r.effect <;> cases r.predicate <;> cases r.may_error <;> cases errors <;>
        simp [h, core.option.Option.is_none] <;> grind
    · exact .inr ⟨p, c, b, by simp [h]⟩

private theorem scan (laws : RuleLaws) (rs : List policy.Rule)
    (k : Str) (t : name.Name) (errors : policy.ErrorPolicy) (p c b : Bool) :
    ∃ steps v, steps ≤ rs.length + 1 ∧
      Runs (fun (it, p, c, b) => policy.preview_loop.body k t errors it p c b)
        (⟨rs⟩, p, c, b) steps (.ok v) ∧
      (v = .Refuse ↔ ¬ (p = true ∨ ∃ r ∈ rs, Possible k t r) ∨
        ∃ r ∈ rs, Decisive k t errors r) ∧
      (v = .Allowed ↔ (p = true ∨ ∃ r ∈ rs, Possible k t r) ∧
        (c = true ∨ ∃ r ∈ rs, Certain k t r) ∧ ¬ (b = true ∨ ∃ r ∈ rs, Objection k t r)) := by
  induction rs generalizing p c b with
  | nil =>
    refine ⟨1, if p then (if c && !b then .Allowed else .Pending) else .Refuse,
      Nat.le_refl _, .done ?_, ?_⟩
    · cases p <;> cases c <;> cases b <;> rfl
    · cases p <;> cases c <;> cases b <;> simp
  | cons r rs ih =>
    rcases step laws r rs k t errors p c b with ⟨stop, fatal⟩ |
      ⟨p', c', b', more, clear, permit, certain, objection⟩
    · refine ⟨1, .Refuse, by omega, .done stop, ?_⟩
      simp [fatal, fatal.1]
    obtain ⟨n, v, limit, execution, denied, allowed⟩ := ih p' c' b'
    refine ⟨n + 1, v, Nat.succ_le_succ limit, .cont more execution, ?_⟩
    rw [denied, allowed, permit, certain, objection]
    simp [clear, or_assoc]

theorem preview_of_laws (laws : RuleLaws) (rules : Slice policy.Rule)
    (k : Str) (t : name.Name) (errors : policy.ErrorPolicy) :
    ∃ v, policy.preview rules k t errors = .ok v ∧
      (v = .Refuse ↔ Refused rules.val k t errors) ∧
      (v = .Allowed ↔ Established rules.val k t) ∧
      (v = .Pending ↔ ¬ Refused rules.val k t errors ∧ ¬ Established rules.val k t) := by
  obtain ⟨_, v, limit, run, deny, allow⟩ := scan laws rules.val k t errors false false false
  have refuse : v = .Refuse ↔ Refused rules.val k t errors := by simpa [Refused] using deny
  have grant : v = .Allowed ↔ Established rules.val k t := by
    simp only [Bool.false_eq_true, false_or] at allow
    rw [allow]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨r, mem, certain⟩ := h.1
    exact ⟨r, mem, certain.1⟩
  refine ⟨v, run.iterate_eq limit, refuse, grant, ?_⟩
  rw [← refuse, ← grant]
  cases v <;> simp

end AuthzProof.Decision
