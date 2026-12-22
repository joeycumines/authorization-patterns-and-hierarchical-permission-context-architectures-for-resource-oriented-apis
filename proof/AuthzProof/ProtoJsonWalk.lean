module
public import AuthzProof.Triple

/-! Sequential reading of repeated items and object members. A refusal stops
    before the next member; state produced along a refused path is not returned
    to the caller of the request decoder. -/

@[expose] public section
open Aeneas.Bounded Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

abbrev Answer (α ε : Type) := core.result.Result α ε

inductive Walk {α σ ε : Type} (visit : α → σ → Answer σ ε → Prop) :
    List α → σ → Answer σ ε → Prop
  | finished {s} : Walk visit [] s (.Ok s)
  | refused {a rest s e} (here : visit a s (.Err e)) :
      Walk visit (a :: rest) s (.Err e)
  | continued {a rest s next result} (here : visit a s (.Ok next))
      (later : Walk visit rest next result) : Walk visit (a :: rest) s result

theorem Walk.unique {α σ ε : Type} {visit : α → σ → Answer σ ε → Prop}
    (deterministic : ∀ a s x y, visit a s x → visit a s y → x = y)
    {rest s first second} (h : Walk visit rest s first) (h' : Walk visit rest s second) :
    first = second := by
  induction h generalizing second with
  | finished => cases h'; rfl
  | refused here =>
    cases h' with
    | refused other => exact deterministic _ _ _ _ here other
    | continued other _ => cases deterministic _ _ _ _ here other
  | continued here later ih =>
    cases h' with
    | refused other => cases deterministic _ _ _ _ here other
    | continued other later' =>
      have eq := core.result.Result.Ok.inj (deterministic _ _ _ _ here other)
      subst_vars
      exact ih later'

/-- The work attached to one generated step either consumes one element or
    accounts for the complete remaining outcome. -/
def WalkStep {α σ ε τ β : Type} (visit : α → σ → Answer σ ε → Prop)
    (live : τ → Prop) (remaining : τ → List α) (view : τ → σ) (finish : β → Answer σ ε)
    (state : τ) : ControlFlow τ β → Prop
  | .cont next => live next ∧
      ∃ a, remaining state = a :: remaining next ∧ visit a (view state) (.Ok (view next))
  | .done result => Walk visit (remaining state) (view state) (finish result)

theorem walk_sound {α σ ε τ β : Type} [LoopBound τ]
    {body : τ → Result (ControlFlow τ β)} (visit : α → σ → Answer σ ε → Prop)
    (live : τ → Prop) (remaining : τ → List α) (view : τ → σ) (finish : β → Answer σ ε)
    (step : ∀ state, live state → ⦃⌜True⌝⦄ body state ⦃⇓? flow =>
      ⌜WalkStep visit live remaining view finish state flow⌝⦄) (state : τ) (start : live state) :
    ⦃⌜True⌝⦄ loop body state ⦃⇓? result =>
      ⌜Walk visit (remaining state) (view state) (finish result)⌝⦄ := by
  have finite {start steps r} (run : Runs body start steps r) :
      live start → ∀ result, r = .ok result → Walk visit (remaining start) (view start) (finish result) := by
    induction run with
    | done run =>
      intro valid result eq
      cases eq
      exact of_ok (step _ valid) trivial run
    | fail _ => intro _ _ eq; cases eq
    | cont run _ ih =>
      intro valid result eq
      obtain ⟨next, a, cons, here⟩ := of_ok (step _ valid) trivial run
      rw [cons]
      exact .continued here (ih next result eq)
  apply partial_iff.mpr
  intro _ result run
  obtain ⟨_, _, finiteRun⟩ := iterate_sound run (by intro e; cases e)
  exact finite finiteRun start result rfl

theorem walk_exact {α σ ε τ β : Type} [LoopBound τ]
    {body : τ → Result (ControlFlow τ β)} (visit : α → σ → Answer σ ε → Prop)
    (live : τ → Prop) (remaining : τ → List α) (view : τ → σ) (finish : β → Answer σ ε)
    (step : ∀ state, live state → ⦃⌜True⌝⦄ body state ⦃⇓? flow =>
      ⌜WalkStep visit live remaining view finish state flow⌝⦄)
    (deterministic : ∀ a s x y, visit a s x → visit a s y → x = y)
    (state : τ) (start : live state) (totalLoop : ⦃⌜True⌝⦄ loop body state ⦃⇓ _ => ⌜True⌝⦄)
    (expected : Answer σ ε) :
    (∃ r, loop body state = .ok r ∧ finish r = expected) ↔
      Walk visit (remaining state) (view state) expected := by
  obtain ⟨r, run, _⟩ := total totalLoop trivial
  have actual := of_ok (walk_sound visit live remaining view finish step state start) trivial run
  constructor
  · rintro ⟨other, otherRun, eq⟩
    have same := Result.ok.inj (run.symm.trans otherRun)
    have exactResult := (congrArg finish same).trans eq
    exact exactResult ▸ actual
  · intro specification
    exact ⟨r, run, actual.unique deterministic specification⟩

end AuthzProof.ProtoJson
