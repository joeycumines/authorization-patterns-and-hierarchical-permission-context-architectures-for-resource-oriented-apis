module
public import AuthzProof.Triple
public meta import Lean.Elab.Tactic

/-! Following the equations of a computation that returned.

`mvcgen` splits every choice in front of a shared continuation and repeats the
continuation for each, which is exponential in long functions. `follow`
inverts the equations instead and visits a shared continuation once, for every
value that satisfies `Carry.holds`. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.Follow

/-- What is remembered of a value handed to a shared continuation. -/
class Carry (α : Type) where
  holds : α → Prop

instance (priority := low) : Carry α := ⟨fun _ => True⟩

theorem joined {α β : Type} [c : Carry α] {o : Aeneas.Bounded.Result β} {G : Prop}
    (F : α → Aeneas.Bounded.Result β)
    (B : (α → Aeneas.Bounded.Result β) → Aeneas.Bounded.Result β)
    (h : B F = o)
    (use : ∀ x, c.holds x → F x = o → G)
    (body : ∀ jp : α → Aeneas.Bounded.Result β, (∀ x, c.holds x → jp x = o → G) → B jp = o → G) : G :=
  body F use h

theorem reach {α β : Type} [c : Carry α] {o : Aeneas.Bounded.Result β} {G : Prop}
    {jp : α → Aeneas.Bounded.Result β} (use : ∀ x, c.holds x → jp x = o → G) {x : α}
    (h : jp x = o) (holds : c.holds x) : G := use x holds h

/-- A computation that returned did so step by step. -/
theorem passed {x : Aeneas.Bounded.Result α} {f : α → Aeneas.Bounded.Result β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | fail e => cases h
  | exhausted => cases h

/-- The value a successful `?` carries on. -/
theorem branch_continue {r : core.result.Result α ε} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

theorem branch_break {r : core.result.Result α ε} {e : core.result.Result Never ε}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Break e)) : ∃ x, r = .Err x := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

theorem residual_not {r : core.result.Result Never ε} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame ε) r = .ok (.Ok v)) : False := by
  rcases r with x | x
  · cases x
  · cases h

theorem residual_err {r : core.result.Result Never ε} {o : core.result.Result α ε}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame ε) r = .ok o) : ∃ x, o = .Err x := by
  rcases r with x | x
  · cases x
  · exact ⟨x, by cases h; rfl⟩

theorem chosen {c : Prop} [Decidable c] {α : Type} {a b : α} {o : α} {G : Prop}
    (h : (if c then a else b) = o) (pos : c → a = o → G) (neg : ¬c → b = o → G) : G := by
  split at h
  · exact pos ‹_› h
  · exact neg ‹_› h

open Lean Meta Elab Tactic

/-- The equation `h` and its left side. -/
meta def spot (h : Name) : MetaM (FVarId × Expr) := do
  let some decl := (← getLCtx).findFromUserName? h | throwError "no such equation"
  let type ← instantiateMVars decl.type
  let some (_, left, _) := type.eq? | throwError "not an equation"
  return (decl.fvarId, left.consumeMData)

/-- Reduce matches on known constructors, and applied functions, at the head. -/
meta partial def settle (e : Expr) : MetaM Expr := do
  let e := e.headBeta.consumeMData
  match ← reduceMatcher? e with
  | .reduced e => settle e
  | _ => return e

/-- Replace the left side of `h`. -/
meta def put (g : MVarId) (h : Name) (f : Expr → MetaM Expr) : MetaM MVarId := g.withContext do
  let some decl := (← getLCtx).findFromUserName? h | return g
  let type ← instantiateMVars decl.type
  let some (α, left, right) := type.eq? | return g
  let new ← f left
  g.replaceLocalDeclDefEq decl.fvarId (← mkAppOptM ``Eq #[some α, some new, some right])

/-- What a match inspects first that is not yet a constructor. -/
meta partial def blocker (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e.consumeMData
  if let some info := (← getEnv).find? (e.getAppFn.constName?.getD .anonymous) then
    if let .ctorInfo c := info then
      for x in e.getAppArgs[c.numParams...*] do
        if let some b ← blocker x then return some b
      return none
  if (← inferType (← inferType e)).isProp then return none
  return some e

/-- Split on what the head of `h : e = r` inspects. A shared continuation at the
    head is kept abstract; any other local value is substituted. -/
elab "follow_head " h:ident : tactic => withMainContext do
  let name := h.getId
  let goal ← getMainGoal
  let (id, left) ← spot name
  if let .letE n t v b _ := left then
    if t.isForall then
      let proof ← mkAppOptM ``joined #[none, none, none, none, some (← goal.getType), some v,
        some (.lam n t b .default), some (.fvar id)]
      let mut goals := []
      for g in ← goal.apply proof do
        let (_, g) ← (← g.clear id).introNP 2
        let (_, g) ← g.intro name
        goals := goals ++ [← put g name settle]
      replaceMainGoal goals
    else
      replaceMainGoal [← put goal name fun _ => settle (b.instantiate1 v)]
  else if left.isAppOf ``ite then
    let proof ← mkAppOptM ``chosen #[none, none, none, none, none, none, some (← goal.getType), some (.fvar id)]
    let mut goals := []
    for g in ← goal.apply proof do
      let (_, g) ← (← g.clear id).intro1P
      let (_, g) ← g.intro name
      goals := goals ++ [← put g name settle]
    replaceMainGoal goals
  else
    let some app ← matchMatcherApp? left | throwError "no choice at the head"
    for d in app.discrs do
      if let some x ← blocker d then
        let (g, v) ← if x.isFVar then pure (goal, x.fvarId!) else do
          let eq ← mkFreshUserName `eq
          let (_, vars, g) ← goal.generalizeHyp #[{ expr := x, hName? := some eq }] #[id]
          pure (g, vars[0]!)
        let goals ← (← g.cases v).mapM fun s => put s.mvarId name settle
        replaceMainGoal goals.toList
        return
    throwError "nothing to split"

/-- Follow the equations of a computation that returned. -/
syntax "follow " ident : tactic
macro_rules
  | `(tactic| follow $h:ident) => `(tactic| repeat' first
    | follow_head $h
    | (with_reducible_and_instances have step := passed $h; clear $h; obtain ⟨_, _, $h⟩ := step)
    | (with_reducible_and_instances exact (residual_not $h).elim)
    | (with_reducible_and_instances refine reach (by assumption) $h ?_; clear $h)
    | (cases $h:ident; done))

end AuthzProof.Follow
