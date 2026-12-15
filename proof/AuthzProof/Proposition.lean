module
public import AuthzProof.Expansion
public import AuthzProof.Policy

/-!
Proposition 3.1. On the binding domain of a catalog key, the expanded
rule test is equivalent to testing the original grant at the target.
The observation is indexed by the originating grant, not by a key, a
role, or the position of a selector within a role.
-/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Expansion AuthzProof.Selection AuthzProof.Decision
namespace AuthzProof.Proposition

abbrev Source := Std.Usize × policy.Grant

def OneMeaning (catalog : descriptor.Catalog) (key : descriptor.Key) : Prop :=
  key ∈ catalog.keys.val ∧
  ∀ other ∈ catalog.keys.val, other.permission.key = key.permission.key →
    other.permission = key.permission

def Applies (p : store.Policy) (cred : policy.Ceiling) (key : descriptor.Key)
    (t : name.Name) (g : policy.Grant) : Prop :=
  Covers g.scope t ∧ Selected p g key.permission ∧ Kept p g cred key

def Proven (source : Source) (f : policy.Facts) : Prop :=
  source.2.may_error = false ∨ Agrees f.evaluations.val source.1 .Succeeded

def Enabled (source : Source) (f : policy.Facts) : Prop :=
  Proven source f ∧ (source.2.predicate = none ∨
    ∃ id, source.2.predicate = some id ∧ Agrees f.predicates.val id true)

def Inactive (source : Source) (f : policy.Facts) (errors : policy.ErrorPolicy) : Prop :=
  (Proven source f ∧ ∃ id, source.2.predicate = some id ∧ Agrees f.predicates.val id false) ∨
  (errors = .SkipErrors ∧ source.2.may_error = true ∧
    Agrees f.evaluations.val source.1 .Failed)

def Direct (p : store.Policy) (cred : policy.Ceiling) (key : descriptor.Key)
    (t : name.Name) (f : policy.Facts) (errors : policy.ErrorPolicy) (sources : List Source) : Prop :=
  (∃ src ∈ sources, Applies p cred key t src.2 ∧ src.2.effect = .Permit ∧ Enabled src f) ∧
  ∀ src ∈ sources, Applies p cred key t src.2 → src.2.effect = .Forbid → Inactive src f errors

inductive Compilation (p : store.Policy) (catalog : descriptor.Catalog) (cred : policy.Ceiling) :
    List Source → List policy.Rule → Prop
  | nil : Compilation p catalog cred [] []
  | cons (expansion : Expanded p g cred catalog.keys.val origin rule)
      (tail : Compilation p catalog cred sources rules) :
      Compilation p catalog cred ((origin, g) :: sources) (rule :: rules)

theorem membership {p catalog cred g id rule key t}
    (unique : OneMeaning catalog key) (inDomain : ∃ pattern ∈ key.patterns.val, Hierarchy.Binds pattern t)
    (expansion : Expanded p g cred catalog.keys.val id rule) :
    Matches rule key.permission.key t ↔ Applies p cred key t g := by
  have scope := expansion.1.1
  rw [Matches, scope, expansion.2.1.membership]
  constructor
  · rintro ⟨above, other, mem, same, ⟨_, chosen⟩, kept⟩
    have perm := unique.2 other mem same
    refine ⟨above, perm ▸ chosen, ?_⟩
    simpa only [Kept, Limited, perm] using kept
  · rintro ⟨above, chosen, kept⟩
    exact ⟨above, key, unique.1, rfl, ⟨Hierarchy.reached_if_applicable inDomain above, chosen⟩, kept⟩

theorem projection {p catalog cred sources rules key t}
    (unique : OneMeaning catalog key) (inDomain : ∃ pattern ∈ key.patterns.val, Hierarchy.Binds pattern t)
    (compiled : Compilation p catalog cred sources rules) (f : policy.Facts) (errors : policy.ErrorPolicy) :
    Allows rules key.permission.key t f errors ↔ Direct p cred key t f errors sources := by
  suffices ((∃ r ∈ rules, Grants key.permission.key t f r) ↔
      ∃ src ∈ sources, Applies p cred key t src.2 ∧ src.2.effect = .Permit ∧ Enabled src f) ∧
    ((∀ r ∈ rules, ¬ Blocks key.permission.key t f errors r) ↔
      ∀ src ∈ sources, Applies p cred key t src.2 → src.2.effect = .Forbid → Inactive src f errors)
    from and_congr this.1 this.2
  induction compiled with
  | nil => simp
  | @cons g id rule sources rules expansion _ ih =>
    obtain ⟨_, effect, pred, risk, _, origin, _⟩ := expansion.1
    have applicable := membership unique inDomain expansion
    have positive : Grants key.permission.key t f rule ↔
        Applies p cred key t g ∧ g.effect = .Permit ∧ Enabled (id, g) f := by
      simp only [Grants, applicable, Positive, Enabled, Evidence.Observed, Evidence.EvaluationProven,
        Evidence.PredicateProven, Proven, risk, origin, effect, pred, and_true]
    have clear : ¬ Blocks key.permission.key t f errors rule ↔
        (Applies p cred key t g → g.effect = .Forbid → Inactive (id, g) f errors) := by
      simp [Blocks, applicable, Negative, Failed, Inactive, Evidence.Observed,
        Evidence.EvaluationProven, Evidence.EvaluationFailed, Evidence.PredicateProven,
        Proven, risk, origin, effect, pred]
      grind
    constructor
    · simp [positive, ih.1]
    · simp [clear, ih.2]

theorem evaluated_iff {p catalog cred sources key t} {rules : Slice policy.Rule}
    (unique : OneMeaning catalog key) (inDomain : ∃ pattern ∈ key.patterns.val, Hierarchy.Binds pattern t)
    (compiled : Compilation p catalog cred sources rules.val)
    (f : policy.Facts) (errors : policy.ErrorPolicy) :
    policy.decide rules key.permission.key t f errors = .ok .Allow ↔
      Direct p cred key t f errors sources := by
  rw [Decision.allow_iff]
  exact projection unique inDomain compiled f errors

end AuthzProof.Proposition
