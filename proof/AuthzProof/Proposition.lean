module
public import AuthzProof.Expansion
public import AuthzProof.PolicyDecision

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

def Applies (p : policy.document.Policy) (sites : List policy.ScopedCeiling) (cred : policy.Ceiling) (key : descriptor.Key)
    (t : name.Name) (g : policy.Grant) : Prop :=
  Covers g.scope t ∧ Selected p g key.permission ∧ Kept sites g cred key

def Proven (q : Evidence.Point) (source : Source) (f : policy.Facts) : Prop :=
  source.2.may_error = false ∨ Evidence.Reported q source.1 source.2.scope source.2.effect f .Succeeded

def Enabled (q : Evidence.Point) (source : Source) (f : policy.Facts) : Prop :=
  Proven q source f ∧ (source.2.predicate = none ∨
    ∃ id, source.2.predicate = some id ∧ Agrees f.predicates.val id true)

def Inactive (q : Evidence.Point) (source : Source) (f : policy.Facts) (errors : policy.ErrorPolicy) : Prop :=
  (Proven q source f ∧ ∃ id, source.2.predicate = some id ∧ Agrees f.predicates.val id false) ∨
  (errors = .SkipErrors ∧ source.2.may_error = true ∧
    Evidence.Reported q source.1 source.2.scope source.2.effect f .Failed)

def Direct (p : policy.document.Policy) (sites : List policy.ScopedCeiling) (cred : policy.Ceiling) (key : descriptor.Key)
    (t : name.Name) (f : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) (sources : List Source) : Prop :=
  (∃ src ∈ sources, Applies p sites cred key t src.2 ∧ src.2.effect = .Permit ∧ Enabled ⟨key.permission.key,t,subject,revision⟩ src f) ∧
  ∀ src ∈ sources, Applies p sites cred key t src.2 → src.2.effect = .Forbid → Inactive ⟨key.permission.key,t,subject,revision⟩ src f errors

inductive Compilation (p : policy.document.Policy) (sites : List policy.ScopedCeiling) (catalog : descriptor.Catalog) (cred : policy.Ceiling) :
    List Source → List policy.Rule → Prop
  | nil : Compilation p sites catalog cred [] []
  | cons (expansion : Expanded p sites g cred catalog.keys.val origin rule)
      (tail : Compilation p sites catalog cred sources rules) :
      Compilation p sites catalog cred ((origin, g) :: sources) (rule :: rules)

theorem membership {p sites catalog cred g id rule key t}
    (unique : OneMeaning catalog key) (inDomain : ∃ pattern ∈ key.patterns.val, Hierarchy.Binds pattern t)
    (nonempty : Hierarchy.NonemptySegments t)
    (expansion : Expanded p sites g cred catalog.keys.val id rule) :
    Matches rule key.permission.key t ↔ Applies p sites cred key t g := by
  have scope := expansion.1.1
  rw [Matches, scope, expansion.2.1.membership]
  constructor
  · rintro ⟨above, other, mem, same, ⟨_, chosen⟩, kept⟩
    have perm := unique.2 other mem same
    refine ⟨above, perm ▸ chosen, ?_⟩
    simpa only [Kept, Limited, perm] using kept
  · rintro ⟨above, chosen, kept⟩
    exact ⟨above, key, unique.1, rfl, ⟨Hierarchy.reached_if_applicable inDomain above nonempty, chosen⟩, kept⟩

theorem projection {p sites catalog cred sources rules key t}
    (unique : OneMeaning catalog key) (inDomain : ∃ pattern ∈ key.patterns.val, Hierarchy.Binds pattern t)
    (nonempty : Hierarchy.NonemptySegments t)
    (compiled : Compilation p sites catalog cred sources rules) (f : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    Allows rules key.permission.key t f errors subject revision ↔ Direct p sites cred key t f errors subject revision sources := by
  suffices ((∃ r ∈ rules, Grants key.permission.key t f subject revision r) ↔
      ∃ src ∈ sources, Applies p sites cred key t src.2 ∧ src.2.effect = .Permit ∧ Enabled ⟨key.permission.key,t,subject,revision⟩ src f) ∧
    ((∀ r ∈ rules, ¬ Blocks key.permission.key t f errors subject revision r) ↔
      ∀ src ∈ sources, Applies p sites cred key t src.2 → src.2.effect = .Forbid → Inactive ⟨key.permission.key,t,subject,revision⟩ src f errors)
    from and_congr this.1 this.2
  induction compiled with
  | nil => simp
  | @cons g id rule sources rules expansion _ ih =>
    obtain ⟨scope, effect, pred, risk, _, origin, _⟩ := expansion.1
    have applicable := membership unique inDomain nonempty expansion
    have positive : Grants key.permission.key t f subject revision rule ↔
        Applies p sites cred key t g ∧ g.effect = .Permit ∧ Enabled ⟨key.permission.key,t,subject,revision⟩ (id, g) f := by
      simp only [Grants, applicable, Positive, Enabled, Evidence.Observed, Evidence.EvaluationProven,
        Evidence.PredicateProven, Proven, risk, origin, effect, pred, scope, and_true]
    have clear : ¬ Blocks key.permission.key t f errors subject revision rule ↔
        (Applies p sites cred key t g → g.effect = .Forbid → Inactive ⟨key.permission.key,t,subject,revision⟩ (id, g) f errors) := by
      simp [Blocks, applicable, Negative, Failed, Inactive, Evidence.Observed,
        Evidence.EvaluationProven, Evidence.EvaluationFailed, Evidence.PredicateProven,
        Proven, risk, origin, effect, pred, scope]
      grind
    constructor
    · simp [positive, ih.1]
    · simp [clear, ih.2]

theorem evaluated_iff {p sites catalog cred sources key t} {rules : Slice policy.Rule}
    (unique : OneMeaning catalog key) (inDomain : ∃ pattern ∈ key.patterns.val, Hierarchy.Binds pattern t)
    (nonempty : Hierarchy.NonemptySegments t)
    (compiled : Compilation p sites catalog cred sources rules.val)
    (f : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    policy.decide rules key.permission.key t f errors subject revision = .ok .Allow ↔
      Direct p sites cred key t f errors subject revision sources := by
  rw [Decision.allow_iff]
  exact projection unique inDomain nonempty compiled f errors subject revision

end AuthzProof.Proposition
