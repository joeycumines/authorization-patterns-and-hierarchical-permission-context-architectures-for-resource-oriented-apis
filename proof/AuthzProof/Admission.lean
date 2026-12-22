module
public import AuthzProof.GrantCheck
public import AuthzProof.Composition
public import AuthzProof.Roles

/-! Admission of a raw grant precedes attenuation (§§3.2–3.3, 3.5).
    A malformed ceiling or forbid cannot be ignored because the credential
    would have removed the corresponding permit. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Expansion (Checked)
namespace AuthzProof.Admission

def Resource (c : descriptor.Catalog) (s : name.Name) : Prop :=
  s.segments.val ≠ [] ∧ ∃ r ∈ c.resources.val, ∃ p ∈ r.patterns.val,
    Hierarchy.Reaches p s ∧
    (s.segments.val.length = p.atoms.val.length ∨ s.segments.val.length % 2 = 0)

def Site (c : descriptor.Catalog) (s : name.Name) : Prop :=
  s.segments.val = [] ∨ Resource c s

def ResourceLaw (c : descriptor.Catalog) : Prop :=
  ∀ s, ∃ b, descriptor.Catalog.is_resource c s = .ok b ∧ (b = true ↔ Resource c s)

def LimitLaw (valid : policy.Ceiling → Prop) : Prop :=
  ∀ limit, Exact (policy.expand.Ceiling.validate limit) (Check (valid limit) .InvalidResourceType)

theorem site {c} (law : ResourceLaw c) (s : name.Name) :
    Exact (policy.expand.Catalog.scope c s) (Check (Site c s) .InvalidScope) := by
  by_cases root : s.segments.val = []
  · exact .accept (by simp [policy.expand.Catalog.scope, nameIsRoot, root]) (.inl root)
  obtain ⟨b, found, spec⟩ := law s
  cases b
  · exact .reject (by simp [policy.expand.Catalog.scope, nameIsRoot, root, found])
      (by simp [Site, root, ← spec])
  · exact .accept (by simp [policy.expand.Catalog.scope, nameIsRoot, root, found])
      (.inr (spec.mp rfl))

def Choice (c : descriptor.Catalog) (p : policy.document.Policy) (authoring : Bool) :
    policy.Selection → Checked Unit → Prop
  | .Roles names => Roles.NamesMeaning p names
  | .Selectors xs => Authoring.SelectorMeaning c xs authoring

def Additive (g : policy.Grant) : Prop :=
  g.effect = .Permit ∧ g.predicate = none ∧ g.may_error = false

def PredicateOK (g : policy.Grant) : Prop :=
  ∀ pred, g.predicate = some pred → pred.bytes.val ≠ []

def Guardrail (g : policy.Grant) (direct : Bool) : Checked Unit → Prop :=
  FollowedBy (Check (direct = true → Additive g) .NotAdditive)
    (fun _ => Check (PredicateOK g) .InvalidPredicate)

def Grant (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : policy.document.Policy)
    (g : policy.Grant) (direct authoring : Bool) : Checked Unit → Prop :=
  FollowedBy (Check (Site c g.scope) .InvalidScope) fun _ =>
  FollowedBy (Check (¬ Grants.AsWritten p c g.scope) .InvalidScope) fun _ =>
  FollowedBy (Check (valid g.ceiling) .InvalidResourceType) fun _ =>
  FollowedBy (Choice c p authoring g.selection) fun _ =>
    Guardrail g direct

theorem grant_ok {valid c p g direct authoring} :
    Grant valid c p g direct authoring (.Ok ()) ↔
      Site c g.scope ∧ ¬ Grants.AsWritten p c g.scope ∧ valid g.ceiling ∧ Choice c p authoring g.selection (.Ok ()) ∧
      (direct = true → Additive g) ∧ PredicateOK g := by
  have singleton (P : Unit → Prop) : (∃ x, P x) ↔ P () :=
    ⟨by rintro ⟨⟨⟩, h⟩; exact h, fun h => ⟨(), h⟩⟩
  simp [Grant, Guardrail, Check, singleton]

theorem additive_guard {valid c p g authoring} (h : Grant valid c p g true authoring (.Ok ())) :
    Additive g := (grant_ok.mp h).2.2.2.2.1 rfl

private theorem guardrail_total (g : policy.Grant) (direct : Bool) :
    ∃ r, Guardrail g direct r := by
  by_cases ok : direct = true → Additive g
  · by_cases pred : PredicateOK g
    · exact ⟨.Ok (), .inr ⟨(), ok, pred⟩⟩
    · exact ⟨.Err .InvalidPredicate, .inr ⟨(), ok, pred, rfl⟩⟩
  · exact ⟨.Err .NotAdditive, .inl ⟨_, ⟨ok, rfl⟩, rfl⟩⟩

private theorem guardrail_unique {g direct r s}
    (h : Guardrail g direct r) (k : Guardrail g direct s) : r = s := by
  cases r <;> cases s <;> simp [Guardrail, Check] at * <;> grind

private theorem finish {g direct} {call : Result (Checked Unit)}
    (run : ∀ r, Guardrail g direct r → call = .ok r) : Exact call (Guardrail g direct) := by
  obtain ⟨r, ok⟩ := guardrail_total g direct
  exact .of_total ⟨r, run r ok, ok⟩ (fun _ _ => guardrail_unique)

theorem check_grant {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) (p : policy.document.Policy) (g : policy.Grant)
    (direct authoring : Bool) :
    Exact (policy.expand.check_grant c p g direct authoring)
      (Grant valid c p g direct authoring) := by
  unfold policy.expand.check_grant Grant
  refine Exact.chain (site resource g.scope) (by intros; rfl) ?_
  intro _ _
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨blocked, run, law⟩ := Grants.as_written p c g.scope
  rw [run, bind_ok]
  cases blocked
  case true =>
    simp only [ite_true]
    have forbidden := law.mp rfl
    exact Exact.of_total ⟨_, rfl, .inl ⟨_, ⟨fun denied => denied forbidden, rfl⟩, rfl⟩⟩ (by
      intro r s h k
      simp [FollowedBy, Check, forbidden] at h k
      grind)
  have allowed : ¬ Grants.AsWritten p c g.scope := fun h => Bool.false_ne_true (law.mpr h)
  simp only [Bool.false_eq_true, ite_false, check_pass allowed]
  refine Exact.chain (limit g.ceiling) (by intros; rfl) ?_
  intro _ _
  simp only [bind_ok]
  cases choice : g.selection
  case' Roles ns =>
    have names : Exact (policy.expand.Policy.validate_names p ns) (Roles.NamesMeaning p ns) :=
      ⟨(Roles.names p ns).imp (fun _ h => h.1), Roles.names_iff p ns⟩
    simp only [Choice, alloc.vec.Vec.deref_eq]
    refine Exact.chain names (by intros; rfl) ?_
  case' Selectors xs =>
    have selectors : Exact (policy.expand.Catalog.selectors c xs authoring)
        (Authoring.SelectorMeaning c xs authoring) :=
      ⟨(Authoring.selectors_total c bound xs authoring).imp (fun _ h => h.1),
       Authoring.selectors_iff c bound xs authoring⟩
    simp only [Choice, alloc.vec.Vec.deref_eq]
    refine Exact.chain selectors (by intros; rfl) ?_
  all_goals
    intro _ _
    apply finish
    intro r h
    have forbid : policy.Effect.Insts.CoreCmpPartialEqEffect.eq g.effect .Forbid =
        .ok (match g.effect with | .Permit => false | .Forbid => true) := by
      cases g.effect <;> rfl
    simp only [bind_ok, forbid]
    cases direct <;> cases hp : g.predicate <;> cases he : g.effect <;>
      cases r <;>
      simp [core.option.Option.is_some,
        Guardrail, Check, Additive, PredicateOK, he, hp, textIsEmpty] at h ⊢ <;> grind

end AuthzProof.Admission
