module
public import AuthzProof.Lookup
public import AuthzProof.Selectors
public import AuthzProof.Hierarchy

/-! Scope and selector half of §3.3. Resolution uses the original grant's
    effect, even when the match is through a named role. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Selectors (Selects Permits)
namespace AuthzProof.Selection

def InRole (p : policy.document.Policy) (id : Str) (perm : descriptor.Permission)
    (effect : policy.Effect) : Prop :=
  ∃ r, Scan.First (fun r => r.name = id) p.roles.val r ∧
    ∃ s ∈ r.selectors.val, Selects s perm effect

def Selected (p : policy.document.Policy) (g : policy.Grant) (perm : descriptor.Permission) : Prop :=
  match g.selection with
  | .Selectors selectors => ∃ s ∈ selectors.val, Selects s perm g.effect
  | .Roles names => ∃ id ∈ names.val, InRole p id perm g.effect

theorem selects (xs : Slice policy.Selector) (perm : descriptor.Permission) (effect : policy.Effect) :
    ∃ b, policy.expand.selects xs perm effect = .ok b ∧
      (b = true ↔ ∃ s ∈ xs.val, Selects s perm effect) := by
  apply Scan.any (policy.expand.selects_loop.body perm effect) _ rfl _ xs.val
  intro x rest
  obtain ⟨b, eq, spec⟩ := Selectors.selects textEquality x perm effect
  simp only [policy.expand.selects_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, eq]
  cases b
  · exact .inr ⟨fun h => Bool.false_ne_true (spec.mpr h), rfl⟩
  · exact .inl ⟨spec.mp rfl, rfl⟩

theorem roles (p : policy.document.Policy) (names : Slice Str) (perm : descriptor.Permission)
    (effect : policy.Effect) :
    ∃ b, policy.expand.Policy.roles_select p names perm effect = .ok b ∧
      (b = true ↔ ∃ id ∈ names.val, InRole p id perm effect) := by
  apply Scan.any (policy.expand.Policy.roles_select_loop.body p perm effect) _ rfl _ names.val
  intro id rest
  obtain ⟨found, eq, spec⟩ := Lookup.role p id
  simp only [policy.expand.Policy.roles_select_loop.body, core.slice.iter.IteratorSliceIter.next,
    bind_ok, eq]
  cases found with
  | none =>
    refine .inr ⟨?_, rfl⟩
    rintro ⟨r, first, _⟩
    exact spec r first.mem first.1
  | some r =>
    obtain ⟨b, hit, exactHit⟩ := selects r.selectors perm effect
    have first : Scan.First (fun r => r.name = id) p.roles.val r := spec
    have relevant : InRole p id perm effect ↔ b = true := by
      constructor
      · rintro ⟨r', first', selector⟩
        cases first.unique first'
        exact exactHit.mpr selector
      · exact fun h => ⟨r, first, exactHit.mp h⟩
    simp only [relevant, alloc.vec.Vec.deref_eq, hit, bind_ok]
    cases b <;> simp

theorem grant (p : policy.document.Policy) (g : policy.Grant) (perm : descriptor.Permission) :
    ∃ b, policy.expand.Policy.matches p g perm = .ok b ∧ (b = true ↔ Selected p g perm) := by
  unfold policy.expand.Policy.matches Selected
  cases g.selection with
  | Roles names => exact roles p names perm g.effect
  | Selectors xs => exact selects xs perm g.effect

def Survives (p : policy.document.Policy) (s : name.Name) (perm : descriptor.Permission) : Prop :=
  ∀ site ∈ p.ceilings.val, Covers site.scope s → Permits site.ceiling perm

theorem survives (p : policy.document.Policy) (s : name.Name) (perm : descriptor.Permission) :
    ∃ b, policy.expand.Policy.survives p s perm = .ok b ∧
      (b = true ↔ Survives p s perm) := by
  unfold Survives
  apply Scan.all (policy.expand.Policy.survives_loop.body s perm)
    (fun site => Covers site.scope s → Permits site.ceiling perm) rfl _ p.ceilings.val
  intro site rest
  obtain ⟨a, eq, applicable⟩ := prefixTest site.scope s
  obtain ⟨b, test, permitted⟩ := Selectors.permits textEquality site.ceiling perm
  simp only [policy.expand.Policy.survives_loop.body, core.slice.iter.IteratorSliceIter.next,
    bind_ok, eq, test, ← applicable, ← permitted]
  cases a <;> cases b <;> simp

/-- A deployed permit is interrupted by a site only if it could actually
    bind the selected key there. Restrictions never erase a forbid. -/
def Interrupted (s : name.Name) (key : descriptor.Key) (site : policy.ScopedCeiling) : Prop :=
  Covers s site.scope ∧ ¬ Permits site.ceiling key.permission ∧ Hierarchy.ReachKey key site.scope

def Limited (p : policy.document.Policy) (g : policy.Grant) (credential : policy.Ceiling)
    (key : descriptor.Key) : Prop :=
  g.effect = .Permit ∧ Permits credential key.permission ∧
    Permits g.ceiling key.permission ∧ Survives p g.scope key.permission

def Kept (p : policy.document.Policy) (g : policy.Grant) (credential : policy.Ceiling)
    (key : descriptor.Key) : Prop :=
  g.effect = .Forbid ∨ Limited p g credential key

def Conflict (p : policy.document.Policy) (g : policy.Grant) (credential : policy.Ceiling)
    (key : descriptor.Key) : Prop :=
  Limited p g credential key ∧ ∃ site ∈ p.ceilings.val, Interrupted g.scope key site

theorem not_at_own_scope {p g credential key} (kept : Limited p g credential key)
    {site : policy.ScopedCeiling} (mem : site ∈ p.ceilings.val)
    (problem : Interrupted g.scope key site) : site.scope ≠ g.scope := by
  intro same
  apply problem.2.1
  apply kept.2.2.2 site mem
  rw [same]
  exact List.prefix_rfl

end AuthzProof.Selection
