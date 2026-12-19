module
public import AuthzProof.CatalogLimits
public import AuthzProof.GrantReads
public import AuthzProof.Storage

/-! What a successful registration gives the flow: the server is the one
registered, and expanding any caller's grants returns. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.Registered
open Triple RequestTree GrantReads
open Authoring (ServiceBound)
open DescriptorSize (whatever)

attribute [local spec 1] whatever
attribute [local grind →] List.mem_of_getElem?

/-- An interpreted catalog's patterns leave room for every scope they admit. -/
theorem interpret_patterns {bytes : Slice Std.U8} {service : Str} {c : descriptor.Catalog}
    (interpreted : descriptor.register.Catalog.interpret bytes service = .ok (.Ok c)) : PatternRoom c := by
  intro r hr q hq
  have := ((CatalogReady.interpret_ready interpreted).2.2 r hr).patterns q hq
  have big : 256 + 1 < UScalarTy.Usize.size := by decide
  omega

section
variable {c : descriptor.Catalog} (bound : ServiceBound c) (room : PatternRoom c)
include bound room

theorem grant_spec (p g d a) : ⦃⌜True⌝⦄ policy.expand.check_grant c p g d a
    ⦃⇓? r => ⌜∀ u, r = .Ok u → ScopeRoom g.scope⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨_, e', h⟩ := total (policy_expand_check_grant_returns c p g d a) ⟨bound, room⟩
    cases e.symm.trans e'; exact h

theorem assignment_spec (p a d) : ⦃⌜True⌝⦄ policy.expand.check_assignment c p a d
    ⦃⇓? r => ⌜∀ u, r = .Ok u → ScopeRoom a.grant.scope⌝⦄ := by
  have grant := grant_spec bound room p
  unfold policy.expand.check_assignment
  returned [grant] <;> grind

theorem validate_spec (p m) : ⦃⌜True⌝⦄ policy.expand.validate c p m
    ⦃⇓? r => ⌜∀ u, r = .Ok u → p.bindings.val.length ≤ 262144 ∧ ∀ a ∈ p.bindings.val, ScopeRoom a.grant.scope⌝⦄ := by
  obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := p
  have one := fun p a d => assignment_spec bound room p a d
  have walk := fun d => loop_partial
    (body := fun x => policy.expand.validate_loop.body c v v1 v2 v3 v4 v5 v6 d x)
    (fun x => ∀ a ∈ v1.val, a ∈ x.remaining ∨ ScopeRoom a.grant.scope)
    (fun r => ∀ u, r = .Ok u → ∀ a ∈ v1.val, ScopeRoom a.grant.scope)
    (by
      intro x ok
      unfold policy.expand.validate_loop.body
      returned [one] <;> grind)
  unfold policy.expand.validate policy.expand.validate_loop
  returned [walk] <;> grind

/-- **Registration** keeps what it was given, and accepts only scopes and counts with room. -/
theorem register_spec (p m h e) : ⦃⌜True⌝⦄ server.Server.register c p m h e
    ⦃⇓? r => ⌜∀ s, r = .Ok s → s = ⟨c, p, m, h, e⟩ ∧ p.bindings.val.length ≤ 262144 ∧
      ∀ a ∈ p.bindings.val, ScopeRoom a.grant.scope⌝⦄ := by
  have valid : ⦃⌜True⌝⦄ policy.expand.validate c p m ⦃⇓? r => ⌜(∃ u, r = .Ok u) →
      p.bindings.val.length ≤ 262144 ∧ ∀ a ∈ p.bindings.val, ScopeRoom a.grant.scope⌝⦄ :=
    partial_iff.mpr fun _ _ e ⟨u, h⟩ => of_ok (validate_spec bound room p m) trivial e u h
  have walk := loop_partial (body := fun x => server.Server.register_loop.body c p m h e x)
    (fun _ => True) (fun r => ∀ s, r = .Ok s → s = ⟨c, p, m, h, e⟩)
    (by
      intro x _
      unfold server.Server.register_loop.body
      returned <;> grind)
  unfold server.Server.register server.Server.register_loop
  returned [valid, walk] <;> grind
end

/-- **Termination.** Once a catalog is interpreted and a policy registered with it, every caller's
    grants expand, as long as the caller's own grants fit in memory. -/
theorem grants_total {bytes : Slice Std.U8} {service : Str} {c : descriptor.Catalog}
    (interpreted : descriptor.register.Catalog.interpret bytes service = .ok (.Ok c))
    {p m h e srv} (registered : server.Server.register c p m h e = .ok (.Ok srv))
    (caller : server.Caller) (memory : Storage.Addressable 112 caller.grants.val.length) :
    ∃ r, policy.expand.effective_grants srv.catalog srv.policy caller srv.projection = .ok r := by
  have bound := (CatalogReady.interpret_bound interpreted).1
  have room := interpret_patterns interpreted
  obtain ⟨rfl, few, scopes⟩ := of_ok (register_spec bound room p m h e) trivial registered srv rfl
  have count := memory.count
  have small : Storage.userEnd + 262144 < UScalarTy.Usize.size := by decide
  obtain ⟨r, eq, _⟩ := total (policy_expand_effective_grants_returns c p caller m)
    ⟨bound, room, scopes, by omega⟩
  exact ⟨r, eq⟩
end AuthzProof.Registered
