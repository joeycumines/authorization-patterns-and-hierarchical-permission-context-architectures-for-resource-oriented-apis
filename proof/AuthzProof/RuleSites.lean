module
public import AuthzProof.ProjectionServer

/-! §§3.2, 3.4. Where interpreted rules sit. A stored or session grant is refused unless its scope is the root or a
    resource, and it is expanded only to keys that can bind at or beneath that scope. Whatever projects the rules
    may rely on both. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.RuleSites
open Gives Hierarchy Grants Publication Enforcement

/-- The scope is the service root or a resource, and every key the rule carries is declared and reaches it. -/
structure Seated (cat : descriptor.Catalog) (r : policy.Rule) : Prop where
  site : r.scope.segments.val = [] ∨ IsResource cat r.scope
  keys : ∀ key ∈ r.keys.val, ∃ k ∈ cat.keys.val, k.permission.key = key ∧ ReachKey k r.scope

theorem checked_site {c p g direct authoring} (h : GrantCheck c p g direct authoring (.Ok ())) :
    g.scope.segments.val = [] ∨ IsResource c g.scope := by
  obtain ⟨_, site, _⟩ := SchemaRules.Then.ok h
  rcases site with ⟨here, _⟩ | ⟨_, bad⟩
  · exact here
  · cases bad

theorem expanded_seated {p g cred id} {cat : descriptor.Catalog} {rule : policy.Rule} {hidden}
    (site : g.scope.segments.val = [] ∨ IsResource cat g.scope)
    (made : Expansion.Expanded p g cred cat.keys.val id rule) : Seated cat {rule with hidden} where
  site := by rw [show ({rule with hidden} : policy.Rule).scope = g.scope from made.1.1]; exact site
  keys := fun key m => by
    obtain ⟨k, mk, same, inc⟩ := (made.2.1.membership key).mp m
    exact ⟨k, mk, same, (made.1.1 : rule.scope = g.scope) ▸ inc.1.1⟩

theorem inspected {α : Type} {rule : α → Expansion.Checked Unit → Prop} {xs : List α} (h : Inspect rule xs (.Ok ())) : ∀ x ∈ xs, rule x (.Ok ()) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h with
    | on step tail =>
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact step
      · exact ih tail x m

theorem validated {c p direct} (h : Validation c p direct (.Ok ())) :
    ∀ a ∈ p.bindings.val, a.grant.scope.segments.val = [] ∨ IsResource c a.grant.scope := by
  rcases h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  obtain ⟨_, _, h⟩ := SchemaRules.Then.ok h
  obtain ⟨_, _, h⟩ := SchemaRules.Then.ok h
  obtain ⟨_, _, h⟩ := SchemaRules.Then.ok h
  obtain ⟨_, _, h⟩ := SchemaRules.Then.ok h
  obtain ⟨_, _, h⟩ := SchemaRules.Then.ok h
  obtain ⟨_, _, h⟩ := SchemaRules.Then.ok h
  intro a m
  obtain ⟨_, checked, _⟩ := SchemaRules.Then.ok (inspected h a m)
  rcases checked with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, checked⟩⟩
  · cases bad
  · cases bad
  obtain ⟨_, grant, _⟩ := SchemaRules.Then.ok checked
  exact checked_site grant

theorem stored_seated {p : policy.document.Policy} {c who cred rules}
    (sites : ∀ a ∈ p.bindings.val, a.grant.scope.segments.val = [] ∨ IsResource c a.grant.scope)
    (h : Stored p c who cred (.Ok rules)) : ∀ r ∈ rules.val, Seated c r := by
  have inv : ∀ {xs v}, Goes (StoredStep p c who cred) Accept v xs (.Ok rules) → xs ⊆ p.bindings.val →
      (∀ r ∈ v.val, Seated c r) → ∀ r ∈ rules.val, Seated c r := by
    intro xs
    induction xs with
    | nil => intro v h _ held; cases h with | nil eq => cases eq; exact held
    | cons a xs ih =>
      intro v h sub held
      cases h with
      | on step tail =>
        refine ih tail (fun _ m => sub (List.mem_cons_of_mem _ m)) ?_
        rcases step with ⟨_, step⟩ | ⟨_, eq⟩
        · obtain ⟨rule, made, _, _, _, eq, same⟩ := SchemaRules.Then.ok step
          cases same
          have made : Expansion.Expanded _ _ _ _ _ rule := made
          intro r m
          rw [eq] at m
          rcases List.mem_append.mp m with m | m
          · exact held r m
          · rw [List.mem_singleton.mp m]; exact expanded_seated (sites a (sub List.mem_cons_self)) made
        · cases eq; exact held
  exact inv h (fun _ m => m) (by simp)

theorem session_seated {p : policy.document.Policy} {c who cred direct grants start final}
    (held : ∀ r ∈ (start : Acc).2.val, Seated c r)
    (h : Session p c who cred direct start grants (.Ok final)) : ∀ r ∈ final.2.val, Seated c r := by
  induction grants generalizing start with
  | nil => cases h with | nil eq => cases eq; exact held
  | cons g grants ih =>
    cases h with
    | on step tail =>
      refine ih ?_ tail
      obtain ⟨_, checked, h⟩ := checkpoint_ok step
      obtain ⟨rule, made, _, _, _, _, gate⟩ := checkpoint_ok h
      have made : Expansion.Expanded _ _ _ _ _ rule := made
      intro r m
      rw [(established gate).2] at m
      rcases List.mem_append.mp m with m | m
      · exact held r m
      · rw [List.mem_singleton.mp m]; exact expanded_seated (checked_site checked) made

/-- **Every rule a caller holds is seated**, whichever of the store and the session it came from. -/
theorem resolution_seated {s caller} {a : server.Authority} (ready : Serving s)
    (checked : Resolution s caller (.Ok a.rules, a.alerts)) : ∀ r ∈ a.rules.val, Seated s.store.catalog r := by
  obtain ⟨⟨notes, rules⟩ | _, read, same⟩ := checked
  case Err => cases same
  simp only [ToOutput, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨_, _, rest⟩ := checkpoint_ok read
  obtain ⟨prior, assigned, dynamic⟩ := checkpoint_ok rest
  rw [same.1]
  refine session_seated (stored_seated ?_ assigned) dynamic
  unfold SelectedPolicy
  cases caller.grants with
  | Replace _ => simp [Detached]
  | Supplement _ => exact validated ready.store.valid

#print axioms resolution_seated
end AuthzProof.RuleSites
