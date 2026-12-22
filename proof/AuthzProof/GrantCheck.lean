module
public import AuthzProof.StoredGrants

/-! §§3.2–3.4. The same grant check serves authoring and runtime.
    As-written scope exclusion is checked before attenuation. A retired
    operation is a selector error only in the authoring branch. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives Hierarchy Expansion

def ForbiddenType (rs : List descriptor.Resource) (id : Str) (n : name.Name) :=
  ∃ r, Scan.First (fun r => r.resource_type = id) rs r ∧ ∃ p ∈ r.patterns.val, Under p n

def AsWritten (p : Policy) (c : descriptor.Catalog) (n : name.Name) :=
  ∃ id ∈ p.as_written_types.val, ForbiddenType c.resources.val id n

theorem forbidden_type (rs : List descriptor.Resource) (id : Str) (n : name.Name) :
    Tests (policy.expand.as_written_type_covers_loop ⟨rs⟩ id n) (ForbiddenType rs id n) := by
  induction rs with
  | nil => exact ⟨false,rfl,by simp [ForbiddenType,Scan.First]⟩
  | cons r rs ih =>
    let body := policy.expand.as_written_type_covers_loop.body id n
    change Tests (iterate body (rs.length+1+1) ⟨r::rs⟩) _
    by_cases same : r.resource_type = id
    · have scan : Tests (policy.expand.as_written_resource_covers r n)
          (∃ p ∈ r.patterns.val, Under p n) := by
        refine Scan.any (policy.expand.as_written_resource_covers_loop.body n) (fun p => Under p n)
          rfl ?_ r.patterns.val
        exact fun p _ => Tests.step (under p n)
      obtain ⟨b,call,iff⟩ := scan
      have done : body ⟨r::rs⟩ = .ok (.done b) := by
        simp [body,policy.expand.as_written_type_covers_loop.body,Lookup.equal,same,call]
      exact ⟨_,SchemaRules.iterate_done done,by simpa [ForbiddenType,Scan.First.cons,same] using iff⟩
    have next : body ⟨r::rs⟩ = .ok (.cont ⟨rs⟩) := by
      simp [body,policy.expand.as_written_type_covers_loop.body,Lookup.equal,same]
    rw [SchemaRules.iterate_step next]
    exact ih.same (by simp [ForbiddenType,Scan.First.cons,same])

theorem as_written (p : Policy) (c : descriptor.Catalog) (n : name.Name) :
    Tests (policy.expand.Policy.as_written_forbids_scope p c n) (AsWritten p c n) := by
  refine Scan.any (policy.expand.Policy.as_written_forbids_scope_loop.body c n)
    (fun id => ForbiddenType c.resources.val id n) rfl ?_ p.as_written_types.val
  exact fun id _ => Tests.step (forbidden_type c.resources.val id n)

def Check (P : Prop) (fault : Fault) := Pick P (Accept ()) (Reject fault)

def Scope (c : descriptor.Catalog) (n : name.Name) :=
  Check (n.segments.val = [] ∨ IsResource c n) .InvalidScope

theorem scope_gives (c : descriptor.Catalog) (n : name.Name) :
    Gives Eq (policy.expand.Catalog.scope c n) (Scope c n) := by
  unfold policy.expand.Catalog.scope Scope Check
  rw [pick_or]
  exact known (nameIsRoot n) (SchemaRules.pick_known (fun _ => ret rfl) (fun _ =>
    SchemaRules.pick_test (catalog_is_resource c n) (fun _ => ret rfl) (fun _ => ret rfl)))

def NotAdditive (g : policy.Grant) :=
  g.effect = .Forbid ∨ g.predicate ≠ none ∨ g.may_error = true

def DisclosureMode (g : policy.Grant) (direct : Bool) :=
  Pick (direct = true ∧ NotAdditive g) (Reject .NotAdditive)
    (match g.predicate with
     | none => Accept ()
     | some id => Pick (id.bytes.val = []) (Reject .InvalidPredicate) (Accept ()))

def Selectable (p : Policy) (c : descriptor.Catalog) (authoring : Bool) :
    policy.Selection → Checked Unit → Prop
  | .Selectors ss => Authoring.SelectorMeaning c ss authoring
  | .Roles names => Roles.NamesMeaning p names

def GrantCheck (c : descriptor.Catalog) (p : Policy) (g : policy.Grant) (direct authoring : Bool) :=
  Then (Scope c g.scope) fun _ =>
  Pick (AsWritten p c g.scope) (Reject .InvalidScope) <|
  Then (Ceiling.Meaning g.ceiling) fun _ =>
  Then (Selectable p c authoring g.selection) fun _ =>
  DisclosureMode g direct

theorem roles_give (p : Policy) (names : Slice Str) :
    Gives Eq (policy.expand.Policy.validate_names p names) (Roles.NamesMeaning p names) :=
  of_iff (by obtain ⟨r,run,_⟩ := Roles.names p names;exact ⟨r,run⟩) (Roles.names_iff p names)

theorem selectors_give {c} (fit : Authoring.ServiceBound c) (ss : Slice policy.Selector) (authoring : Bool) :
    Gives Eq (policy.expand.Catalog.selectors c ss authoring) (Authoring.SelectorMeaning c ss authoring) :=
  of_iff (by obtain ⟨r,run,_⟩ := Authoring.selectors_total c fit ss authoring;exact ⟨r,run⟩)
    (Authoring.selectors_iff c fit ss authoring)

theorem forbid_test (g : policy.Grant) :
    Tests (policy.Effect.Insts.CoreCmpPartialEqEffect.eq g.effect .Forbid) (g.effect = .Forbid) := by
  cases g.effect
  · exact ⟨false,rfl,by simp⟩
  · exact ⟨true,rfl,by simp⟩

theorem permit_test (g : policy.Grant) :
    Tests (policy.Effect.Insts.CoreCmpPartialEqEffect.eq g.effect .Permit) (g.effect = .Permit) := by
  cases g.effect
  · exact ⟨true,rfl,by simp⟩
  · exact ⟨false,rfl,by simp⟩

set_option maxHeartbeats 900000 in
theorem check_grant {c} (fit : Authoring.ServiceBound c) (p : Policy) (g : policy.Grant)
    (strings : Ceiling.Strings g.ceiling) (direct authoring : Bool) :
    Gives Eq (policy.expand.check_grant c p g direct authoring) (GrantCheck c p g direct authoring) := by
  unfold policy.expand.check_grant GrantCheck
  refine tries (scope_gives c g.scope) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  refine SchemaRules.pick_test (as_written p c g.scope) (fun _ => ret rfl) (fun _ => ?_)
  refine tries (Ceiling.validate g.ceiling strings) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  obtain ⟨b,run,law⟩ := forbid_test g
  cases g.selection
  case' Roles ns => refine tries (roles_give p ns) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  case' Selectors ss => refine tries (selectors_give fit ss authoring) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  all_goals
    unfold DisclosureMode NotAdditive
    cases direct <;> cases b <;> cases pred : g.predicate <;> cases fallible : g.may_error <;>
      simp [run,← law,core.option.Option.is_some,pick_true trivial,pick_false (not_false : ¬ False)] <;>
      first | exact ret rfl | exact known (textIsEmpty _) (SchemaRules.pick_known (fun _ => ret rfl) (fun _ => ret rfl))

#print axioms check_grant
end AuthzProof.Grants
