module
public import AuthzProof.Triple
public import AuthzProof.Service
public import AuthzProof.Authoring

/-! Expanding a caller's grants returns, whatever the caller and the policy.

Termination only. Two limits matter: a service name short enough to join with
`/service`, and scopes whose every prefix can be listed. Both are stated as
conditions here, and follow from interpretation and registration. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.GrantReads
open Triple
open Authoring (ServiceBound)

/-- A scope whose every prefix can be listed. -/
def ScopeRoom (n : name.Name) : Prop := n.segments.val.length + 1 < UScalarTy.Usize.size

/-- A catalog whose patterns are short enough to have room for such scopes. -/
def PatternRoom (c : descriptor.Catalog) : Prop :=
  ∀ r ∈ c.resources.val, ∀ q ∈ r.patterns.val, q.atoms.val.length + 1 < UScalarTy.Usize.size

/-! ## Leaves -/

@[spec] theorem ne_spec {α β : Type} (i : core.cmp.PartialEq α β) (a : α) (b : β) {Q : PostCond Bool Shape} :
    ⦃wp⟦i.eq a b⟧ (fun x => Q.1 !x, Q.2)⦄ core.cmp.PartialEq.ne.trait_default i a b ⦃Q⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default
  mvcgen

@[spec] theorem name_eq_spec (a b : name.Name) {Q : PostCond Bool Shape} :
    ⦃Q.1 (decide (a.segments.val = b.segments.val))⦄ name.Name.Insts.CoreCmpPartialEqName.eq a b ⦃Q⦄ := by
  rw [nameEquality]; exact fun h => h

@[spec] theorem name_clone_spec (a : name.Name) {Q : PostCond _ Shape} :
    ⦃Q.1 a⦄ name.Name.Insts.CoreCloneClone.clone a ⦃Q⦄ := by
  rw [nameClone]; exact fun h => h

@[spec] theorem segments_spec (n : name.Name) {Q : PostCond _ Shape} :
    ⦃Q.1 n.segments⦄ name.Name.impl.segments n ⦃Q⦄ := fun h => h
@[spec] theorem is_root_spec (n : name.Name) {Q : PostCond _ Shape} :
    ⦃Q.1 n.segments.val.isEmpty⦄ name.Name.is_root n ⦃Q⦄ := fun h => h

@[spec] theorem effect_eq_spec (a b : policy.Effect) : ⦃⌜True⌝⦄ policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b
    ⦃⇓ _ => ⌜True⌝⦄ := fun _ => trivial
@[spec] theorem class_eq_spec (a b : descriptor.AccessClass) :
    ⦃⌜True⌝⦄ descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b ⦃⇓ _ => ⌜True⌝⦄ := fun _ => trivial
@[spec] theorem standard_eq_spec (a b : descriptor.Standard) :
    ⦃⌜True⌝⦄ descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a b ⦃⇓ _ => ⌜True⌝⦄ := fun _ => trivial

theorem atom_same (a : domain.Atom) : domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]
theorem pattern_same (a : domain.Pattern) : domain.Pattern.Insts.CoreCloneClone.clone a = .ok a := by
  unfold domain.Pattern.Insts.CoreCloneClone.clone
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => atom_same x]; rfl

@[spec] theorem atoms_clone_spec (v : alloc.vec.Vec domain.Atom) {Q : PostCond _ Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone v ⦃Q⦄ := by
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => atom_same x]; exact fun h => h
@[spec] theorem patterns_clone_spec (v : alloc.vec.Vec domain.Pattern) {Q : PostCond _ Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone v ⦃Q⦄ := by
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => pattern_same x]; exact fun h => h
@[spec] theorem bytes_clone_spec (v : alloc.vec.Vec Std.U8) {Q : PostCond _ Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃Q⦄ := by
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)]; exact fun h => h
@[spec] theorem str_bytes_spec (s : Str) {Q : PostCond _ Shape} : ⦃Q.1 s.bytes⦄ core.str.Str.as_bytes s ⦃Q⦄ :=
  fun h => h
@[spec] theorem option_text_clone_spec (o : Option name.Text) {Q : PostCond _ Shape} :
    ⦃Q.1 o⦄ core.option.Option.clone name.Text.Insts.CoreCloneClone o ⦃Q⦄ := by
  have : core.option.Option.clone name.Text.Insts.CoreCloneClone o = .ok o := by
    cases o <;> simp [core.option.Option.clone, textClone]
  rw [this]; exact fun h => h

@[spec] theorem dns_spec (t : name.Text) : ⦃⌜True⌝⦄ descriptor.geometry.service_name t ⦃⇓ _ => ⌜True⌝⦄ :=
  total_iff.mpr fun _ => (Service.dns t).imp fun _ h => ⟨h.1, trivial⟩

theorem size_eq : UScalarTy.Usize.size = 18446744073709551616 := rfl
attribute [local grind =] size_eq
theorem usize_eq (i j : Std.Usize) : (i = j) ↔ i.val = j.val := ⟨fun h => h ▸ rfl, UScalar.val_inj⟩
theorem usize_bne (i j : Std.Usize) : (i != j) = true ↔ i.val ≠ j.val := by simp [usize_eq]
theorem len_lt {α : Type} (s : Slice α) : s.val.length < 18446744073709551616 := s.bound
grind_pattern len_lt => s.val.length
theorem val_lt (i : Std.Usize) : i.val < 18446744073709551616 := i.bound
grind_pattern val_lt => i.val

@[spec] theorem equal_spec (a b : Slice Std.U8) {Q : PostCond _ Shape} :
    ⦃Q.1 (decide (a = b))⦄ name.equal a b ⦃Q⦄ := text_eq_spec a b

attribute [local grind →] List.mem_of_getElem?

/-! ## Scans -/

@[spec] theorem descriptor_geometry_type_noun_loop_returns (iter : core.slice.iter.Iter Std.U8) :
    ⦃⌜True⌝⦄ descriptor.geometry.type_noun_loop iter ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.geometry.type_noun_loop
  refine loop_total (body := fun x => descriptor.geometry.type_noun_loop.body x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold descriptor.geometry.type_noun_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem descriptor_geometry_type_noun_returns (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ descriptor.geometry.type_noun bytes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.geometry.type_noun
  mvcgen <;> grind

@[spec] theorem descriptor_geometry_ceiling_type_loop_returns (iter : core.slice.iter.Iter Std.U8) (value : name.Text) (service : alloc.vec.Vec Std.U8) :
    ⦃⌜service.val = [] ∧ iter.remaining = value.val⌝⦄ descriptor.geometry.ceiling_type_loop iter value service ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold descriptor.geometry.ceiling_type_loop
  refine total_iff.mp (loop_total (body := fun x => descriptor.geometry.ceiling_type_loop.body value x.1 x.2) (fun x => x.2.val ++ x.1.remaining = value.val ∧ x.2.val.length ≤ 253)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold descriptor.geometry.ceiling_type_loop.body
    mvcgen
    all_goals try simp only [usize_bne, usize_eq, ne_eq, Decidable.not_not] at *
    all_goals grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem descriptor_geometry_ceiling_type_returns (value : name.Text) :
    ⦃⌜True⌝⦄ descriptor.geometry.ceiling_type value ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.geometry.ceiling_type
  mvcgen <;> grind

@[spec] theorem policy_expand_Ceiling_validate_loop_returns (iter : core.slice.iter.Iter policy.Limit) :
    ⦃⌜True⌝⦄ policy.expand.Ceiling.validate_loop iter ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Ceiling.validate_loop
  refine loop_total (body := fun x => policy.expand.Ceiling.validate_loop.body x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Ceiling.validate_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Ceiling_validate_returns (self : policy.Ceiling) :
    ⦃⌜True⌝⦄ policy.expand.Ceiling.validate self ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Ceiling.validate
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_member_loop_returns (iter : core.slice.iter.Iter store.Membership) (group : name.Text) (principal : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Policy.member_loop iter group principal ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.member_loop
  refine loop_total (body := fun x => policy.expand.Policy.member_loop.body group principal x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.member_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_member_returns (self : store.Policy) (recipient : store.Recipient) (principal : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Policy.member self recipient principal ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.member
  mvcgen <;> grind

@[spec] theorem descriptor_Catalog_impl_keys_returns (self : descriptor.Catalog) :
    ⦃⌜True⌝⦄ descriptor.Catalog.impl.keys self ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.Catalog.impl.keys
  mvcgen <;> grind

@[spec] theorem policy_expand_is_final_returns (grant : policy.Grant) :
    ⦃⌜True⌝⦄ policy.expand.is_final grant ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.is_final
  mvcgen <;> grind

@[spec] theorem domain_Pattern_reaches_loop_returns (iter : core.slice.iter.Iter name.Text) (v : alloc.vec.Vec domain.Atom) (i : Std.Usize) :
    ⦃⌜i.val + iter.remaining.length ≤ v.val.length⌝⦄ domain.Pattern.reaches_loop iter v i ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold domain.Pattern.reaches_loop
  refine total_iff.mp (loop_total (body := fun x => domain.Pattern.reaches_loop.body v x.1 x.2) (fun x => x.2.val + x.1.remaining.length ≤ v.val.length)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold domain.Pattern.reaches_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem domain_Pattern_reaches_returns (self : domain.Pattern) (scope : name.Name) :
    ⦃⌜True⌝⦄ domain.Pattern.reaches self scope ⦃⇓ r => ⌜r = true → scope.segments.val.length ≤ self.atoms.val.length⌝⦄ := by
  unfold domain.Pattern.reaches
  mvcgen <;> grind

@[spec] theorem descriptor_Key_reaches_loop_returns (iter : core.slice.iter.Iter domain.Pattern) (scope : name.Name) :
    ⦃⌜True⌝⦄ descriptor.Key.reaches_loop iter scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.Key.reaches_loop
  refine loop_total (body := fun x => descriptor.Key.reaches_loop.body scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold descriptor.Key.reaches_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem descriptor_Key_reaches_returns (self : descriptor.Key) (scope : name.Name) :
    ⦃⌜True⌝⦄ descriptor.Key.reaches self scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.Key.reaches
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_role_loop_returns (iter : core.slice.iter.Iter store.Role) (name1 : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Policy.role_loop iter name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.role_loop
  refine loop_total (body := fun x => policy.expand.Policy.role_loop.body name1 x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.role_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_role_returns (self : store.Policy) (name1 : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Policy.role self name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.role
  mvcgen <;> grind

@[spec] theorem policy_ResourceType_matches_returns (self : policy.ResourceType) (name1 : name.Text) :
    ⦃⌜True⌝⦄ policy.ResourceType.matches self name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.ResourceType.matches
  mvcgen <;> grind

@[spec] theorem policy_Selector_selects_returns (self : policy.Selector) (permission : descriptor.Permission) (effect : policy.Effect) :
    ⦃⌜True⌝⦄ policy.Selector.selects self permission effect ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.Selector.selects
  mvcgen <;> grind

@[spec] theorem policy_expand_selects_loop_returns (iter : core.slice.iter.Iter policy.Selector) (permission : descriptor.Permission) (effect : policy.Effect) :
    ⦃⌜True⌝⦄ policy.expand.selects_loop iter permission effect ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.selects_loop
  refine loop_total (body := fun x => policy.expand.selects_loop.body permission effect x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.selects_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_selects_returns (selectors : Slice policy.Selector) (permission : descriptor.Permission) (effect : policy.Effect) :
    ⦃⌜True⌝⦄ policy.expand.selects selectors permission effect ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.selects
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_roles_select_loop_returns (iter : core.slice.iter.Iter name.Text) (self : store.Policy) (permission : descriptor.Permission) (effect : policy.Effect) :
    ⦃⌜True⌝⦄ policy.expand.Policy.roles_select_loop iter self permission effect ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.roles_select_loop
  refine loop_total (body := fun x => policy.expand.Policy.roles_select_loop.body self permission effect x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.roles_select_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_roles_select_returns (self : store.Policy) (names : Slice name.Text) (permission : descriptor.Permission) (effect : policy.Effect) :
    ⦃⌜True⌝⦄ policy.expand.Policy.roles_select self names permission effect ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.roles_select
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_matches_returns (self : store.Policy) (grant : policy.Grant) (permission : descriptor.Permission) :
    ⦃⌜True⌝⦄ policy.expand.Policy.matches self grant permission ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.matches
  mvcgen <;> grind

@[spec] theorem policy_Ceiling_permits_loop_returns (iter : core.slice.iter.Iter policy.Limit) (permission : descriptor.Permission) :
    ⦃⌜True⌝⦄ policy.Ceiling.permits_loop iter permission ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.Ceiling.permits_loop
  refine loop_total (body := fun x => policy.Ceiling.permits_loop.body permission x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.Ceiling.permits_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_Ceiling_permits_returns (self : policy.Ceiling) (permission : descriptor.Permission) :
    ⦃⌜True⌝⦄ policy.Ceiling.permits self permission ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.Ceiling.permits
  mvcgen <;> grind

@[spec] theorem name_Name_covers_loop_returns (iter : core.slice.iter.Iter name.Text) (v : alloc.vec.Vec name.Text) (i : Std.Usize) :
    ⦃⌜i.val + iter.remaining.length ≤ v.val.length⌝⦄ name.Name.covers_loop iter v i ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold name.Name.covers_loop
  refine total_iff.mp (loop_total (body := fun x => name.Name.covers_loop.body v x.1 x.2) (fun x => x.2.val + x.1.remaining.length ≤ v.val.length)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold name.Name.covers_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem name_Name_covers_returns (self : name.Name) (target : name.Name) :
    ⦃⌜True⌝⦄ name.Name.covers self target ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold name.Name.covers
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_survives_loop_returns (iter : core.slice.iter.Iter policy.ScopedCeiling) (scope : name.Name) (permission : descriptor.Permission) :
    ⦃⌜True⌝⦄ policy.expand.Policy.survives_loop iter scope permission ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.survives_loop
  refine loop_total (body := fun x => policy.expand.Policy.survives_loop.body scope permission x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.survives_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_survives_returns (self : store.Policy) (scope : name.Name) (permission : descriptor.Permission) :
    ⦃⌜True⌝⦄ policy.expand.Policy.survives self scope permission ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.survives
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_permitted_loop_returns (iter : core.slice.iter.Iter policy.ScopedCeiling) (n : name.Name) (permission : descriptor.Permission) (v : alloc.vec.Vec domain.Pattern) (permission1 : descriptor.Permission) :
    ⦃⌜True⌝⦄ policy.expand.Policy.permitted_loop iter n permission v permission1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.permitted_loop
  refine loop_total (body := fun x => policy.expand.Policy.permitted_loop.body n permission v permission1 x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.permitted_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_permitted_returns (self : store.Policy) (grant : policy.Grant) (key : descriptor.Key) (credential : policy.Ceiling) :
    ⦃⌜True⌝⦄ policy.expand.Policy.permitted self grant key credential ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.permitted
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_expand_loop_returns (iter : core.slice.iter.Iter descriptor.Key) (self : store.Policy) (grant : policy.Grant) (credential : policy.Ceiling) (origin : Std.Usize) (keys : alloc.vec.Vec name.Text) :
    ⦃⌜keys.val.length + iter.remaining.length < UScalarTy.Usize.size⌝⦄ policy.expand.Policy.expand_loop iter self grant credential origin keys ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.Policy.expand_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.Policy.expand_loop.body self grant credential origin x.1 x.2) (fun x => x.2.val.length + x.1.remaining.length < UScalarTy.Usize.size)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.Policy.expand_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_expand_returns (self : store.Policy) (catalog : descriptor.Catalog) (grant : policy.Grant) (credential : policy.Ceiling) (origin : Std.Usize) :
    ⦃⌜True⌝⦄ policy.expand.Policy.expand self catalog grant credential origin ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.expand
  mvcgen <;> grind

@[spec] theorem store_pattern_below_loop_returns (v : alloc.vec.Vec domain.Atom) (scope : name.Name) (i : Std.Usize) :
    ⦃⌜v.val.length ≤ scope.segments.val.length⌝⦄ store.pattern_below_loop v scope i ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold store.pattern_below_loop
  refine total_iff.mp (loop_total (body := fun x => store.pattern_below_loop.body v scope x) (fun x => True)
    (fun x => UScalarTy.Usize.size - 1 - x.val) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold store.pattern_below_loop.body
    mvcgen <;> grind
  · grind
  · have := i.bound; simp only [LoopBound.steps]; grind

@[spec] theorem store_pattern_below_returns (pattern : domain.Pattern) (scope : name.Name) :
    ⦃⌜True⌝⦄ store.pattern_below pattern scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold store.pattern_below
  mvcgen <;> grind

@[spec] theorem store_is_private_rule_loop_returns (iter : core.slice.iter.Iter store.Boundary) (key : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ store.is_private_rule_loop iter key scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold store.is_private_rule_loop
  refine loop_total (body := fun x => store.is_private_rule_loop.body key scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold store.is_private_rule_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem store_is_private_rule_returns (policy1 : store.Policy) (key : name.Text) (scope : name.Name) (explicit_private : Bool) :
    ⦃⌜True⌝⦄ store.is_private_rule policy1 key scope explicit_private ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold store.is_private_rule
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_is_private_rule_for_key_returns (self : store.Policy) (key : name.Text) (scope : name.Name) (explicit_private : Bool) :
    ⦃⌜True⌝⦄ policy.expand.Policy.is_private_rule_for_key self key scope explicit_private ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.is_private_rule_for_key
  mvcgen <;> grind

@[spec] theorem policy_expand_names_own_scope_returns (grant : policy.Grant) (held_directly : Bool) :
    ⦃⌜True⌝⦄ policy.expand.names_own_scope grant held_directly ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.names_own_scope
  mvcgen <;> grind

@[spec] theorem name_Name_root_returns  :
    ⦃⌜True⌝⦄ name.Name.root  ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold name.Name.root
  mvcgen <;> grind

@[spec] theorem name_Name_prefix_loop_returns (iter : core.slice.iter.Iter name.Text) (len : Std.Usize) (segments : alloc.vec.Vec name.Text) :
    ⦃⌜segments.val.length + iter.remaining.length < UScalarTy.Usize.size⌝⦄ name.Name.prefix_loop iter len segments ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold name.Name.prefix_loop
  refine total_iff.mp (loop_total (body := fun x => name.Name.prefix_loop.body len x.1 x.2) (fun x => x.2.val.length + x.1.remaining.length < UScalarTy.Usize.size)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold name.Name.prefix_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem name_Name_prefix_returns (self : name.Name) (len : Std.Usize) :
    ⦃⌜True⌝⦄ name.Name.prefix self len ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold name.Name.prefix
  mvcgen <;> grind

@[spec] theorem policy_expand_same_name_returns (left : name.Name) (right : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.same_name left right ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.same_name
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_direct_visibility_loop_returns (iter : core.slice.iter.Iter store.Assignment) (subject : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.direct_visibility_loop iter subject scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.direct_visibility_loop
  refine loop_total (body := fun x => policy.expand.Policy.direct_visibility_loop.body subject scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.direct_visibility_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_direct_visibility_returns (self : store.Policy) (subject : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.direct_visibility self subject scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.direct_visibility
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_declared_visible_loop_returns (iter : core.slice.iter.Iter store.VisibleParent) (subject : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.declared_visible_loop iter subject scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.declared_visible_loop
  refine loop_total (body := fun x => policy.expand.Policy.declared_visible_loop.body subject scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.declared_visible_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_declared_visible_returns (self : store.Policy) (subject : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.declared_visible self subject scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.declared_visible
  mvcgen <;> grind

@[spec] theorem descriptor_Resource_has_resource_at_loop_returns (iter : core.slice.iter.Iter domain.Pattern) (name1 : name.Name) (depth : Std.Usize) :
    ⦃⌜True⌝⦄ descriptor.Resource.has_resource_at_loop iter name1 depth ⦃⇓ r => ⌜(∀ q ∈ iter.remaining, q.atoms.val.length + 1 < UScalarTy.Usize.size) → r = true → ScopeRoom name1⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold descriptor.Resource.has_resource_at_loop
  refine total_iff.mp (loop_total (body := fun x => descriptor.Resource.has_resource_at_loop.body name1 depth x) (fun x => (∀ q ∈ iter.remaining, q.atoms.val.length + 1 < UScalarTy.Usize.size) → ∀ q ∈ x.remaining, q.atoms.val.length + 1 < UScalarTy.Usize.size)
    (fun x => x.remaining.length) (fun r => (∀ q ∈ iter.remaining, q.atoms.val.length + 1 < UScalarTy.Usize.size) → r = true → ScopeRoom name1) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold descriptor.Resource.has_resource_at_loop.body
    mvcgen <;> grind [ScopeRoom]
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem descriptor_Resource_has_resource_at_returns (self : descriptor.Resource) (name1 : name.Name) :
    ⦃⌜True⌝⦄ descriptor.Resource.has_resource_at self name1 ⦃⇓ r => ⌜(∀ q ∈ self.patterns.val, q.atoms.val.length + 1 < UScalarTy.Usize.size) → r = true → ScopeRoom name1⌝⦄ := by
  unfold descriptor.Resource.has_resource_at
  mvcgen <;> grind

@[spec] theorem descriptor_Catalog_is_resource_loop_returns (iter : core.slice.iter.Iter descriptor.Resource) (name1 : name.Name) :
    ⦃⌜True⌝⦄ descriptor.Catalog.is_resource_loop iter name1 ⦃⇓ r => ⌜(∀ r ∈ iter.remaining, ∀ q ∈ r.patterns.val, q.atoms.val.length + 1 < UScalarTy.Usize.size) → r = true → ScopeRoom name1⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold descriptor.Catalog.is_resource_loop
  refine total_iff.mp (loop_total (body := fun x => descriptor.Catalog.is_resource_loop.body name1 x) (fun x => (∀ r ∈ iter.remaining, ∀ q ∈ r.patterns.val, q.atoms.val.length + 1 < UScalarTy.Usize.size) → ∀ r ∈ x.remaining, ∀ q ∈ r.patterns.val, q.atoms.val.length + 1 < UScalarTy.Usize.size)
    (fun x => x.remaining.length) (fun r => (∀ r ∈ iter.remaining, ∀ q ∈ r.patterns.val, q.atoms.val.length + 1 < UScalarTy.Usize.size) → r = true → ScopeRoom name1) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold descriptor.Catalog.is_resource_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem descriptor_Catalog_is_resource_returns (self : descriptor.Catalog) (name1 : name.Name) :
    ⦃⌜True⌝⦄ descriptor.Catalog.is_resource self name1 ⦃⇓ r => ⌜PatternRoom self → r = true → ScopeRoom name1⌝⦄ := by
  unfold descriptor.Catalog.is_resource
  mvcgen <;> grind [PatternRoom]

@[spec] theorem policy_expand_covered_by_pattern_loop_returns (v : alloc.vec.Vec domain.Atom) (scope : name.Name) (i : Std.Usize) :
    ⦃⌜scope.segments.val.length ≤ v.val.length⌝⦄ policy.expand.covered_by_pattern_loop v scope i ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.covered_by_pattern_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.covered_by_pattern_loop.body v scope x) (fun x => True)
    (fun x => UScalarTy.Usize.size - 1 - x.val) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.covered_by_pattern_loop.body
    mvcgen <;> grind
  · grind
  · have := i.bound; simp only [LoopBound.steps]; grind

@[spec] theorem policy_expand_covered_by_pattern_returns (pattern : domain.Pattern) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.covered_by_pattern pattern scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.covered_by_pattern
  mvcgen <;> grind

@[spec] theorem policy_expand_pattern_matches_name_returns (pattern : domain.Pattern) (name1 : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.pattern_matches_name pattern name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.pattern_matches_name
  mvcgen <;> grind

@[spec] theorem policy_expand_patterns_match_name_loop_returns (iter : core.slice.iter.Iter domain.Pattern) (name1 : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.patterns_match_name_loop iter name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.patterns_match_name_loop
  refine loop_total (body := fun x => policy.expand.patterns_match_name_loop.body name1 x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.patterns_match_name_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_patterns_match_name_returns (patterns : Slice domain.Pattern) (name1 : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.patterns_match_name patterns name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.patterns_match_name
  mvcgen <;> grind

@[spec] theorem policy_expand_resource_patterns_match_returns (resource : descriptor.Resource) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.resource_patterns_match resource scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.resource_patterns_match
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_resource_matches_exact_loop_returns (iter : core.slice.iter.Iter descriptor.Resource) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.resource_matches_exact_loop iter scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.resource_matches_exact_loop
  refine loop_total (body := fun x => policy.expand.Policy.resource_matches_exact_loop.body scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.resource_matches_exact_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_resource_matches_exact_returns (catalog : descriptor.Catalog) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.resource_matches_exact catalog scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.resource_matches_exact
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_local_parent_returns (catalog : descriptor.Catalog) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.local_parent catalog scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.local_parent
  mvcgen <;> grind

@[spec] theorem descriptor_Catalog_impl_methods_returns (self : descriptor.Catalog) :
    ⦃⌜True⌝⦄ descriptor.Catalog.impl.methods self ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.Catalog.impl.methods
  mvcgen <;> grind

@[spec] theorem policy_expand_Catalog_lookup_key_loop_returns (iter : core.slice.iter.Iter descriptor.Key) (name1 : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Catalog.lookup_key_loop iter name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.lookup_key_loop
  refine loop_total (body := fun x => policy.expand.Catalog.lookup_key_loop.body name1 x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Catalog.lookup_key_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Catalog_lookup_key_returns (self : descriptor.Catalog) (name1 : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Catalog.lookup_key self name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.lookup_key
  mvcgen <;> grind

@[spec] theorem name_Name_parent_returns (self : name.Name) :
    ⦃⌜True⌝⦄ name.Name.parent self ⦃⇓ r => ⌜True⌝⦄ := by
  unfold name.Name.parent
  mvcgen
  all_goals try simp only [usize_bne, usize_eq, ne_eq, Decidable.not_not] at *
  all_goals grind

@[spec] theorem policy_expand_Policy_read_target_returns (requirement : descriptor.Requirement) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.read_target requirement scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.read_target
  mvcgen <;> grind

@[spec] theorem descriptor_geometry_Pattern_parent_returns (self : domain.Pattern) :
    ⦃⌜True⌝⦄ descriptor.geometry.Pattern.parent self ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.geometry.Pattern.parent
  mvcgen <;> grind

@[spec] theorem domain_Pattern_overlaps_loop_returns (iter : core.slice.iter.Iter domain.Atom) (v : alloc.vec.Vec domain.Atom) (i : Std.Usize) :
    ⦃⌜i.val + iter.remaining.length ≤ v.val.length⌝⦄ domain.Pattern.overlaps_loop iter v i ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold domain.Pattern.overlaps_loop
  refine total_iff.mp (loop_total (body := fun x => domain.Pattern.overlaps_loop.body v x.1 x.2) (fun x => x.2.val + x.1.remaining.length ≤ v.val.length)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold domain.Pattern.overlaps_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem domain_Pattern_overlaps_returns (self : domain.Pattern) (other : domain.Pattern) :
    ⦃⌜True⌝⦄ domain.Pattern.overlaps self other ⦃⇓ r => ⌜True⌝⦄ := by
  unfold domain.Pattern.overlaps
  mvcgen
  all_goals try simp only [usize_bne, usize_eq, ne_eq, Decidable.not_not] at *
  all_goals grind

@[spec] theorem descriptor_Binding_target_patterns_loop0_loop0_returns (out : alloc.vec.Vec domain.Pattern) (parent : domain.Pattern) (j : Std.Usize) :
    ⦃⌜True⌝⦄ descriptor.Binding.target_patterns_loop0_loop0 out parent j ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.Binding.target_patterns_loop0_loop0
  refine loop_total (body := fun x => descriptor.Binding.target_patterns_loop0_loop0.body out parent x) (fun _ => True)
    (fun x => UScalarTy.Usize.size - 1 - x.val) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold descriptor.Binding.target_patterns_loop0_loop0.body
    mvcgen <;> grind
  · have := j.bound; simp only [LoopBound.steps]; grind

@[spec] theorem descriptor_Binding_target_patterns_loop0_returns (v : alloc.vec.Vec domain.Pattern) (out : alloc.vec.Vec domain.Pattern) (i : Std.Usize) :
    ⦃⌜out.val.length ≤ i.val ∧ i.val ≤ v.val.length⌝⦄ descriptor.Binding.target_patterns_loop0 v out i ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold descriptor.Binding.target_patterns_loop0
  refine total_iff.mp (loop_total (body := fun x => descriptor.Binding.target_patterns_loop0.body v x.1 x.2) (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ v.val.length)
    (fun x => UScalarTy.Usize.size - 1 - x.2.val) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold descriptor.Binding.target_patterns_loop0.body
    mvcgen <;> grind
  · grind
  · have := i.bound; simp only [LoopBound.steps]; grind

@[spec] theorem descriptor_Binding_target_patterns_returns (self : descriptor.Binding) :
    ⦃⌜True⌝⦄ descriptor.Binding.target_patterns self ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.Binding.target_patterns
  mvcgen <;> grind

@[spec] theorem policy_expand_binding_matches_target_loop_returns (iter : core.slice.iter.Iter domain.Pattern) (target : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.binding_matches_target_loop iter target ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.binding_matches_target_loop
  refine loop_total (body := fun x => policy.expand.binding_matches_target_loop.body target x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.binding_matches_target_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_binding_matches_target_returns (binding : descriptor.Binding) (target : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.binding_matches_target binding target ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.binding_matches_target
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_group_contains_loop_returns (iter : core.slice.iter.Iter store.Membership) (group : name.Text) (subject : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Policy.group_contains_loop iter group subject ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.group_contains_loop
  refine loop_total (body := fun x => policy.expand.Policy.group_contains_loop.body group subject x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.group_contains_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_group_contains_returns (self : store.Policy) (group : name.Text) (subject : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Policy.group_contains self group subject ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.group_contains
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_subject_member_returns (self : store.Policy) (subject : name.Text) (recipient : store.Recipient) :
    ⦃⌜True⌝⦄ policy.expand.Policy.subject_member self subject recipient ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.subject_member
  mvcgen <;> grind

@[spec] theorem policy_expand_strict_descendant_returns (parent : name.Name) (child : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.strict_descendant parent child ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.strict_descendant
  mvcgen <;> grind

@[spec] theorem policy_expand_contains_name_loop_returns (iter : core.slice.iter.Iter name.Name) (candidate : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.contains_name_loop iter candidate ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.contains_name_loop
  refine loop_total (body := fun x => policy.expand.contains_name_loop.body candidate x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.contains_name_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_contains_name_returns (names : Slice name.Name) (candidate : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.contains_name names candidate ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.contains_name
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_proves_read_returns (self : store.Policy) (assignment : store.Assignment) (key : descriptor.Key) (candidate : name.Name) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.proves_read self assignment key candidate visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.proves_read
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_requirement_readable_loop_returns (iter : core.slice.iter.Iter store.Assignment) (v : alloc.vec.Vec store.Role) (v1 : alloc.vec.Vec store.Assignment) (v2 : alloc.vec.Vec store.Membership) (v3 : alloc.vec.Vec store.Boundary) (v4 : alloc.vec.Vec store.VisibleParent) (v5 : alloc.vec.Vec policy.ScopedCeiling) (v6 : alloc.vec.Vec name.Text) (subject : name.Text) (candidate : name.Name) (target : name.Name) (key : descriptor.Key) (visible_prefixes : Slice name.Name) (permit : Bool) :
    ⦃⌜True⌝⦄ policy.expand.Policy.requirement_readable_loop iter v v1 v2 v3 v4 v5 v6 subject candidate target key visible_prefixes permit ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.requirement_readable_loop
  refine loop_total (body := fun x => policy.expand.Policy.requirement_readable_loop.body v v1 v2 v3 v4 v5 v6 subject candidate target key visible_prefixes x.1 x.2) (fun _ => True)
    (fun x => x.1.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.requirement_readable_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_requirement_readable_returns (self : store.Policy) (subject : name.Text) (candidate : name.Name) (target : name.Name) (key : descriptor.Key) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.requirement_readable self subject candidate target key visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.requirement_readable
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_method_observes_read_loop_returns (iter : core.slice.iter.Iter descriptor.Requirement) (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name) (visible_prefixes : Slice name.Name) (proved : Bool) :
    ⦃⌜True⌝⦄ policy.expand.Policy.method_observes_read_loop iter self catalog subject candidate visible_prefixes proved ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.method_observes_read_loop
  refine loop_total (body := fun x => policy.expand.Policy.method_observes_read_loop.body self catalog subject candidate visible_prefixes x.1 x.2) (fun _ => True)
    (fun x => x.1.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.method_observes_read_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_method_observes_read_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name) (method : descriptor.Method) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.method_observes_read self catalog subject candidate method visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.method_observes_read
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_any_read_method_allowed_loop_returns (iter : core.slice.iter.Iter descriptor.Method) (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name) (resource_type : name.Text) (operation : descriptor.Standard) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.any_read_method_allowed_loop iter self catalog subject candidate resource_type operation visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.any_read_method_allowed_loop
  refine loop_total (body := fun x => policy.expand.Policy.any_read_method_allowed_loop.body self catalog subject candidate resource_type operation visible_prefixes x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.any_read_method_allowed_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_any_read_method_allowed_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name) (resource_type : name.Text) (operation : descriptor.Standard) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.any_read_method_allowed self catalog subject candidate resource_type operation visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.any_read_method_allowed
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_type_read_allowed_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name) (resource_type : name.Text) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.type_read_allowed self catalog subject candidate resource_type visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.type_read_allowed
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_observed_read_loop_returns (iter : core.slice.iter.Iter descriptor.Resource) (self : store.Policy) (o : Option name.Text) (v : alloc.vec.Vec descriptor.Resource) (v1 : alloc.vec.Vec descriptor.Method) (v2 : alloc.vec.Vec descriptor.Key) (s : descriptor.schema.Schema) (subject : name.Text) (candidate : name.Name) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.observed_read_loop iter self o v v1 v2 s subject candidate visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.observed_read_loop
  refine loop_total (body := fun x => policy.expand.Policy.observed_read_loop.body self o v v1 v2 s subject candidate visible_prefixes x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.observed_read_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_observed_read_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.observed_read self catalog subject candidate visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.observed_read
  mvcgen <;> grind

@[spec] theorem policy_expand_any_pattern_covers_loop_returns (iter : core.slice.iter.Iter domain.Pattern) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.any_pattern_covers_loop iter scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.any_pattern_covers_loop
  refine loop_total (body := fun x => policy.expand.any_pattern_covers_loop.body scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.any_pattern_covers_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_any_pattern_covers_returns (patterns : Slice domain.Pattern) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.any_pattern_covers patterns scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.any_pattern_covers
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_is_collection_prefix_loop_returns (iter : core.slice.iter.Iter descriptor.Resource) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.is_collection_prefix_loop iter scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.is_collection_prefix_loop
  refine loop_total (body := fun x => policy.expand.Policy.is_collection_prefix_loop.body scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.is_collection_prefix_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_is_collection_prefix_returns (catalog : descriptor.Catalog) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.is_collection_prefix catalog scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.is_collection_prefix
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_visible_step_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (scope : name.Name) (visible_prefixes : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.visible_step self catalog subject scope visible_prefixes ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.visible_step
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_visible_prefixes_loop_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (scope : name.Name) (visible : alloc.vec.Vec name.Name) (depth : Std.Usize) :
    ⦃⌜visible.val.length ≤ depth.val ∧ depth.val ≤ scope.segments.val.length + 1 ∧ ScopeRoom scope⌝⦄ policy.expand.Policy.visible_prefixes_loop self catalog subject scope visible depth ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.Policy.visible_prefixes_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.Policy.visible_prefixes_loop.body self catalog subject scope x.1 x.2) (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ scope.segments.val.length + 1)
    (fun x => UScalarTy.Usize.size - 1 - x.2.val) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.Policy.visible_prefixes_loop.body
    mvcgen <;> grind [ScopeRoom]
  · grind
  · have := depth.bound; simp only [LoopBound.steps]; grind

@[spec] theorem policy_expand_Policy_visible_prefixes_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (scope : name.Name) :
    ⦃⌜ScopeRoom scope⌝⦄ policy.expand.Policy.visible_prefixes self catalog subject scope ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.visible_prefixes
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_is_visible_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (scope : name.Name) :
    ⦃⌜ScopeRoom scope⌝⦄ policy.expand.Policy.is_visible self catalog subject scope ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.is_visible
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_is_private_for_subject_and_key_returns (self : store.Policy) (catalog : descriptor.Catalog) (subject : name.Text) (grant : policy.Grant) (held_directly : Bool) (key : name.Text) :
    ⦃⌜ScopeRoom grant.scope⌝⦄ policy.expand.Policy.is_private_for_subject_and_key self catalog subject grant held_directly key ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.is_private_for_subject_and_key
  mvcgen <;> grind

@[spec] theorem policy_expand_hidden_keys_loop_returns (iter : core.slice.iter.Iter name.Text) (catalog : descriptor.Catalog) (policy1 : store.Policy) (caller : server.Caller) (grant : policy.Grant) (held_directly : Bool) (hidden : alloc.vec.Vec name.Text) :
    ⦃⌜hidden.val.length + iter.remaining.length < UScalarTy.Usize.size ∧ ScopeRoom grant.scope⌝⦄ policy.expand.hidden_keys_loop iter catalog policy1 caller grant held_directly hidden ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.hidden_keys_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.hidden_keys_loop.body catalog policy1 caller grant held_directly x.1 x.2) (fun x => x.2.val.length + x.1.remaining.length < UScalarTy.Usize.size)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.hidden_keys_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_hidden_keys_returns (catalog : descriptor.Catalog) (policy1 : store.Policy) (caller : server.Caller) (grant : policy.Grant) (held_directly : Bool) (keys : Slice name.Text) :
    ⦃⌜ScopeRoom grant.scope⌝⦄ policy.expand.hidden_keys catalog policy1 caller grant held_directly keys ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.hidden_keys
  mvcgen <;> grind

@[spec] theorem policy_expand_assigned_loop_returns (iter : core.slice.iter.Iter store.Assignment) (catalog : descriptor.Catalog) (v : alloc.vec.Vec store.Role) (v1 : alloc.vec.Vec store.Assignment) (v2 : alloc.vec.Vec store.Membership) (v3 : alloc.vec.Vec store.Boundary) (v4 : alloc.vec.Vec store.VisibleParent) (v5 : alloc.vec.Vec policy.ScopedCeiling) (v6 : alloc.vec.Vec name.Text) (caller : server.Caller) (rules : alloc.vec.Vec policy.Rule) :
    ⦃⌜rules.val.length + iter.remaining.length < UScalarTy.Usize.size ∧ ∀ a ∈ iter.remaining, ScopeRoom a.grant.scope⌝⦄ policy.expand.assigned_loop iter catalog v v1 v2 v3 v4 v5 v6 caller rules ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ rules.val.length + iter.remaining.length⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.assigned_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.assigned_loop.body catalog v v1 v2 v3 v4 v5 v6 caller x.1 x.2) (fun x => x.2.val.length + x.1.remaining.length ≤ rules.val.length + iter.remaining.length ∧ ∀ a ∈ x.1.remaining, ScopeRoom a.grant.scope)
    (fun x => x.1.remaining.length) (fun r => ∀ v, r = .Ok v → v.val.length ≤ rules.val.length + iter.remaining.length) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.assigned_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_assigned_returns (catalog : descriptor.Catalog) (policy1 : store.Policy) (caller : server.Caller) :
    ⦃⌜∀ a ∈ policy1.bindings.val, ScopeRoom a.grant.scope⌝⦄ policy.expand.assigned catalog policy1 caller ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ policy1.bindings.val.length⌝⦄ := by
  unfold policy.expand.assigned
  mvcgen <;> grind

@[spec] theorem policy_expand_Catalog_scope_returns (self : descriptor.Catalog) (name1 : name.Name) :
    ⦃⌜PatternRoom self⌝⦄ policy.expand.Catalog.scope self name1 ⦃⇓ r => ⌜∀ u, r = .Ok u → ScopeRoom name1⌝⦄ := by
  unfold policy.expand.Catalog.scope
  mvcgen <;> grind [ScopeRoom]

@[spec] theorem policy_expand_Policy_validate_names_loop_returns (iter : core.slice.iter.Iter name.Text) (self : store.Policy) :
    ⦃⌜True⌝⦄ policy.expand.Policy.validate_names_loop iter self ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.validate_names_loop
  refine loop_total (body := fun x => policy.expand.Policy.validate_names_loop.body self x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.validate_names_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_validate_names_returns (self : store.Policy) (names : Slice name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Policy.validate_names self names ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.validate_names
  mvcgen <;> grind

@[spec] theorem policy_expand_Catalog_resource_type_loop0_returns (iter : core.slice.iter.Iter descriptor.Resource) (name1 : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Catalog.resource_type_loop0 iter name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.resource_type_loop0
  refine loop_total (body := fun x => policy.expand.Catalog.resource_type_loop0.body name1 x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Catalog.resource_type_loop0.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem name_Text_join_returns (self : name.Text) (separator : Str) (member : name.Text) :
    ⦃⌜self.val.length + separator.bytes.val.length + member.val.length < UScalarTy.Usize.size⌝⦄ name.Text.join self separator member ⦃⇓ r => ⌜True⌝⦄ := by
  unfold name.Text.join
  mvcgen <;> grind

@[spec] theorem policy_expand_Catalog_resource_type_loop1_returns (iter : core.slice.iter.Iter descriptor.Resource) (name1 : name.Text) :
    ⦃⌜True⌝⦄ policy.expand.Catalog.resource_type_loop1 iter name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.resource_type_loop1
  refine loop_total (body := fun x => policy.expand.Catalog.resource_type_loop1.body name1 x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Catalog.resource_type_loop1.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Catalog_resource_type_returns (self : descriptor.Catalog) (value : policy.ResourceType) :
    ⦃⌜ServiceBound self⌝⦄ policy.expand.Catalog.resource_type self value ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.resource_type
  mvcgen <;> grind [ServiceBound, Str.ofBytes]

@[spec] theorem descriptor_geometry_lower_camel_loop_returns (iter : core.slice.iter.Iter Std.U8) :
    ⦃⌜True⌝⦄ descriptor.geometry.lower_camel_loop iter ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.geometry.lower_camel_loop
  refine loop_total (body := fun x => descriptor.geometry.lower_camel_loop.body x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold descriptor.geometry.lower_camel_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem descriptor_geometry_lower_camel_returns (name1 : name.Text) :
    ⦃⌜True⌝⦄ descriptor.geometry.lower_camel name1 ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.geometry.lower_camel
  mvcgen <;> grind

@[spec] theorem policy_expand_Catalog_declares_loop_returns (iter : core.slice.iter.Iter descriptor.Key) (selector : policy.Selector) :
    ⦃⌜True⌝⦄ policy.expand.Catalog.declares_loop iter selector ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.declares_loop
  refine loop_total (body := fun x => policy.expand.Catalog.declares_loop.body selector x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Catalog.declares_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Catalog_declares_returns (self : descriptor.Catalog) (selector : policy.Selector) :
    ⦃⌜True⌝⦄ policy.expand.Catalog.declares self selector ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.declares
  mvcgen <;> grind

@[spec] theorem policy_expand_Catalog_selector_returns (self : descriptor.Catalog) (selector : policy.Selector) (authoring : Bool) :
    ⦃⌜ServiceBound self⌝⦄ policy.expand.Catalog.selector self selector authoring ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.selector
  mvcgen <;> grind

@[spec] theorem policy_expand_Catalog_selectors_loop_returns (iter : core.slice.iter.Iter policy.Selector) (self : descriptor.Catalog) (authoring : Bool) :
    ⦃⌜ServiceBound self⌝⦄ policy.expand.Catalog.selectors_loop iter self authoring ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.Catalog.selectors_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.Catalog.selectors_loop.body self authoring x) (fun x => True)
    (fun x => x.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.Catalog.selectors_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Catalog_selectors_returns (self : descriptor.Catalog) (selectors : Slice policy.Selector) (authoring : Bool) :
    ⦃⌜ServiceBound self⌝⦄ policy.expand.Catalog.selectors self selectors authoring ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.Catalog.selectors
  mvcgen <;> grind

@[spec] theorem policy_expand_check_grant_returns (catalog : descriptor.Catalog) (policy1 : store.Policy) (grant : policy.Grant) (direct : Bool) (authoring : Bool) :
    ⦃⌜ServiceBound catalog ∧ PatternRoom catalog⌝⦄ policy.expand.check_grant catalog policy1 grant direct authoring ⦃⇓ r => ⌜∀ u, r = .Ok u → ScopeRoom grant.scope⌝⦄ := by
  unfold policy.expand.check_grant
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_selected_keys_loop_returns (iter : core.slice.iter.Iter descriptor.Key) (self : store.Policy) (grant : policy.Grant) (keys : alloc.vec.Vec name.Text) :
    ⦃⌜keys.val.length + iter.remaining.length < UScalarTy.Usize.size⌝⦄ policy.expand.Policy.selected_keys_loop iter self grant keys ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.Policy.selected_keys_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.Policy.selected_keys_loop.body self grant x.1 x.2) (fun x => x.2.val.length + x.1.remaining.length < UScalarTy.Usize.size)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.Policy.selected_keys_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_selected_keys_returns (self : store.Policy) (catalog : descriptor.Catalog) (grant : policy.Grant) :
    ⦃⌜True⌝⦄ policy.expand.Policy.selected_keys self catalog grant ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.selected_keys
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_private_capable_loop_returns (iter : core.slice.iter.Iter store.Boundary) (key : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.private_capable_loop iter key scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.private_capable_loop
  refine loop_total (body := fun x => policy.expand.Policy.private_capable_loop.body key scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.private_capable_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_private_capable_returns (self : store.Policy) (key : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.private_capable self key scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.private_capable
  mvcgen <;> grind

@[spec] theorem policy_expand_below_pattern_loop_returns (v : alloc.vec.Vec domain.Atom) (scope : name.Name) (i : Std.Usize) :
    ⦃⌜v.val.length ≤ scope.segments.val.length⌝⦄ policy.expand.below_pattern_loop v scope i ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.below_pattern_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.below_pattern_loop.body v scope x) (fun x => True)
    (fun x => UScalarTy.Usize.size - 1 - x.val) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.below_pattern_loop.body
    mvcgen <;> grind
  · grind
  · have := i.bound; simp only [LoopBound.steps]; grind

@[spec] theorem policy_expand_below_pattern_returns (pattern : domain.Pattern) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.below_pattern pattern scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.below_pattern
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_below_boundary_loop_returns (iter : core.slice.iter.Iter store.Boundary) (key : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.below_boundary_loop iter key scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.below_boundary_loop
  refine loop_total (body := fun x => policy.expand.Policy.below_boundary_loop.body key scope x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.below_boundary_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_below_boundary_returns (self : store.Policy) (key : name.Text) (scope : name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.below_boundary self key scope ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.below_boundary
  mvcgen <;> grind

@[spec] theorem policy_expand_Policy_check_grant_privacy_loop_returns (iter : core.slice.iter.Iter name.Text) (self : store.Policy) (n : name.Name) (e : policy.Effect) (b : Bool) (visible : Bool) (group : Bool) (direct_mode : Bool) (conditional : Bool) (unnameable_group : Bool) :
    ⦃⌜True⌝⦄ policy.expand.Policy.check_grant_privacy_loop iter self n e b visible group direct_mode conditional unnameable_group ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.check_grant_privacy_loop
  refine loop_total (body := fun x => policy.expand.Policy.check_grant_privacy_loop.body self n e b visible group direct_mode conditional unnameable_group x) (fun _ => True)
    (fun x => x.remaining.length) (fun _ => True) ?_ _ trivial ?_
  · intro x _
    unfold policy.expand.Policy.check_grant_privacy_loop.body
    mvcgen <;> grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_Policy_check_grant_privacy_returns (self : store.Policy) (catalog : descriptor.Catalog) (grant : policy.Grant) (visible : Bool) (group : Bool) (direct_mode : Bool) :
    ⦃⌜True⌝⦄ policy.expand.Policy.check_grant_privacy self catalog grant visible group direct_mode ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold policy.expand.Policy.check_grant_privacy
  mvcgen <;> grind

@[spec] theorem policy_expand_effective_grants_loop_returns (iter : core.slice.iter.Iter policy.Grant) (catalog : descriptor.Catalog) (policy1 : store.Policy) (t : name.Text) (t1 : name.Text) (c : policy.Ceiling) (v : alloc.vec.Vec policy.Grant) (direct : Bool) (rules : alloc.vec.Vec policy.Rule) :
    ⦃⌜rules.val.length + iter.remaining.length < UScalarTy.Usize.size ∧ ServiceBound catalog ∧ PatternRoom catalog⌝⦄ policy.expand.effective_grants_loop iter catalog policy1 t t1 c v direct rules ⦃⇓ r => ⌜True⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  unfold policy.expand.effective_grants_loop
  refine total_iff.mp (loop_total (body := fun x => policy.expand.effective_grants_loop.body catalog policy1 t t1 c v direct x.1 x.2) (fun x => x.2.val.length + x.1.remaining.length < UScalarTy.Usize.size)
    (fun x => x.1.remaining.length) (fun r => True) ?_ _ ?_ ?_) trivial
  · intro x hx
    unfold policy.expand.effective_grants_loop.body
    mvcgen <;> grind
  · grind
  · exact Nat.lt_succ_self _

@[spec] theorem policy_expand_effective_grants_returns (catalog : descriptor.Catalog) (policy1 : store.Policy) (caller : server.Caller) (mode : context.Projection) :
    ⦃⌜ServiceBound catalog ∧ PatternRoom catalog ∧ (∀ a ∈ policy1.bindings.val, ScopeRoom a.grant.scope) ∧ policy1.bindings.val.length + caller.grants.val.length < UScalarTy.Usize.size⌝⦄ policy.expand.effective_grants catalog policy1 caller mode ⦃⇓ r => ⌜True⌝⦄ := by
  unfold policy.expand.effective_grants
  mvcgen <;> grind

end AuthzProof.GrantReads
