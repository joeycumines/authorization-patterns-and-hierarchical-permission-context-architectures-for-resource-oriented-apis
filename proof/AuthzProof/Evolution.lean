module
public import AuthzProof.Collect
public import AuthzProof.Roles
public import AuthzProof.RoleDiff

/-! §3.7. The role comparison is by key, not by operation class. Effect
    changes are reported only for RPCs served on both sides of the edit. -/
@[expose] public section
open Aeneas.Bounded authz authz.policy.evolution
open AuthzProof.RoleDiff
namespace AuthzProof.Evolution

def Changed (current : descriptor.Catalog) (before : descriptor.Method)
    (change : EffectChange) : Prop :=
  ∃ after, Scan.First (fun m => m.rpc.val = before.rpc.val) current.methods.val after ∧
    before.disposition ≠ .Unimplemented ∧ after.disposition ≠ .Unimplemented ∧
    before.effect ≠ after.effect ∧ change = ⟨before.rpc, before.effect, after.effect⟩

theorem Changed.unique {c m a b} (h : Changed c m a) (k : Changed c m b) : a = b := by
  obtain ⟨_, first, _, _, _, rfl⟩ := h
  obtain ⟨_, first', _, _, _, rfl⟩ := k
  cases first.unique first'
  rfl

def Review (current previous : descriptor.Catalog) (role : store.Role)
    (change : RoleChange) : Prop :=
  change.role = role.name ∧ Issues current role change.issues.val ∧
  ∃ before after, Held previous role before ∧ Held current role after ∧
    Difference after before change.gained.val ∧ Difference before after change.lost.val

theorem Review.unique {c p r a b} (h : Review c p r a) (k : Review c p r b) : a = b := by
  obtain ⟨name, invalid, _, _, left, right, gains, losses⟩ := h
  obtain ⟨name', invalid', _, _, left', right', gains', losses'⟩ := k
  cases left.unique left'
  cases right.unique right'
  have same := Slice.val_inj (invalid.unique invalid')
  have pos := Slice.val_inj (gains.unique gains')
  have neg := Slice.val_inj (losses.unique losses')
  cases a; cases b
  simp_all

def Meaning (current previous : descriptor.Catalog) (roles : Slice store.Role)
    (report : CapabilityDiff) : Prop :=
  Collected (Review current previous) roles.val report.roles.val ∧
    Collected (Changed current) previous.methods.val report.effects.val

theorem review_exists {c p} (now : Authoring.ServiceBound c) (old : Authoring.ServiceBound p)
    (r : store.Role) : ∃ row, Review c p r row := by
  obtain ⟨before, _, held⟩ := role_keys p old r
  obtain ⟨after, _, active⟩ := role_keys c now r
  obtain ⟨plus, _, gained⟩ := difference Roles.named after before
  obtain ⟨minus, _, lost⟩ := difference Roles.named before after
  obtain ⟨errors, _, problems⟩ := issues c now r
  exact ⟨⟨r.name, plus, minus, errors⟩, rfl, problems, _, _, held, active, gained, lost⟩

theorem every_role {c p} (now : Authoring.ServiceBound c) (old : Authoring.ServiceBound p)
    {roles changes} (h : Collected (Review c p) roles changes) :
    changes.map RoleChange.role = roles.map store.Role.name := by
  induction h with
  | nil => rfl
  | keep head _ ih => simp [head.1, ih]
  | skip no => exact (no (review_exists now old _)).elim

def HasKey (c : descriptor.Catalog) (r : store.Role) (key : name.Text) : Prop :=
  RuntimeValid c r ∧ ∃ k ∈ c.keys.val, k.permission.key = key ∧ Selected r k

theorem Review.changes {c p r row} (h : Review c p r row) (key : name.Text) :
    (key ∈ row.gained.val ↔ HasKey c r key ∧ ¬ HasKey p r key) ∧
    (key ∈ row.lost.val ↔ HasKey p r key ∧ ¬ HasKey c r key) := by
  obtain ⟨_, _, _, _, before, after, gained, lost⟩ := h
  simp only [gained.mem_iff, lost.mem_iff, before.mem_iff, after.mem_iff, HasKey, and_self]

private abbrev effects (c : descriptor.Catalog) : Collect.Step descriptor.Method EffectChange :=
  fun (iter, changes) => Catalog.effect_changes_loop.body c iter changes

private theorem effect_step (c : descriptor.Catalog) (m : descriptor.Method) (rest : List descriptor.Method)
    (acc : Slice EffectChange) (room : acc.val.length + 1 < UScalarTy.Usize.size) :
    Collect.Emits (Changed c) (effects c) m rest acc := by
  obtain ⟨next, lookup, spec⟩ := Lookup.rpc c m.rpc
  unfold Collect.Emits effects
  simp only [Catalog.effect_changes_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok,
    textAsBytes, lookup]
  cases next with
  | none =>
    refine .inl ⟨?_, rfl⟩
    rintro ⟨_, x, first, _⟩
    exact spec x first.mem first.1
  | some after =>
    have first : Scan.First (fun x => x.rpc.val = m.rpc.val) c.methods.val after := spec
    obtain ⟨b, compare, ne⟩ := Selectors.method_effect_ne m.effect after.effect
    simp only [compare, bind_ok]
    let change : EffectChange := ⟨m.rpc, m.effect, after.effect⟩
    by_cases includeChange : m.disposition ≠ .Unimplemented ∧
        after.disposition ≠ .Unimplemented ∧ m.effect ≠ after.effect
    · obtain ⟨old, new, different⟩ := includeChange
      have yes := ne.mpr different
      let out : Slice EffectChange := ⟨acc.val ++ [change], by simpa using room⟩
      have push : alloc.vec.Vec.push acc change = .ok out := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      refine .inr ⟨change, out, ⟨after, first, old, new, different, rfl⟩, ?_, rfl⟩
      dsimp only [change] at push
      cases a : m.disposition <;> cases a' : after.disposition <;>
        simp [a, a'] at old new <;> simp [yes, textClone, push]
    · refine .inl ⟨?_, ?_⟩
      · rintro ⟨_, x, found, old, new, diff, _⟩
        cases first.unique found
        exact includeChange ⟨old, new, diff⟩
      cases a : m.disposition <;> cases a' : after.disposition <;>
        simp [a, a', ← ne] at includeChange <;> simp [includeChange]

theorem effect_changes (c p : descriptor.Catalog) :
    Exact (Catalog.effect_changes c p) (fun out => Collected (Changed c) p.methods.val out.val) :=
  Collect.exact_result (Changed c) (effects c) (fun _ _ _ => Changed.unique) (by intros; rfl)
    (effect_step c) p.methods

private abbrev reviews (c p : descriptor.Catalog) : Collect.Step store.Role RoleChange :=
  fun (iter, changes) => Catalog.capability_diff_loop.body c p iter changes

private theorem review_step {c p : descriptor.Catalog} (now : Authoring.ServiceBound c)
    (old : Authoring.ServiceBound p) (r : store.Role) (rest : List store.Role)
    (acc : Slice RoleChange) (room : acc.val.length + 1 < UScalarTy.Usize.size) :
    Collect.Emits (Review c p) (reviews c p) r rest acc := by
  obtain ⟨before, fromOld, fromSpec⟩ := role_keys p old r
  obtain ⟨after, fromNew, toSpec⟩ := role_keys c now r
  obtain ⟨gained, plus, positive⟩ := difference Roles.named after before
  obtain ⟨lost, minus, negative⟩ := difference Roles.named before after
  obtain ⟨errors, checked, problems⟩ := issues c now r
  let row : RoleChange := ⟨r.name, gained, lost, errors⟩
  let out : Slice RoleChange := ⟨acc.val ++ [row], by simpa using room⟩
  have push : alloc.vec.Vec.push acc row = .ok out := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  refine .inr ⟨row, out, ⟨rfl, problems, _, _, fromSpec, toSpec, positive, negative⟩, ?_, rfl⟩
  simp only [reviews, Catalog.capability_diff_loop.body, core.slice.iter.IteratorSliceIter.next,
    bind_ok, fromOld, fromNew, textClone, alloc.vec.Vec.deref_eq, plus, minus, checked]
  rw [push]
  rfl

theorem capability_diff {c p} (now : Authoring.ServiceBound c) (old : Authoring.ServiceBound p)
    (roles : Slice store.Role) :
    Exact (Catalog.capability_diff c p roles) (Meaning c p roles) := by
  have roleLaw : Exact (Catalog.capability_diff_loop ⟨roles.val⟩ c p (alloc.vec.Vec.new _))
      (fun out => Collected (Review c p) roles.val out.val) :=
    Collect.exact_result (Review c p) (reviews c p) (fun _ _ _ => Review.unique) (by intros; rfl)
      (review_step now old) roles
  obtain ⟨rs, left, roleSpec⟩ := roleLaw.out
  obtain ⟨es, right, effectSpec⟩ := (effect_changes c p).out
  refine Exact.of_total ⟨⟨rs, es⟩, ?_, roleSpec, effectSpec⟩ ?_
  · simp only [Catalog.capability_diff, core.slice.iter.into_iter_eq_ok, bind_ok, left, right]
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨ra, ea⟩ ⟨rb, eb⟩
    cases roleLaw.unique ra rb
    cases (effect_changes c p).unique ea eb
    rfl

#print axioms capability_diff
end AuthzProof.Evolution
