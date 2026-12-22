module
public import AuthzProof.ScreenBatchRegion

/-! §4.3. A proof over the parent alone does not authorize an unbindable
item. The proof for each item key covers everything below that parent. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Grants

def ScopesTouch (p : domain.Pattern) (n : name.Name) : Prop :=
  ∀ i < min p.atoms.val.length n.segments.val.length, Grants.Agrees p n i

private theorem different_text (a b : Str) :
    core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString a b =
      .ok (!decide (a = b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let yes ← alloc.string.String.eq a b; pure (!yes)) = _
  rw [Lookup.equal]
  rfl

theorem scopes_touch (p : domain.Pattern) (n : name.Name) :
    Tests (server.scopes_touch p n) (ScopesTouch p n) := by
  have left (i : Std.Usize) : i < alloc.vec.Vec.len p.atoms ↔ i.val < p.atoms.val.length :=
    ShapeBound.below
  have right (i : Std.Usize) : i < Slice.len n.segments ↔ i.val < n.segments.val.length := by
    change i.val < (Slice.len n.segments).val ↔ _
    rw [Slice.len_val]
  refine indexed_all (server.scopes_touch_loop.body p n) (Grants.Agrees p n)
    (min p.atoms.val.length n.segments.val.length)
    (Nat.lt_of_le_of_lt (Nat.min_le_left ..) p.atoms.bound) ?_ ?_
  · intro i last
    by_cases l : i.val < p.atoms.val.length
    · have r : ¬ i.val < n.segments.val.length := by omega
      simp [server.scopes_touch_loop.body, nameSegments, left, right, l, r]
    simp [server.scopes_touch_loop.body, left, l]
  · intro i j hi next
    have l : i.val < p.atoms.val.length := by omega
    have r : i.val < n.segments.val.length := by omega
    simp only [server.scopes_touch_loop.body, nameSegments, left, right, l, r, ite_true, bind_ok,
      alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq, Slice.index_usize_of_lt _ _ l,
      Slice.index_usize_of_lt _ _ r, SchemaRules.advance_known i j next,
      Grants.Agrees, List.getElem?_eq_getElem l, List.getElem?_eq_getElem r]
    cases atI : p.atoms.val[i.val] with
    | Id _ => simp
    | Literal t => by_cases eq : t = n.segments.val[i.val] <;> simp [different_text, eq, eq_comm]

def HoldsBelow (rs : List policy.Rule) (bs : Slice policy.document.Boundary) (k : Str)
    (p : domain.Pattern) : Prop :=
  RangeHeld rs bs k p ∧
    ∀ r ∈ rs, ¬ (r.effect = .Forbid ∧ k ∈ r.keys.val ∧ ScopesTouch p r.scope)

theorem holds_below (rs : Slice policy.Rule) (bs : Slice policy.document.Boundary) (k : Str)
    (p : domain.Pattern) :
    Tests (server.holds_below rs bs k p) (HoldsBelow rs.val bs k p) := by
  obtain ⟨held, test, all⟩ := universal rs k p
  obtain ⟨priv, probe, privacy⟩ := private_below bs k p
  let body := server.holds_below_loop.body rs bs k p
  have last : body ⟨[]⟩ = .ok (.done (held && !priv)) := by
    cases held <;> simp [body, server.holds_below_loop.body, test, probe]
  have scan := screen_all body
    (fun r => ¬ (r.effect = .Forbid ∧ k ∈ r.keys.val ∧ ScopesTouch p r.scope))
    (held && !priv) last (by
      intro r tail
      obtain ⟨touch, run, spec⟩ := scopes_touch p r.scope
      cases touch <;> cases eff : r.effect <;> by_cases key : k ∈ r.keys.val <;>
        simp [body, server.holds_below_loop.body, eff, policy.Effect.Insts.CoreCmpPartialEqEffect.eq,
          policy.Effect.read_discriminant, Decision.ruleLaws.selects, alloc.string.String.deref,
          alloc.string.String.as_str, key, run, ← spec]) rs.val
  simp only [server.holds_below, server.holds_below_loop, into_iter_eq_ok, bind_ok]
  exact scan.same (by simp [HoldsBelow, RangeHeld, ← all, ← privacy, Bool.and_eq_true, Bool.not_eq_true, and_assoc])

def CoversItemCheck (rs : List policy.Rule) (bs : Slice policy.document.Boundary)
    (p : domain.Pattern) (c : request.Check) : Prop :=
  match c.target with
  | .Root => Universal rs c.permission.key RootRegion
  | _ => HoldsBelow rs bs c.permission.key p

/-- A known region and a nonempty description of the item are required.
Every active check must be established independently of any item's row. -/
def ReportsUnbindable (region : Option domain.Pattern) (item : request.Item)
    (rs : List policy.Rule) (bs : Slice policy.document.Boundary) : Prop :=
  ∃ p, region = some p ∧
    (item.checks.val ≠ [] ∨ item.address ≠ none) ∧
    ∀ c ∈ item.checks.val, CoversItemCheck rs bs p c

theorem may_report_unbindable (region : Option domain.Pattern) (item : request.Item)
    (rs : Slice policy.Rule) (bs : Slice policy.document.Boundary) :
    Tests (server.may_report_unbindable region item rs bs) (ReportsUnbindable region item rs.val bs) := by
  cases region with
  | none => exact ⟨false, rfl, by simp [ReportsUnbindable]⟩
  | some p =>
    let finish := !decide (item.checks.val = []) || item.address.isSome
    let body := server.may_report_unbindable_loop.body p item.checks item.address rs bs
    have last : body ⟨[]⟩ = .ok (.done finish) := by
      by_cases no : item.checks.val = [] <;>
        simp [body, server.may_report_unbindable_loop.body, empty, finish, no, core.option.Option.is_some]
    have scan := screen_all body (CoversItemCheck rs.val bs p) finish last (by
      intro c tail
      obtain ⟨root, all, allSpec⟩ := universal rs c.permission.key RootRegion
      obtain ⟨below, coverage, coverSpec⟩ := holds_below rs bs c.permission.key p
      unfold RootRegion at all allSpec
      cases t : c.target <;> cases root <;> cases below <;>
        simp [body, server.may_report_unbindable_loop.body, CoversItemCheck, t, RootRegion,
          descriptor.Target.is_root, all, coverage, ← allSpec, ← coverSpec]) item.checks.val
    simp only [server.may_report_unbindable, server.may_report_unbindable_loop, bind_ok,
      alloc.vec.Vec.deref_eq, iter_eq_ok]
    exact scan.same (by simp [ReportsUnbindable, finish, Bool.or_eq_true, Option.isSome_iff_ne_none])

#print axioms scopes_touch
#print axioms may_report_unbindable
end AuthzProof.Enforcement
