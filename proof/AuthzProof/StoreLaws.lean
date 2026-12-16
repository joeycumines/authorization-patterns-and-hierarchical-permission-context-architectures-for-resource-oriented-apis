module
public import AuthzProof.StorePrivacy

/-! Store transaction entry points beyond replace (§§3.5–3.7): construction,
    add/remove mutations, revision increments and rejected-write state
    preservation. Reductions exercise the generated public entry points on
    concrete policies and inspect the full result and next state. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.StoreLaws
open AuthzProof

theorem new_ok (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (h : policy.expand.validate c p mode = .ok (.Ok ())) :
    store.Store.new c p mode =
      .ok (.Ok ⟨p, ⟨0, by decide⟩, mode⟩) := by
  unfold store.Store.new
  simp [h, core.result.Result.Insts.CoreOpsTry.branch]

theorem new_error (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (e : policy.expand.PolicyError)
    (h : policy.expand.validate c p mode = .ok (.Err e)) :
    store.Store.new c p mode = .ok (.Err e) := by
  unfold store.Store.new
  simp [h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

section
set_option maxRecDepth 10000

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def rootName : name.Name := ⟨⟨[], by decide⟩⟩

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def emptyPolicy : store.Policy :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

private def emptyStore : store.Store := ⟨emptyPolicy, ⟨0, by decide⟩, .Direct⟩

private def anyRead : policy.Selector := ⟨.Any, .Class .Read⟩

private def roleV : store.Role := ⟨txt [118], ⟨[anyRead], by decide⟩⟩

private def grantRoot : policy.Grant :=
  ⟨rootName, .Selectors ⟨[anyRead], by decide⟩, .Permit, .Unrestricted, none,
   false, false, false⟩

private def assignmentV : store.Assignment := ⟨.Subject (txt [97]), grantRoot⟩

private def membershipV : store.Membership := ⟨txt [103], txt [97]⟩

private def boundaryAtoms : alloc.vec.Vec domain.Atom :=
  ⟨[.Literal (txt [99, 111, 109, 112, 97, 110, 105, 101, 115]),
    .Id (txt [99, 111, 109, 112, 97, 110, 121]),
    .Literal (txt [116, 101, 97, 109, 115])], by decide⟩

private def boundaryV : store.Boundary := ⟨txt [107], ⟨boundaryAtoms⟩⟩

private def keyK : descriptor.Key :=
  ⟨⟨txt [107], txt [116], txt [111], .Read, false⟩,
   ⟨[⟨boundaryAtoms⟩], by decide⟩⟩

private def boundaryCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[keyK], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def ceilingV : policy.ScopedCeiling := ⟨rootName, .Unrestricted⟩

private theorem new_empty_reduce :
    store.Store.new emptyCatalog emptyPolicy .Direct =
      .ok (.Ok { policy := emptyPolicy, revision := ⟨0, by decide⟩, mode := .Direct }) := rfl

private theorem new_rejects_private_direct_reduce :
    store.Store.new emptyCatalog
      ⟨⟨[], by decide⟩, ⟨[⟨.Subject (txt [97]),
        { grantRoot with «private» := true }⟩], by decide⟩, ⟨[], by decide⟩,
       ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩ .Direct =
      .ok (.Err .InvalidPrivacy) := rfl

private theorem add_assignment_reduce :
    (do
      let (res, s) ← store.Store.add_assignment emptyStore emptyCatalog assignmentV
      return (res, s.revision, s.policy.bindings)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[assignmentV], by decide⟩) := rfl

private theorem add_membership_reduce :
    (do
      let (res, s) ← store.Store.add_membership emptyStore emptyCatalog membershipV
      return (res, s.revision, s.policy.memberships)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[membershipV], by decide⟩) := rfl

private theorem add_ceiling_reduce :
    (do
      let (res, s) ← store.Store.add_ceiling emptyStore emptyCatalog ceilingV
      return (res, s.revision, s.policy.ceilings)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[ceilingV], by decide⟩) := rfl

private theorem add_boundary_reduce :
    (do
      let (res, s) ← store.Store.add_boundary emptyStore boundaryCatalog boundaryV
      return (res, s.revision, s.policy.boundaries)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[boundaryV], by decide⟩) := rfl

private theorem upsert_role_reduce :
    (do
      let (res, s) ← store.Store.upsert_role emptyStore emptyCatalog roleV
      return (res, s.revision, s.policy.roles)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[roleV], by decide⟩) := rfl

private theorem remove_role_reduce :
    (do
      let (res, s) ← store.Store.remove_role
        { emptyStore with
          policy := ⟨⟨[roleV], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
            ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩,
          revision := ⟨0, by decide⟩ }
        emptyCatalog (txt [118])
      return (res, s.revision, s.policy.roles)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[], by decide⟩) := rfl

private theorem remove_assignment_reduce :
    (do
      let (res, s) ← store.Store.remove_assignment
        { emptyStore with
          policy := ⟨⟨[], by decide⟩, ⟨[assignmentV], by decide⟩, ⟨[], by decide⟩,
            ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩,
          revision := ⟨0, by decide⟩ }
        emptyCatalog (.Subject (txt [97])) rootName
      return (res, s.revision, s.policy.bindings)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[], by decide⟩) := rfl

private theorem remove_membership_reduce :
    (do
      let (res, s) ← store.Store.remove_membership
        { emptyStore with
          policy := ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[membershipV], by decide⟩,
            ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩,
          revision := ⟨0, by decide⟩ }
        emptyCatalog (txt [103]) (txt [97])
      return (res, s.revision, s.policy.memberships)) =
    .ok (.Ok (⟨1, by decide⟩),
      ⟨1, by decide⟩, ⟨[], by decide⟩) := rfl

private theorem replace_error_preserves_state_reduce :
    (do
      let (res, s) ← store.Store.replace
        { emptyStore with revision := core.num.U64.MAX }
        emptyCatalog
        ⟨⟨[], by decide⟩, ⟨[⟨.Subject (txt [97]),
          { grantRoot with «private» := true }⟩], by decide⟩, ⟨[], by decide⟩,
         ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
      return (res, s.revision)) =
    .ok (.Err .InvalidPrivacy, core.num.U64.MAX) := rfl

private theorem replace_overflow_preserves_state_reduce :
    (do
      let (res, s) ← store.Store.replace
        { emptyStore with revision := core.num.U64.MAX } emptyCatalog emptyPolicy
      return (res, s.revision)) =
    .ok (.Err .Capacity, core.num.U64.MAX) := rfl

#print axioms new_ok
#print axioms new_error
#print axioms add_assignment_reduce
#print axioms upsert_role_reduce
#print axioms remove_assignment_reduce
end
end AuthzProof.StoreLaws
