module
public import Generated
public import AuthzProof.Laws

/-! Policy store transactions and privacy validation (§§3.5–3.7): atomic
    state preservation on rejected writes, revision monotonicity on accepted
    writes, capacity overflow refusal, and direct-mode private grant refusal. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.StorePrivacy

theorem replace_preserves_state_on_error (s : store.Store) (c : descriptor.Catalog)
    (proposed : store.Policy) (err : policy.expand.PolicyError)
    (h : policy.expand.validate c proposed s.mode = .ok (.Err err)) :
    store.Store.replace s c proposed = .ok (.Err err, s) := by
  unfold store.Store.replace
  simp [h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem replace_overflow_preserves_state (s : store.Store) (c : descriptor.Catalog)
    (proposed : store.Policy)
    (hval : policy.expand.validate c proposed s.mode = .ok (.Ok ()))
    (hmax : s.revision = core.num.U64.MAX) :
    store.Store.replace s c proposed = .ok (.Err .Capacity, s) := by
  unfold store.Store.replace
  simp [hval, hmax, core.result.Result.Insts.CoreOpsTry.branch]

theorem replace_increments_revision (s : store.Store) (c : descriptor.Catalog)
    (proposed : store.Policy)
    (hval : policy.expand.validate c proposed s.mode = .ok (.Ok ()))
    (hlt : s.revision.val < 18446744073709551615) :
    ∃ next : Std.U64, next.val = s.revision.val + 1 ∧
      store.Store.replace s c proposed =
        .ok (.Ok next, { s with policy := proposed, revision := next }) := by
  have hne : ¬ (s.revision = core.num.U64.MAX) := by
    intro heq
    have h1 := congrArg UScalar.val heq
    have h2 : (core.num.U64.MAX).val = 18446744073709551615 := by decide
    omega
  have hroom : s.revision.val + 1 < UScalarTy.U64.size := by
    show s.revision.val + 1 < 2 ^ 64
    omega
  have hadd := UScalar.add_of_lt s.revision (⟨1, by decide⟩ : Std.U64) hroom
  refine ⟨⟨s.revision.val + 1, hroom⟩, rfl, ?_⟩
  unfold store.Store.replace
  simp [hval, hne, hadd, core.result.Result.Insts.CoreOpsTry.branch]

theorem direct_mode_rejects_private_assignment (c : descriptor.Catalog) (p : store.Policy)
    (a : store.Assignment)
    (hrec : match a.recipient with | .Subject id => id.val ≠ [] | .Group id => id.val ≠ [])
    (hpriv : a.grant.private = true) :
    policy.expand.check_assignment c p a true = .ok (.Err .InvalidPrivacy) := by
  unfold policy.expand.check_assignment
  cases hr : a.recipient with
  | Subject id =>
    simp [hr] at hrec
    have hemp : name.Text.is_empty id = .ok false := by
      cases id with
      | mk l bound =>
        simp at hrec
        simp [name.Text.is_empty, alloc.vec.Vec.is_empty, hrec]
    simp [hemp, hpriv]
  | Group id =>
    simp [hr] at hrec
    have hemp : name.Text.is_empty id = .ok false := by
      cases id with
      | mk l bound =>
        simp at hrec
        simp [name.Text.is_empty, alloc.vec.Vec.is_empty, hrec]
    simp [hemp, hpriv]

section
private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def emptyPolicy : store.Policy :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

private theorem store_new_and_replace_reduce :
    (do
      let r ← store.Store.new emptyCatalog emptyPolicy .Direct
      match r with
      | .Ok s =>
        let (res, s') ← store.Store.replace s emptyCatalog emptyPolicy
        Result.ok (res, s'.revision)
      | .Err e => Result.ok (core.result.Result.Err e, (⟨0, by decide⟩ : Std.U64))) =
    .ok (.Ok ⟨1, by decide⟩, ⟨1, by decide⟩) := rfl

#print axioms replace_preserves_state_on_error
#print axioms replace_overflow_preserves_state
#print axioms replace_increments_revision
#print axioms direct_mode_rejects_private_assignment
#print axioms store_new_and_replace_reduce
end

end AuthzProof.StorePrivacy
