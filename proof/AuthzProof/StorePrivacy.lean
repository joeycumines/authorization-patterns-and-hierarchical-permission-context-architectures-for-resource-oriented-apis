module
public import Generated
public import AuthzProof.Prefix

/-! Policy store transactions and privacy validation (§§3.5–3.7): atomic
    state preservation on rejected writes, revision monotonicity on accepted
    writes, capacity overflow refusal, and direct-mode private grant refusal. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.StorePrivacy

def direct : context.Projection → Bool
  | .Direct => true
  | _ => false

theorem mode (p : context.Projection) : context.Projection.is_direct p = .ok (direct p) := by
  cases p <;> rfl

theorem replace_preserves_state_on_error (s : store.Store)
    (proposed : Policy) (err : policy.expand.PolicyError)
    (h : policy.expand.validate s.catalog proposed (direct s.projection) = .ok (.Err err)) :
    store.Store.replace s proposed = .ok (.Err err, s) := by
  rw [store.Store.replace,mode,bind_ok]
  simp [h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem replace_overflow_preserves_state (s : store.Store)
    (proposed : Policy)
    (hval : policy.expand.validate s.catalog proposed (direct s.projection) = .ok (.Ok ()))
    (hmax : s.revision = core.num.U64.MAX) :
    store.Store.replace s proposed = .ok (.Err .Capacity, s) := by
  rw [store.Store.replace,mode,bind_ok]
  simp [hval, hmax, core.result.Result.Insts.CoreOpsTry.branch]

theorem replace_increments_revision (s : store.Store)
    (proposed : Policy)
    (hval : policy.expand.validate s.catalog proposed (direct s.projection) = .ok (.Ok ()))
    (hlt : s.revision.val < 18446744073709551615) :
    ∃ next : Std.U64, next.val = s.revision.val + 1 ∧
      store.Store.replace s proposed =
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
  rw [store.Store.replace,mode,bind_ok]
  simp [hval, hne, hadd, core.result.Result.Insts.CoreOpsTry.branch]

theorem direct_mode_rejects_private_assignment (c : descriptor.Catalog) (p : Policy)
    (a : Assignment)
    (hrec : match a.recipient with | .Subject id => id.bytes.val ≠ [] | .Group id => id.bytes.val ≠ [])
    (hpriv : a.grant.private = true) :
    policy.expand.check_assignment c p a true = .ok (.Err .InvalidPrivacy) := by
  unfold policy.expand.check_assignment
  cases hr : a.recipient <;> simp [hr] at hrec <;> simp [textIsEmpty,hrec,hpriv]

#print axioms replace_preserves_state_on_error
#print axioms replace_overflow_preserves_state
#print axioms replace_increments_revision
#print axioms direct_mode_rejects_private_assignment
end AuthzProof.StorePrivacy
