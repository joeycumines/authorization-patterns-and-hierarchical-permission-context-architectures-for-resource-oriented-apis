module
public import AuthzProof.BatchGate

/-! Placeholder module for batch outcome laws on the fresh translation
    (`Generated.lean`); the old `atomic_batch_effects` and `batch_item_denial`
    helpers were replaced by `atomic_batch_outcome` and `partial_batch_outcome`
    in `src/server.rs`. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.BatchEffects

end AuthzProof.BatchEffects
