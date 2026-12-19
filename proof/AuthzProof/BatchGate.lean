module
public import AuthzProof.Denial
public import AuthzProof.ServerScans

/-! Predicate for an outer batch gate check passing on the fresh translation
    (`Generated.lean`). -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.BatchGate

def GatePass (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (check : request.Check) : Prop :=
  check.address ≠ .Unbound ∧
    policy.Ceiling.permits caller.credential check.permission = .ok true ∧
    server.method_check_preview method check rules errors = .ok .Allowed

end AuthzProof.BatchGate
