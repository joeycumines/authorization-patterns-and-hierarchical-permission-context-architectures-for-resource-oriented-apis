import Suite.Etag

/-! From descriptor bytes to the complete quoted tag: reading the API, spelling
    its canonical form and hashing it. -/
open Aeneas.Bounded authz
namespace Suite
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def fds : Slice Std.U8 := ⟨suiteDescriptors, by decide +kernel⟩
def catalog := descriptor.register.Catalog.interpret fds (t% "suite.v1.WidgetService")

def tagged : Result (core.result.Result Str descriptor.RegistrationError) := do
  match ← catalog with
  | .Err e => return .Err e
  | .Ok c => return .Ok (← server.etag.descriptor_etag c)

kernel_reduction quoted : tagged = .ok (.Ok expectedTag)

#print axioms quoted
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``tagged, ``expectedTag])
#reduce (implicits := true) tagged
end Suite
