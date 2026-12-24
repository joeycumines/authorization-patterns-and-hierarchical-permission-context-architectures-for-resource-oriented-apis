import Suite.Catalog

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

-- Includes the selected symbol, extension mapping, retained schema and every writer node.
kernel_reduction interpreted : catalog = .ok (.Ok expected)

#print axioms interpreted
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``catalog, ``expected])
#reduce (implicits := true) catalog
end Suite
