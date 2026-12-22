import Generated
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! Each 0x0b opens field 1 and each 0x0c closes it. A decoder must preserve
every tag, and must reject a mismatched final close even after a long drain. -/
open Aeneas.Bounded authz
namespace GroupStack
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000
set_option pp.structureInstances false

def depth : Nat := 512

def input (last : Std.U8) : Slice Std.U8 :=
  ⟨List.replicate depth ⟨11, by decide⟩ ++ List.replicate (depth - 1) ⟨12, by decide⟩ ++ [last],
    by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; decide⟩

def expected : Slice wire.Field :=
  ⟨List.replicate depth ⟨⟨1, by decide⟩, .Start⟩ ++ List.replicate depth ⟨⟨1, by decide⟩, .End⟩,
    by simp only [List.length_append, List.length_replicate]; decide⟩

kernel_reduction balanced : wire.decode (input ⟨12, by decide⟩) .Message = .ok (.Ok expected)
kernel_reduction wrongField : wire.decode (input ⟨20, by decide⟩) .Message = .ok (.Err .InvalidGroup)

#print axioms balanced
#print axioms wrongField
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``wire.decode, ``input, ``expected])
#reduce (implicits := true) wire.decode (input ⟨12, by decide⟩) .Message
#reduce (implicits := true) wire.decode (input ⟨20, by decide⟩) .Message
end GroupStack
