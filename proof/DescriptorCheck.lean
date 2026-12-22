import Generated
import Lean
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-!
Run from proof/ with `lake env lean -s 262144 DescriptorCheck.lean`.
The elaborator embeds byte literals only; it does not know protobuf. The
offsets come from compiling each of the five .proto files independently
with protoc 37.0 and concatenating the resulting one-file descriptor sets.
Each has a one-byte tag and two-byte length. See tests/fixtures/compile.sh.
-/

open Aeneas.Bounded authz
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

open Lean Elab Term in
elab "octets " start:num count:num : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/widgets.pb"
  unless file.size = 17950 do throwError "Wrong descriptor fixture size"
  let first := start.getNat
  let after := first + count.getNat
  unless after ≤ file.size do throwError "Fixture shorter than expected"
  let bytes := (file.extract first after).data.toList
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (bytes.map fun b => mkApp byte (mkNatLit b.toNat))

def input : Slice Std.U8 := ⟨octets 0 17950, by decide +kernel⟩
def descriptor : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 3 14056, by decide +kernel⟩⟩
def annotations : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 14062 1606, by decide +kernel⟩⟩
def resource : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 15671 1007, by decide +kernel⟩⟩
def behavior : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 16681 484, by decide +kernel⟩⟩
def widgets : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 17168 782, by decide +kernel⟩⟩

def decode := wire.decode input .Descriptor
kernel_reduction check_descriptor : decode =
  .ok (.Ok ⟨[descriptor, annotations, resource, behavior, widgets], by decide⟩)

#print axioms check_descriptor
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``decode])
set_option pp.deepTerms true in
set_option pp.maxSteps 3000000 in
#reduce (implicits := true) decode
