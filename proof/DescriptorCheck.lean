import Generated
import Lean
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-!
Run from proof/ with `lake env lean -s 262144 DescriptorCheck.lean`.
The elaborator embeds byte literals only; it does not know protobuf. The
offset expectations below describe the five FileDescriptorProto entries in
the Buf-generated `widgets.pb` FileDescriptorSet: the tag and varint length
precede each payload. Update them when regenerating the fixture.
-/

open Aeneas.Bounded authz
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

open Lean Elab Term in
elab "widgetsDescriptors" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/widgets.pb"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean Elab Term in
elab "octets " start:num count:num : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/widgets.pb"
  let first := start.getNat
  let after := first + count.getNat
  unless after ≤ file.size do throwError "Fixture shorter than expected"
  let bytes := (file.extract first after).data.toList
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (bytes.map fun b => mkApp byte (mkNatLit b.toNat))

def input : Slice Std.U8 := ⟨widgetsDescriptors, by decide +kernel⟩
def descriptor : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 3 14693, by decide +kernel⟩⟩
def annotations : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 14699 1606, by decide +kernel⟩⟩
def resource : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 16308 1007, by decide +kernel⟩⟩
def behavior : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 17318 484, by decide +kernel⟩⟩
def widgets : wire.Field := ⟨⟨1, by decide⟩, .Bytes ⟨octets 17805 782, by decide +kernel⟩⟩

def decode := wire.decode input .Descriptor
kernel_reduction check_descriptor : decode =
  .ok (.Ok ⟨[descriptor, annotations, resource, behavior, widgets], by decide⟩)

#print axioms check_descriptor
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``decode])
set_option pp.deepTerms true in
set_option pp.maxSteps 3000000 in
#reduce (implicits := true) decode
