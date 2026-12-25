import Generated
import Lean
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! §4.2 rule 11 and §4.3: what each batch lists its items and its parent in, which
    batches can succeed in part, and the error each one gives when every item fails. The compiled descriptors spell the
    operation metadata alone, spell it with its package, or name a message
    that lists no failures. -/
open Aeneas.Bounded authz
set_option maxRecDepth 200000
set_option maxHeartbeats 600000000
namespace PartialBatchCheck

open Lean Elab Term in
elab "descriptorBytes" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/partials.pb"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
macro:max "t%" text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])

def fds : Slice Std.U8 := ⟨descriptorBytes, by decide +kernel⟩

def batches : Result (core.result.Result (List (Str × Option descriptor.Batch)) descriptor.RegistrationError) := do
  match ← descriptor.register.Catalog.interpret fds t%"partials.v1.WidgetService" with
  | .Err e => return .Err e
  | .Ok c => return .Ok (c.methods.val.map fun m => (m.rpc,m.batch))

/-- Items in `names`, all of them under the team that `parent` names when it names one. -/
def names (outcome : descriptor.PartialSuccess) (all_failed : Str) : Option descriptor.Batch := some {
  items := t%"names"
  parent := some ⟨.Parent t%"parent",⟨[⟨⟨[.Literal t%"teams",.Id t%"team"],by decide⟩⟩],by decide⟩,false,⟨[],by decide⟩⟩
  hoisted := ⟨[],by decide⟩
  «partial» := outcome
  item_id := none
  all_failed }

kernel_reduction registered : batches = .ok (.Ok [
  (t%"partials.v1.WidgetService/BatchDeleteWidgets",names .Always
    t%"None of the requests succeeded, refer to the BatchMetadata.failed_requests for individual error details"),
  (t%"partials.v1.WidgetService/PublishWidgets",names .RequestSelected
    t%"None of the requests succeeded, refer to the partials.v1.BatchMetadata.failed_requests for individual error details"),
  (t%"partials.v1.WidgetService/RetireWidgets",names .RequestSelected t%"None of the requests succeeded."),
  (t%"partials.v1.WidgetService/RenewWidgets",names .Never t%""),
  (t%"google.longrunning.Operations/ListOperations",none),(t%"google.longrunning.Operations/GetOperation",none),
  (t%"google.longrunning.Operations/DeleteOperation",none),(t%"google.longrunning.Operations/CancelOperation",none),
  (t%"google.longrunning.Operations/WaitOperation",none)])

#print axioms registered
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``batches])
end PartialBatchCheck
