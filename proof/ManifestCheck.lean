import Generated
import Lean
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! §4.2. From descriptor bytes to the interpretation manifest that a service
    gives to its own browser application. The expected text is written from the
    declarations in `widgets.proto` and the format that `Catalog::manifest`
    documents. It carries the tag that the server reports for the same API. -/
open Aeneas.Bounded authz
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000
namespace ManifestCheck

open Lean Elab Term in
elab "descriptorBytes" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/widgets.pb"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
/-- The bytes of some lines, one after another. -/
macro:max "lines%" "[" lines:str,* "]" : term => do
  let texts := lines.getElems.map (·.getString)
  let bytes := (String.join texts.toList).toUTF8.data.map fun b =>
    Syntax.mkApp (mkIdent ``UScalar.wrap) #[mkIdent ``UScalarTy.U8,Syntax.mkNumLit (toString b.toNat)]
  `([$bytes,*])

def fds : Slice Std.U8 := ⟨descriptorBytes, by decide +kernel⟩
def service : Str := ⟨⟨lines% ["widgets.v1.WidgetService"],by decide⟩⟩

def manifest : Result (core.result.Result (Str × Option (alloc.vec.Vec Std.U8)) descriptor.RegistrationError) := do
  match ← descriptor.register.Catalog.interpret fds service with
  | .Err e => return .Err e
  | .Ok catalog => return .Ok (← server.etag.descriptor_etag catalog,← server.manifest.Catalog.manifest catalog)

def tag : Str := ⟨⟨lines% ["\"2b1ea160fb16d8c4a55173fb49b301a3a14142993253672b3c79e15a91d589f2\""],by decide⟩⟩
def text : List Std.U8 := lines% [
  "{\"schemaVersion\":1,\"descriptorEtag\":\"\\\"",
  "2b1ea160fb16d8c4a55173fb49b301a3a14142993253672b3c79e15a91d589f2",
  "\\\"\",\"service\":\"widgets.v1.WidgetService\",\"apiService\":\"widgets.example\",",
  "\"enabledExtensions\":[],\"resources\":[{\"type\":\"widgets.example/Widget\",\"plural\":\"widgets\",\"patterns\":[\"companies/{company}/teams/{team}/widgets/{widget}\"]}],",
  "\"keys\":[{\"key\":\"widgets.get\",\"resourceType\":\"widgets.example/Widget\",\"operation\":\"get\",\"accessClass\":\"READ\",",
  "\"explicitGrantOnly\":false,\"patterns\":[\"companies/{company}/teams/{team}/widgets/{widget}\"]},",
  "{\"key\":\"widgets.list\",\"resourceType\":\"widgets.example/Widget\",\"operation\":\"list\",\"accessClass\":\"READ\",",
  "\"explicitGrantOnly\":false,\"patterns\":[\"companies/{company}/teams/{team}\"]}],",
  "\"methods\":[{\"rpc\":\"widgets.v1.WidgetService/GetWidget\",\"input\":\"widgets.v1.GetWidgetRequest\",",
  "\"disposition\":\"REQUIREMENTS\",\"effect\":\"READ_ONLY\",\"serverStreaming\":false,",
  "\"requirements\":[{\"key\":\"widgets.get\",\"binding\":{\"target\":{\"resource\":\"name\"},\"patterns\":[\"companies/{company}/teams/{team}/widgets/{widget}\"],",
  "\"perItem\":false,\"wildcardVariables\":[]}}],",
  "\"address\":{\"operation\":\"GET\",\"resourceType\":\"widgets.example/Widget\",\"binding\":{\"target\":{\"resource\":\"name\"},",
  "\"patterns\":[\"companies/{company}/teams/{team}/widgets/{widget}\"],\"perItem\":false,\"wildcardVariables\":[]}}},",
  "{\"rpc\":\"widgets.v1.WidgetService/ListWidgets\",\"input\":\"widgets.v1.ListWidgetsRequest\",",
  "\"disposition\":\"REQUIREMENTS\",\"effect\":\"READ_ONLY\",\"serverStreaming\":false,",
  "\"requirements\":[{\"key\":\"widgets.list\",\"binding\":{\"target\":{\"parent\":\"parent\"},\"patterns\":[\"companies/{company}/teams/{team}\"],",
  "\"perItem\":false,\"wildcardVariables\":[\"team\"]}}],",
  "\"address\":{\"operation\":\"LIST\",\"resourceType\":\"widgets.example/Widget\",\"binding\":{\"target\":{\"parent\":\"parent\"},",
  "\"patterns\":[\"companies/{company}/teams/{team}\"],\"perItem\":false,\"wildcardVariables\":[\"team\"]}}}],",
  "\"messages\":[{\"name\":\"widgets.v1.GetWidgetRequest\",\"mapEntry\":false,\"fields\":[",
  "{\"name\":\"name\",\"jsonName\":\"name\",\"kind\":\"STRING\",\"repeated\":false,\"explicit\":false}]},",
  "{\"name\":\"widgets.v1.ListWidgetsRequest\",\"mapEntry\":false,\"fields\":[",
  "{\"name\":\"parent\",\"jsonName\":\"parent\",\"kind\":\"STRING\",\"repeated\":false,\"explicit\":false},",
  "{\"name\":\"page_size\",\"jsonName\":\"pageSize\",\"kind\":\"INT32\",\"repeated\":false,\"explicit\":false},",
  "{\"name\":\"page_token\",\"jsonName\":\"pageToken\",\"kind\":\"STRING\",\"repeated\":false,\"explicit\":false}]}],\"enums\":[]}"]

kernel_reduction complete : manifest = .ok (.Ok (tag,some ⟨text,by decide +kernel⟩))

#print axioms complete
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``manifest])
#reduce (implicits := true) manifest
end ManifestCheck
