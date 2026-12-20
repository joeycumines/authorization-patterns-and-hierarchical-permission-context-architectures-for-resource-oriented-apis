import Generated
import Lean
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! Embed the input at each check site so an old olean cannot hide a changed
    fixture. The elaborator constructs byte literals only. -/
open Aeneas.Bounded authz
namespace Suite

open Lean Elab Term in
elab "suiteDescriptors" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/suite.pb"
  unless file.size = 24375 do throwError "unexpected suite fixture size"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
macro:max "utf8%" text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])

macro:max "t%" text:str : term => `((utf8% $text).bytes)

end Suite
