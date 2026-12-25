import Generated
import Lean
import AuthzProof.ArchetypeSummary

/-! Batch Update, Admin read and Service root: closed reduction over the generated Catalog.interpret result.
    The summary reads services, resources, keys and binding patterns, method
    effects/dispositions/streaming, requirement targets/patterns/conditions,
    filters, batches, addresses, writer metadata and field-guard keys. -/
open Aeneas.Bounded authz
open ArchetypeSummary
set_option maxRecDepth 200000
set_option maxHeartbeats 600000000
namespace ArchetypeBatchCheck

open Lean Elab Term in
elab "archetypeDescriptors" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/archetypes_batch_admin.pb"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
macro "utf8% " text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])

def fds : Slice Std.U8 := ⟨archetypeDescriptors, by decide +kernel⟩

def checks : Result (core.result.Result (List Bool) descriptor.RegistrationError) := do
  match ← descriptor.register.Catalog.interpret fds (utf8% "widgets.v1.WidgetService") with
  | .Err e => return .Err e
  | .Ok c =>
    return .Ok [
      serviceSummary c == some (b (utf8% "widgets.example")),
      keyNames c == [(b (utf8% "widgets.update")), (b (utf8% "widgets.create")), (b (utf8% "widgets.setOwner")), (b (utf8% "teams.inspectAccessPolicy")), (b (utf8% "service.exportAuditLog"))],
      keyEntries c == [((b (utf8% "widgets.update")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]]), ((b (utf8% "widgets.create")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]), ((b (utf8% "widgets.setOwner")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))], [(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]), ((b (utf8% "teams.inspectAccessPolicy")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]), ((b (utf8% "service.exportAuditLog")), [[]])],
      explicitKeys c == [],
      resourceSummaries c == [(b (utf8% "widgets.example/Team"), b (utf8% "teams"), b (utf8% "widgets.v1.Team"), b (utf8% "widgets.example"), b (utf8% "Team"), b (utf8% "name"), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]),
        (b (utf8% "widgets.example/Widget"), b (utf8% "widgets"), b (utf8% "widgets.v1.Widget"), b (utf8% "widgets.example"), b (utf8% "Widget"), b (utf8% "name"), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]])],
      methodSummaries c == [
              methodS (utf8% "widgets.v1.WidgetService/BatchUpdateWidgets") (utf8% "widgets.v1.BatchUpdateWidgetsRequest") 1 0 (utf8% "") false [reqS (utf8% "widgets.update") 2 1 (b (utf8% "requests[].widget.name")) true [] none [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]], reqS (utf8% "widgets.create") 1 3 (b (utf8% "requests[].widget.name")) true [] (some (b (utf8% "requests[].allow_missing"))) [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]]] none (some (batchS (utf8% "requests") (some (utf8% "parent", [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]])) [] 0 (utf8% ""))) (some (addrS 7 (utf8% "widgets.example/Widget") [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]])),
              methodS (utf8% "widgets.v1.WidgetService/InspectAccessPolicy") (utf8% "widgets.v1.InspectAccessPolicyRequest") 0 0 (utf8% "") false [reqS (utf8% "teams.inspectAccessPolicy") 4 1 (b (utf8% "name")) false [] none [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]] none none none,
              methodS (utf8% "widgets.v1.WidgetService/ExportAuditLog") (utf8% "widgets.v1.ExportAuditLogRequest") 1 0 (utf8% "") false [reqS (utf8% "service.exportAuditLog") 4 0 (b (utf8% "")) false [] none [[]]] none none none
            ],
      writerPresent c (utf8% "widgets.v1.WidgetService/BatchUpdateWidgets") == true,
      writerOperation c (utf8% "widgets.v1.WidgetService/BatchUpdateWidgets") == some 1,
      writerBody c (utf8% "widgets.v1.WidgetService/BatchUpdateWidgets") == some (b (utf8% "requests[].widget")),
      writerUpsert c (utf8% "widgets.v1.WidgetService/BatchUpdateWidgets") == some true,
      writerFields c (utf8% "widgets.v1.WidgetService/BatchUpdateWidgets") == some [[fieldS (utf8% "name") true none, fieldS (utf8% "display_name") false none, fieldS (utf8% "owner") false (some (b (utf8% "widgets.setOwner")))]]
    ]

theorem archetype_reduce :
    checks = .ok (.Ok [true, true, true, true, true, true, true, true, true, true, true]) := rfl

#print axioms archetype_reduce

end ArchetypeBatchCheck
