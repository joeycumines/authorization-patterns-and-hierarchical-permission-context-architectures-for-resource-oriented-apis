import Generated
import Lean
import AuthzProof.ArchetypeSummary

/-! Get, List, Create, Update and Field Guard: closed reduction over the generated Catalog.interpret result.
    The summary reads services, resources, keys and binding patterns, method
    effects/dispositions/streaming, requirement targets/patterns/conditions,
    filters, batches, addresses, writer metadata and field-guard keys. -/
open Aeneas.Bounded authz
open ArchetypeSummary
set_option maxRecDepth 200000
set_option maxHeartbeats 600000000
namespace ArchetypeCoreCheck

open Lean Elab Term in
elab "archetypeDescriptors" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/archetypes_core.pb"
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
      keyNames c == [(b (utf8% "widgets.get")), (b (utf8% "widgets.list")), (b (utf8% "widgets.create")), (b (utf8% "widgets.setOwner")), (b (utf8% "widgets.update"))],
      keyEntries c == [((b (utf8% "widgets.get")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]]), ((b (utf8% "widgets.list")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]), ((b (utf8% "widgets.create")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]), ((b (utf8% "widgets.setOwner")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))], [(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]]), ((b (utf8% "widgets.update")), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]])],
      explicitKeys c == [],
      resourceSummaries c == [(b (utf8% "widgets.example/Widget"), b (utf8% "widgets"), b (utf8% "widgets.v1.Widget"), b (utf8% "widgets.example"), b (utf8% "Widget"), b (utf8% "name"), [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]])],
      methodSummaries c == [
              methodS (utf8% "widgets.v1.WidgetService/GetWidget") (utf8% "widgets.v1.GetWidgetRequest") 0 0 (utf8% "") false [reqS (utf8% "widgets.get") 0 1 (b (utf8% "name")) false [] none [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]]] none none (some (addrS 0 (utf8% "widgets.example/Widget") [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]])),
              methodS (utf8% "widgets.v1.WidgetService/ListWidgets") (utf8% "widgets.v1.ListWidgetsRequest") 0 0 (utf8% "") false [reqS (utf8% "widgets.list") 0 2 (b (utf8% "parent")) false [(b (utf8% "team"))] none [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]] none none (some (addrS 1 (utf8% "widgets.example/Widget") [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]])),
              methodS (utf8% "widgets.v1.WidgetService/CreateWidget") (utf8% "widgets.v1.CreateWidgetRequest") 1 0 (utf8% "") false [reqS (utf8% "widgets.create") 1 2 (b (utf8% "parent")) false [] none [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]]] none none (some (addrS 2 (utf8% "widgets.example/Widget") [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team"))]])),
              methodS (utf8% "widgets.v1.WidgetService/UpdateWidget") (utf8% "widgets.v1.UpdateWidgetRequest") 1 0 (utf8% "") false [reqS (utf8% "widgets.update") 2 1 (b (utf8% "widget.name")) false [] none [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]], reqS (utf8% "widgets.create") 1 3 (b (utf8% "widget.name")) false [] (some (b (utf8% "allow_missing"))) [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]]] none none (some (addrS 3 (utf8% "widgets.example/Widget") [[(0, b (utf8% "companies")), (1, b (utf8% "company")), (0, b (utf8% "teams")), (1, b (utf8% "team")), (0, b (utf8% "widgets")), (1, b (utf8% "widget"))]]))
            ],
      writerPresent c (utf8% "widgets.v1.WidgetService/CreateWidget") == true,
      writerOperation c (utf8% "widgets.v1.WidgetService/CreateWidget") == some 0,
      writerBody c (utf8% "widgets.v1.WidgetService/CreateWidget") == some (b (utf8% "widget")),
      writerUpsert c (utf8% "widgets.v1.WidgetService/CreateWidget") == some false,
      writerFields c (utf8% "widgets.v1.WidgetService/CreateWidget") == some [[fieldS (utf8% "name") true none, fieldS (utf8% "display_name") false none, fieldS (utf8% "owner") false (some (b (utf8% "widgets.setOwner")))]],
      writerPresent c (utf8% "widgets.v1.WidgetService/UpdateWidget") == true,
      writerOperation c (utf8% "widgets.v1.WidgetService/UpdateWidget") == some 1,
      writerBody c (utf8% "widgets.v1.WidgetService/UpdateWidget") == some (b (utf8% "widget")),
      writerUpsert c (utf8% "widgets.v1.WidgetService/UpdateWidget") == some true,
      writerFields c (utf8% "widgets.v1.WidgetService/UpdateWidget") == some [[fieldS (utf8% "name") true none, fieldS (utf8% "display_name") false none, fieldS (utf8% "owner") false (some (b (utf8% "widgets.setOwner")))]],
      writerPresent c (utf8% "widgets.v1.WidgetService/GetWidget") == false
    ]

theorem archetype_reduce :
    checks = .ok (.Ok [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]) := rfl

#print axioms archetype_reduce

end ArchetypeCoreCheck
