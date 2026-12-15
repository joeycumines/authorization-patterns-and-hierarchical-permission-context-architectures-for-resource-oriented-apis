import Generated
import Lean

/-!
The imported descriptor sets differ only in the ListWidgets declaration.
Exercise the build-time review and the resulting List on the same role.
The elaborators below embed raw inputs, not interpretations.
-/
open Aeneas.Bounded authz
set_option maxRecDepth 200000
set_option maxHeartbeats 300000000
namespace ListWidgets

open Lean Elab Term in
elab "bundle% " path:str len:num : term => do
  let file ← IO.FS.readBinFile path.getString
  unless file.size = len.getNat do throwError "unexpected descriptor fixture size"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
macro "utf8% " text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])

def first : Slice Std.U8 :=
  ⟨bundle% "../tests/fixtures/get.pb" 17855, by decide +kernel⟩
def second : Slice Std.U8 :=
  ⟨bundle% "../tests/fixtures/widgets.pb" 17950, by decide +kernel⟩
def service := utf8% "widgets.v1.WidgetService"
def team : name.Name :=
  ⟨⟨[(utf8% "companies").bytes, (utf8% "A").bytes, (utf8% "teams").bytes,
    (utf8% "B").bytes], by decide⟩⟩
def viewer : store.Role :=
  ⟨(utf8% "viewer").bytes,
    ⟨[⟨.Exact (utf8% "widgets.example/Widget").bytes, .Class .Read⟩], by decide⟩⟩
def assignment : store.Assignment :=
  ⟨.Subject (utf8% "alice").bytes,
    ⟨team, .Roles ⟨[(utf8% "viewer").bytes], by decide⟩,
      .Permit, .Unrestricted, none, false, false, false⟩⟩
def grants : store.Policy :=
  ⟨⟨[viewer], by decide⟩, ⟨[assignment], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

inductive Release where
  | invalidBefore (e : descriptor.RegistrationError)
  | invalidAfter (e : descriptor.RegistrationError)
  | invalidPolicy (diff : policy.evolution.CapabilityDiff) (e : policy.expand.PolicyError)
  | deployed (diff : policy.evolution.CapabilityDiff) (call : core.result.Result server.Proceed server.Status)

def upgrade : Result Release := do
  match ← descriptor.register.Catalog.interpret first service with
  | .Err e => return .invalidBefore e
  | .Ok before =>
    match ← descriptor.register.Catalog.interpret second service with
    | .Err e => return .invalidAfter e
    | .Ok after =>
      let report ← policy.evolution.Catalog.capability_diff after before grants.roles
      match ← server.Server.new after grants with
      | .Err e => return .invalidPolicy report e
      | .Ok api =>
        let caller ← server.Caller.new (utf8% "alice") (utf8% "alice/session-1")
        let call ← request.Call.protobuf (utf8% "widgets.v1.WidgetService/ListWidgets")
          (utf8% "\x0a\x13companies/A/teams/B").bytes
        return .deployed report (← server.Server.authorize api caller call (utf8% "r43"))

def change : policy.evolution.RoleChange :=
  ⟨(utf8% "viewer").bytes, ⟨[(utf8% "widgets.list").bytes], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩⟩

theorem one_annotation :
    upgrade = .ok (.deployed ⟨⟨[change], by decide⟩, ⟨[], by decide⟩⟩
      (.Ok ⟨⟨[], by decide⟩, .Complete ⟨⟨[.List team], by decide⟩, ⟨[], by decide⟩⟩⟩)) := rfl

#print axioms one_annotation
#reduce upgrade
end ListWidgets
