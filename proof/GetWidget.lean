import Generated
import Lean

/-!
The same inputs as tests/adopter. The elaborators embed octets, never
interpret a descriptor, grant, or request. The only operations in the call
sequence below are the generated Rust functions and case analysis on their
results. Check the entire pending state as well as the handler's outcome.
-/
open Aeneas.Bounded authz
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000

namespace GetWidget

open Lean Elab Term in
elab "getDescriptors" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/get.pb"
  unless file.size = 17855 do throwError "unexpected descriptor fixture size"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
macro "utf8% " text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])

def fds : Slice Std.U8 := ⟨getDescriptors, by decide +kernel⟩
def team : name.Name :=
  ⟨⟨[(utf8% "companies").bytes, (utf8% "A").bytes, (utf8% "teams").bytes,
    (utf8% "B").bytes], by decide⟩⟩
def child : name.Name :=
  ⟨⟨[(utf8% "companies").bytes, (utf8% "A").bytes, (utf8% "teams").bytes,
    (utf8% "B").bytes, (utf8% "widgets").bytes, (utf8% "w1").bytes], by decide⟩⟩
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

-- Preserve every failure variant rather than mapping a Rust refusal to a
-- translator failure or assuming any intermediate step succeeded.
inductive Trace where
  | invalidDescriptor (error : descriptor.RegistrationError)
  | invalidPolicy (error : policy.expand.PolicyError)
  | refused (status : server.Status)
  | complete (proceed : server.Proceed)
  | read (proceed : server.Proceed) (result : core.result.Result server.Outcome server.Status)

def execution : Result Trace := do
  match ← descriptor.register.Catalog.interpret fds (utf8% "widgets.v1.WidgetService") with
  | .Err e => return .invalidDescriptor e
  | .Ok catalog =>
    match ← server.Server.new catalog grants with
    | .Err e => return .invalidPolicy e
    | .Ok service =>
      let caller ← server.Caller.new (utf8% "alice") (utf8% "alice/session-1")
      let call ← request.Call.protobuf (utf8% "widgets.v1.WidgetService/GetWidget")
        (utf8% "\x0a\x1ecompanies/A/teams/B/widgets/w1").bytes
      match ← server.Server.authorize service caller call (utf8% "r42") with
      | .Err status => return .refused status
      | .Ok gate =>
        match ← server.Proceed.begin gate with
        | .Complete _ => return .complete gate
        | .Read read =>
          let facts ← policy.Facts.unknown
          let observation : server.Observation := ⟨child, (utf8% "r42").bytes, .Member facts⟩
          return .read gate (← server.Read.finish read observation)

def permission : name.Text := (utf8% "widgets.get").bytes
def rule : policy.Rule :=
  ⟨team, ⟨[permission], by decide⟩, .Permit, none, false, false, false, ⟨0, by decide⟩⟩
def denial : server.Status :=
  ⟨.PermissionDenied,
   (utf8% "Permission 'widgets.get' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist).").bytes,
   (utf8% "PERMISSION_DENIED").bytes, (utf8% "widgets.example").bytes, permission,
   (utf8% "companies/A/teams/B/widgets/w1").bytes⟩
def gate : server.Proceed :=
  ⟨⟨[], by decide⟩, .Read ⟨child, (utf8% "r42").bytes, (utf8% "alice/session-1").bytes,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[rule], by decide⟩, .FailClosed, denial, true,
    .Read, false, false, false, ⟨[], by decide⟩⟩⟩

theorem from_wire :
    execution = .ok (.read gate (.Ok ⟨⟨[.Read child], by decide⟩, ⟨[], by decide⟩⟩)) := rfl

#print axioms from_wire
#reduce execution
end GetWidget
