import Suite

/-! Alice holds exactly widgets.get at team B. With no row predicates the
    key is settled, but the server must still ask for the row at r42. The
    host supplies a matching member. Only the read effect is permitted. -/
open Aeneas.Bounded authz
namespace Suite
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def fds : Slice Std.U8 := ⟨suiteDescriptors, by decide +kernel⟩
def catalog := descriptor.register.Catalog.interpret fds (utf8% "suite.v1.WidgetService")

def team : name.Name :=
  ⟨⟨[t%"companies", t%"A", t%"teams",
    t%"B"], by decide⟩⟩
def child : name.Name :=
  ⟨⟨[t%"companies", t%"A", t%"teams",
    t%"B", t%"widgets", t%"w1"], by decide⟩⟩
def reader : store.Role :=
  ⟨t%"reader",
    ⟨[⟨.Exact t%"widgets.example/Widget", .Operation t%"get"⟩], by decide⟩⟩
def assignment : store.Assignment :=
  ⟨.Subject t%"alice",
    ⟨team, .Roles ⟨[t%"reader"], by decide⟩,
      .Permit, .Unrestricted, none, false, false, false⟩⟩
def grants : store.Policy :=
  ⟨⟨[reader], by decide⟩, ⟨[assignment], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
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
  match ← catalog with
  | .Err e => return .invalidDescriptor e
  | .Ok catalog =>
    match ← server.Server.new catalog grants with
    | .Err e => return .invalidPolicy e
    | .Ok service =>
      let caller ← server.Caller.new (utf8% "alice") (utf8% "alice/session-1")
      let call ← request.Call.protobuf (utf8% "suite.v1.WidgetService/GetWidget")
        t%"\x0a\x1ecompanies/A/teams/B/widgets/w1"
      match ← server.Server.authorize service caller call (utf8% "r42") with
      | .Err status => return .refused status
      | .Ok gate =>
        match ← server.Proceed.begin gate with
        | .Complete _ => return .complete gate
        | .Read read =>
          let facts ← policy.Facts.unknown
          let observation : server.Observation := ⟨child, t%"r42", .Member facts⟩
          return .read gate (← server.Read.finish read observation)

def permission : name.Text := t%"widgets.get"
def rule : policy.Rule :=
  ⟨team, ⟨[permission], by decide⟩, .Permit, none, false, false, ⟨[], by decide⟩, ⟨0, by decide⟩⟩
def denial : server.Status :=
  ⟨.PermissionDenied,
   t%"Permission 'widgets.get' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist).",
   t%"PERMISSION_DENIED", t%"widgets.example", permission,
   t%"companies/A/teams/B/widgets/w1"⟩
def gate : server.Proceed :=
  ⟨⟨[], by decide⟩, .Read ⟨child, child, true, t%"r42", t%"alice/session-1",
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[rule], by decide⟩, .FailClosed, permission, denial, false, true,
    .Read, false, false, false, ⟨[], by decide⟩⟩⟩

kernel_reduction from_wire :
    execution = .ok (.read gate (.Ok ⟨⟨[.Read child], by decide⟩, ⟨[], by decide⟩⟩))

#print axioms from_wire
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``execution, ``gate])
#reduce execution
end Suite
