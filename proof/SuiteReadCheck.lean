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
def catalog := descriptor.register.Catalog.interpret fds (t% "suite.v1.WidgetService")

def team : name.Name :=
  ⟨t%"companies/A/teams/B", ⟨[t%"companies", t%"A", t%"teams",
    t%"B"], by decide⟩⟩
def child : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1", ⟨[t%"companies", t%"A", t%"teams",
    t%"B", t%"widgets", t%"w1"], by decide⟩⟩
def reader : policy.document.Role :=
  ⟨t%"reader",
    ⟨[⟨.Exact t%"widgets.example/Widget", .Operation t%"get"⟩], by decide⟩⟩
def assignment : policy.document.Assignment :=
  ⟨.Subject t%"alice",
    ⟨team, .Roles ⟨[t%"reader"], by decide⟩,
      .Permit, .Unrestricted, none, false, false⟩⟩
def grants : policy.document.Policy :=
  ⟨⟨[reader], by decide⟩, ⟨[assignment], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

-- Preserve every failure variant rather than mapping a Rust refusal to a
-- translator failure or assuming any intermediate step succeeded.
inductive Trace where
  | invalidDescriptor (error : descriptor.RegistrationError)
  | invalidPolicy (error : policy.expand.PolicyError)
  | refused (status : server.Status)
  | complete (step : server.flow.Step)
  | read (step : server.flow.Step) (result : core.result.Result server.flow.Step server.Status)

def handlers : server.Handlers :=
  ⟨⟨[],by decide⟩, ⟨[],by decide⟩, ⟨[t%"suite.v1.WidgetService/SearchWidgets"],by decide⟩,
    ⟨[],by decide⟩, ⟨[],by decide⟩, ⟨[],by decide⟩⟩

def execution : Result Trace := do
  match ← catalog with
  | .Err e => return .invalidDescriptor e
  | .Ok catalog =>
    match ← store.Store.new catalog grants .Direct with
    | .Err e => return .invalidPolicy e
    | .Ok store =>
      match ← server.Server.register store handlers .FailClosed with
      | .Err e => return .invalidPolicy e
      | .Ok service =>
        match ← server.Caller.new ⟨t%"alice", t%"alice/session-1"⟩ with
        | .Err e => return .invalidPolicy e
        | .Ok caller =>
          match ← server.Server.pin service caller (t%"r42") with
          | .Err status => return .refused status
          | .Ok pin =>
            let call ← request.Call.protobuf (t% "suite.v1.WidgetService/GetWidget")
              b%"\x0a\x1ecompanies/A/teams/B/widgets/w1"
            match ← server.point.Pin.authorize pin call with
            | .Err status => return .refused status
            | .Ok (.Ready ready) => return .complete (.Ready ready)
            | .Ok (.Pending work) =>
              let facts ← policy.Facts.unknown
              let observation : server.Observation := ⟨child, t%"r42", .Member facts⟩
              return .read (.Pending work) (← server.flow.Pending.resume work (.Row observation))

def permission : Str := t%"widgets.get"
def rule : policy.Rule :=
  ⟨team, ⟨[permission], by decide⟩, .Permit, none, false, false, false, ⟨0, by decide⟩⟩
def denial : server.Status :=
  ⟨.Single (.Denied
    t%"Permission 'widgets.get' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
    permission t%"companies/A/teams/B/widgets/w1"),
    t%"widgets.example", ⟨[], by decide⟩⟩
def check : request.Check :=
  ⟨⟨permission,t%"widgets.example/Widget",t%"get",.Read,false⟩, .Resource t%"name",
    permission,t%"companies/A/teams/B/widgets/w1",false,false,.Concrete child,none⟩
def plan : request.Plan :=
  ⟨⟨[check],by decide⟩,⟨[],by decide⟩,t%"",⟨[],by decide⟩,none,none,some (.Concrete child),
    false,none,false,false,false,false⟩
/-- The permit is unconditional, so the row only has to be there. -/
def task : server.flow.Task :=
  ⟨.Read ⟨child,⟨[],by decide⟩,⟨[],by decide⟩⟩, denial,
    ⟨[⟨t%"", denial, none, ⟨3,by decide⟩, ⟨0,by decide⟩, false, true, .Subject⟩], by change 1 < UScalarTy.Usize.size; decide⟩,
    .CheckOnly, ⟨[],by decide⟩⟩
def gate : server.flow.Step :=
  .Pending ⟨t%"r42", t%"alice/session-1", t%"widgets.example", ⟨[], by decide⟩,
    ⟨[rule], by decide⟩, ⟨[], by decide⟩, .FailClosed, some plan, ⟨[task], by decide⟩, ⟨0, by decide⟩,
    ⟨[.Read child], by decide⟩, ⟨[], by decide⟩, ⟨false,false,false,false,none⟩, ⟨[], by decide⟩, none, ⟨0,by decide⟩, none, false, false, false, false, false, t%"", false, false, .Read,
    none, ⟨[], by decide⟩, ⟨0, by decide⟩, none⟩

kernel_reduction from_wire :
    execution = .ok (.read gate (.Ok (.Ready ⟨⟨[.Read child], by decide⟩, ⟨[], by decide⟩,
      ⟨[], by decide⟩, some plan, ⟨[], by decide⟩⟩)))

#print axioms from_wire
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``execution, ``gate])
#reduce (implicits := true) execution
end Suite
