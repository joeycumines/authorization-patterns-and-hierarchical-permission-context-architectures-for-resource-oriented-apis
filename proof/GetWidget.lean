import Suite

/-! The smallest adopter: one annotated Get method. From descriptor bytes to
    the row the handler must fetch, and from that row to the released read. -/
open Aeneas.Bounded authz
namespace GetWidget
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

open Lean Elab Term in
elab "bundle% " path:str : term => do
  let file ← IO.FS.readBinFile path.getString
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

def service := t%"widgets.v1.WidgetService"
def widgetType := t%"widgets.example/Widget"
def team : name.Name :=
  ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def viewer : policy.document.Role := ⟨t%"viewer",⟨[⟨.Exact widgetType,.Class .Read⟩],by decide⟩⟩
def grants : policy.document.Policy :=
  ⟨⟨[viewer],by decide⟩,⟨[⟨.Subject t%"alice",
      ⟨team,.Roles ⟨[t%"viewer"],by decide⟩,.Permit,.Unrestricted,none,false,false⟩⟩],by decide⟩,
    ⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
def fds : Slice Std.U8 := ⟨bundle% "../tests/fixtures/get.pb",by decide +kernel⟩
def child : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",
    ⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩

inductive Trace where
  | invalidDescriptor (error : descriptor.RegistrationError)
  | invalidPolicy (error : policy.expand.PolicyError)
  | refused (status : server.Status)
  | complete (step : server.flow.Step)
  | read (step : server.flow.Step) (result : core.result.Result server.flow.Step server.Status)

def execution : Result Trace := do
  match ← descriptor.register.Catalog.interpret fds service with
  | .Err e => return .invalidDescriptor e
  | .Ok catalog =>
    match ← server.Server.new catalog grants with
    | .Err e => return .invalidPolicy e
    | .Ok api =>
      match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
      | .Err e => return .invalidPolicy e
      | .Ok alice =>
        match ← server.Server.pin api alice t%"r42" with
        | .Err status => return .refused status
        | .Ok pin =>
          let call ← request.Call.protobuf t%"widgets.v1.WidgetService/GetWidget"
            b%"\x0a\x1ecompanies/A/teams/B/widgets/w1"
          match ← server.point.Pin.authorize pin call with
          | .Err status => return .refused status
          | .Ok (.Ready ready) => return .complete (.Ready ready)
          | .Ok (.Pending work) =>
            return .read (.Pending work)
              (← server.flow.Pending.resume work (.Row ⟨child,t%"r42",.Member (← policy.Facts.unknown)⟩))

def key := t%"widgets.get"
def rule : policy.Rule :=
  ⟨team,⟨[key],by decide⟩,.Permit,none,false,false,false,⟨0,by decide⟩⟩
def denial : server.Status :=
  ⟨.Single (.Denied
    t%"Permission 'widgets.get' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
    key child.path),t%"widgets.example",⟨[],by decide⟩⟩
def plan : request.Plan :=
  ⟨⟨[⟨⟨key,widgetType,t%"get",.Read,false⟩,.Resource t%"name",key,child.path,false,false,.Concrete child,none⟩],by decide⟩,
    ⟨[],by decide⟩,t%"",⟨[],by decide⟩,none,none,some (.Concrete child),false,none,false,false,false,false⟩
/-- The permit is unconditional, so the row only has to be there. -/
def task : server.flow.Task :=
  ⟨.Read ⟨child,⟨[],by decide⟩,⟨[],by decide⟩⟩,denial,
    ⟨[⟨t%"",denial,none,⟨3,by decide⟩,⟨0,by decide⟩,false,true,.Subject⟩],by change 1 < UScalarTy.Usize.size; decide⟩,.CheckOnly,⟨[],by decide⟩⟩
def pending : server.flow.Step :=
  .Pending ⟨t%"r42",t%"alice/1",t%"widgets.example",⟨[],by decide⟩,⟨[rule],by decide⟩,⟨[],by decide⟩,
    .FailClosed,some plan,⟨[task],by decide⟩,⟨0,by decide⟩,⟨[.Read child],by decide⟩,⟨[],by decide⟩,⟨false,false,false,false,none⟩,⟨[],by decide⟩,
    none,⟨0,by decide⟩,none,false,false,false,false,false,t%"",false,false,.Read,none,⟨[],by decide⟩,⟨0,by decide⟩,none⟩

kernel_reduction from_wire : execution = .ok (.read pending
  (.Ok (.Ready ⟨⟨[.Read child],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,some plan,⟨[],by decide⟩⟩)))
#print axioms from_wire
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``execution,``pending])
#reduce (implicits := true) execution
end GetWidget
