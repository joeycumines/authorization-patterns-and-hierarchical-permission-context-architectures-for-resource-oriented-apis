import Suite

/-! Crate-root example, from widgets.pb and both raw request encodings.
    No row version or host observation is available to this List. -/
open Aeneas.Bounded authz
namespace ListWidgets
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

open Lean Elab Term in
elab "widgetsDescriptors" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/widgets.pb"
  unless file.size = 17950 do throwError "unexpected widgets fixture size"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

abbrev Answer := core.result.Result server.flow.Step server.Status
inductive Deployment where
  | schema (error : descriptor.RegistrationError)
  | scope (error : name.NameError)
  | policyError (error : policy.expand.PolicyError)
  | calls (inside outside : Answer)

def rpc := t%"widgets.v1.WidgetService/ListWidgets"
def fds : Slice Std.U8 := ⟨widgetsDescriptors,by decide +kernel⟩
def execution : Result Deployment := do
  match ← descriptor.register.Catalog.interpret fds t%"widgets.v1.WidgetService" with
  | .Err e => return .schema e
  | .Ok catalog =>
    match ← name.Name.parse t%"companies/A" with
    | .Err e => return .scope e
    | .Ok company =>
      let read ← policy.Selector.class t%"widgets.example/Widget" .Read
      let grant ← policy.Grant.permit company (.Selectors ⟨[read],by change 1 < UScalarTy.Usize.size; decide⟩)
      let p ← policy.document.Policy.assign_subject (← policy.document.Policy.new) t%"alice" grant
      match ← server.Server.new catalog p with
      | .Err e => return .policyError e
      | .Ok service =>
        match ← server.Caller.new ⟨t%"alice", t%"alice/session-1"⟩ with
        | .Err e => return .policyError e
        | .Ok alice =>
          let inside ← request.Call.protobuf rpc b%"\x0a\x13companies/A/teams/B"
          let outside ← request.Call.proto_json rpc b%"{\"parent\":\"companies/Z/teams/B\"}"
          return .calls (← server.Server.authorize service alice inside)
            (← server.Server.authorize service alice outside)

def team : name.Name :=
  ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def check : request.Check :=
  ⟨⟨t%"widgets.list",t%"widgets.example/Widget",t%"list",.Read,false⟩,
    .Parent t%"parent",t%"widgets.list",t%"companies/A/teams/B",false,.Concrete team⟩
def plan : request.Plan :=
  ⟨⟨[check],by decide⟩,⟨[],by decide⟩,t%"",⟨[],by decide⟩,none,some (.Concrete team),
    none,false,false,false,false⟩
def expected : Deployment := .calls
  (.Ok (.Ready ⟨⟨[.List team],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,some plan,⟨[],by decide⟩⟩))
  (.Err ⟨.Single (.Denied
    t%"Permission 'widgets.list' denied on resource 'companies/Z/teams/B' (or it might not exist)."
    t%"widgets.list" t%"companies/Z/teams/B"), t%"widgets.example",⟨[],by decide⟩⟩)

kernel_reduction list : execution = .ok expected
#print axioms list
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``execution,``expected])
#reduce (implicits := true) execution
end ListWidgets
