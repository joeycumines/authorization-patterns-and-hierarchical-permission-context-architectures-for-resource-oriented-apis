import Suite.Catalog

/-! Two fields, two rows. The first absence is visible through List, but
    cannot answer the second requirement. A failure there hides absence.
    The inputs to registration are the independent suite.proto constructor
    values checked separately by SuiteCatalogCheck. -/
open Aeneas.Bounded authz server.flow
namespace ServerFlow
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def root : name.Name := ⟨t%"",⟨[],by decide⟩⟩
def left : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",
    ⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩
def right : name.Name :=
  ⟨t%"companies/A/teams/C/widgets/w2",
    ⟨[t%"companies",t%"A",t%"teams",t%"C",t%"widgets",t%"w2"],by decide⟩⟩
def inspect := t%"widgets.inspect"
def compareKey := t%"widgets.compare"
def predicateName := t%"owner"
def service := t%"widgets.example"
def revision := t%"r1"
def subject := t%"alice/1"
def selector (op : Str) : policy.Selector := ⟨.Exact Suite.widgetType,.Operation op⟩
def listing : policy.Grant :=
  ⟨root,.Selectors ⟨[selector t%"list"],by decide⟩,.Permit,.Unrestricted,none,false,false⟩
def conditional : policy.Grant :=
  ⟨root,.Selectors ⟨[selector t%"inspect",selector t%"compare"],by decide⟩,
   .Permit,.Unrestricted,some predicateName,false,false⟩
def document : policy.document.Policy :=
  ⟨⟨[],by decide⟩,⟨[⟨.Subject t%"alice",listing⟩],by decide⟩,⟨[],by decide⟩,
    ⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
def handlers : server.Handlers :=
  ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[t%"suite.v1.WidgetService/SearchWidgets"],by decide⟩,
    ⟨[],by decide⟩,⟨[],by decide⟩,⟨[predicateName],by decide⟩⟩
def rpc := t%"suite.v1.WidgetService/InspectWidget"
def body := b%"\x12\x20\x0a\x1ecompanies/A/teams/B/widgets/w1\x1a\x1ecompanies/A/teams/C/widgets/w2"

abbrev Answer := core.result.Result Step server.Status
inductive Start where
  | invalid (error : policy.expand.PolicyError)
  | refused (reason : server.Status)
  | call (point : server.point.Point) (result : Answer)

def openCall (grants : server.ResolvedGrants) : Result Start := do
  match ← store.Store.new Suite.expected document .Declarations with
  | .Err e => return .invalid e
  | .Ok store =>
    match ← server.Server.register store handlers .FailClosed with
    | .Err e => return .invalid e
    | .Ok srv =>
      match ← server.Caller.new ⟨t%"alice",subject⟩ with
      | .Err e => return .invalid e
      | .Ok alice =>
        let mapped ← server.Caller.with_grants alice grants
        match ← server.Server.pin srv mapped revision with
        | .Err e => return .refused e
        | .Ok pin =>
          let point ← server.point.Pin.check pin inspect (some left)
          let req ← request.Call.protobuf rpc body
          return .call point (← server.point.Pin.authorize pin req)

def listRule : policy.Rule :=
  ⟨root,⟨[t%"widgets.list"],by decide⟩,.Permit,none,false,false,⟨[],by decide⟩,⟨0,by decide⟩⟩
def rowRule (source : Std.Usize) : policy.Rule :=
  ⟨root,⟨[inspect,compareKey],by decide⟩,.Permit,some predicateName,false,false,⟨[],by decide⟩,source⟩
def supplemented : Slice policy.Rule := ⟨[listRule,rowRule ⟨1,by decide⟩],by decide⟩
def replaced : Slice policy.Rule := ⟨[rowRule ⟨0,by decide⟩],by decide⟩
def denyLeft : server.Status :=
  ⟨.Single (.Denied
    t%"Permission 'widgets.inspect' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
    inspect t%"companies/A/teams/B/widgets/w1"),service,⟨[],by decide⟩⟩
def denyRight : server.Status :=
  ⟨.Single (.Denied
    t%"Permission 'widgets.compare' denied on resource 'companies/A/teams/C/widgets/w2' (or it might not exist)."
    compareKey t%"companies/A/teams/C/widgets/w2"),service,⟨[],by decide⟩⟩
def plan : request.Plan :=
  ⟨⟨[⟨Suite.inspectKey,.Resource t%"widget.name",inspect,left.path,false,.Concrete left⟩,
      ⟨Suite.compareKey,.Resource t%"other",compareKey,right.path,false,.Concrete right⟩],by decide⟩,
    ⟨[],by decide⟩,t%"",⟨[],by decide⟩,none,none,none,false,false,false,false⟩
def demand (n : name.Name) : server.point.Demand :=
  ⟨n,⟨[predicateName],by decide⟩,⟨[],by decide⟩⟩
def task (n : name.Name) (diagnostic : server.Status) (key : Str) (visible : Bool)
    (order : Std.Usize) (addressed : Bool) : Task :=
  ⟨.Read (demand n),diagnostic,⟨[⟨key,diagnostic,none,order,visible,addressed⟩],
    by change 1 < UScalarTy.Usize.size; decide⟩,false,.CheckOnly,⟨[],by decide⟩⟩
def requestRows (rules : Slice policy.Rule) (visible : Bool) : Pending :=
  ⟨revision,subject,service,⟨[],by decide⟩,rules,⟨[predicateName],by decide⟩,.FailClosed,some plan,
    ⟨[task left denyLeft inspect visible ⟨0,by decide⟩ true,
      task right denyRight compareKey visible ⟨1,by decide⟩ false],by change 2 < UScalarTy.Usize.size; decide⟩,
    ⟨0,by decide⟩,⟨[.Read left],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,none,⟨0,by decide⟩,none,false,false,false,false,.Read,
    none,⟨[],by decide⟩⟩
def pointRead (rules : Slice policy.Rule) : server.point.PointRead :=
  ⟨demand left,denyLeft,revision,subject,rules,.FailClosed⟩
def first := requestRows supplemented true
def second : Pending := { first with cursor := ⟨1,by decide⟩ }
def afterMiss : Pending := { second with missing := true }
def absent : Evidence := .Row ⟨left,revision,.Absent⟩
def facts (owner : Bool) : policy.Facts := ⟨⟨[(predicateName,owner)],by change 1 < UScalarTy.Usize.size; decide⟩,⟨[],by decide⟩⟩
def row (n : name.Name) (owner : Bool) : Evidence := .Row ⟨n,revision,.Member (facts owner)⟩
def late : server.Status := ⟨.Single .NotFound,service,⟨[],by decide⟩⟩
def fault : server.Status := ⟨.Single .ServerFault,service,⟨[],by decide⟩⟩
def ready : Step := .Ready ⟨⟨[.Read left],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,some plan,⟨[],by decide⟩⟩

def supplement := openCall (.Supplement ⟨[conditional],by decide⟩)
def replace := openCall (.Replace ⟨[conditional],by decide⟩)
kernel_reduction with_list : supplement =
  .ok (.call (.NeedsFacts (pointRead supplemented)) (.Ok (.Pending first)))
kernel_reduction without_list : replace =
  .ok (.call (.NeedsFacts (pointRead replaced)) (.Ok (.Pending (requestRows replaced false))))

def observations : Result (List Answer) := do
  return [
    ← Pending.resume first absent,
    ← Pending.resume (requestRows replaced false) absent,
    ← Pending.resume afterMiss (row right false),
    ← Pending.resume afterMiss (row right true),
    ← Pending.resume first (row right true),
    ← Pending.resume first (.Row ⟨left,t%"r2",.Member (facts true)⟩),
    ← Pending.resume first (.Policy predicateName revision true),
    ← Pending.resume first (row left true),
    ← Pending.resume second (row right true)]

kernel_reduction resumes : observations = .ok [
  .Ok (.Pending afterMiss),.Err denyLeft,.Err denyRight,.Err late,.Err fault,.Err fault,.Err fault,
  .Ok (.Pending second),.Ok ready]

def refused := Step.require_ready (.Pending first)
kernel_reduction not_ready : refused = .ok (.Err denyLeft)

def pointResults : Result (List (core.result.Result server.point.Point server.Status)) := do
  let p := pointRead supplemented
  return [
    ← server.point.PointRead.finish p ⟨left,revision,.Member (facts true)⟩,
    ← server.point.PointRead.finish p ⟨left,revision,.Absent⟩,
    ← server.point.PointRead.finish p ⟨left,revision,.Member (facts false)⟩,
    ← server.point.PointRead.finish p ⟨left,t%"r2",.Member (facts true)⟩]
kernel_reduction point_finish : pointResults = .ok [
  .Ok (.Allowed ⟨[],by decide⟩),.Ok (.Denied denyLeft),.Ok (.Denied denyLeft),.Err fault]

-- Isolate the final transaction checks too, with no reliance on an
-- intermediate result projected out of a successful trace.
def dryPlan : request.Plan := { plan with validate_only := true }
def dry : Pending := { second with plan := some dryPlan }
def invalid : Pending := { second with invalid := true }
def missingDelete : Pending :=
  { first with
    kind := .Delete, allow_missing := true,
    effects := ⟨[.Delete left],by decide⟩,
    tasks := ⟨[task left denyLeft inspect true ⟨0,by decide⟩ true],by decide⟩ }
def missingWrite : Pending :=
  { missingDelete with kind := .Write, effects := ⟨[.Write left],by decide⟩ }
def admittedWrite : Pending :=
  { missingWrite with tasks :=
    ⟨[⟨.Read ⟨left,⟨[],by decide⟩,⟨[],by decide⟩⟩,denyLeft,⟨[],by decide⟩,false,.CheckOnly,⟨[],by decide⟩⟩],by decide⟩ }
def target : name.Name :=
  ⟨t%"companies/A/teams/C",⟨[t%"companies",t%"A",t%"teams",t%"C"],by decide⟩⟩
def moving : Pending :=
  { missingDelete with allow_missing := false, tasks :=
    ⟨[⟨.Destination target t%"w2" Suite.widgets none,denyRight,⟨[],by decide⟩,false,.Relocate,⟨[],by decide⟩⟩],by decide⟩ }
def outcome (effect : server.Effect) (p : request.Plan) : Answer :=
  .Ok (.Ready ⟨⟨[effect],by change 1 < UScalarTy.Usize.size; decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,some p,⟨[],by decide⟩⟩)
def transactions : Result (List Answer) := do
  return [
    ← Pending.resume dry (row right true),
    ← Pending.resume invalid (row right false),
    ← Pending.resume invalid (row right true),
    ← Pending.resume missingDelete absent,
    ← Pending.resume missingWrite absent,
    ← Pending.resume admittedWrite absent,
    ← Pending.resume moving (.Destination ⟨right,revision,.Absent⟩),
    ← Pending.resume moving (.Destination ⟨right,revision,.Member (facts true)⟩)]
kernel_reduction commit : transactions = .ok [
  outcome .NoChange dryPlan,.Err denyRight,.Err ⟨.Single .InvalidArgument,service,⟨[],by decide⟩⟩,
  outcome .NoChange plan,.Err denyLeft,outcome (.Write left) plan,
  outcome (.Move left right) plan,.Err denyRight]

def partialBatch : Pending :=
  { first with
    «partial» := true, statuses := ⟨[some denyLeft,none],by decide⟩,
    effects := ⟨[.Read left,.Read right],by decide⟩,
    failed_at := ⟨[⟨0,by decide⟩,⟨18446744073709551615,by decide⟩],by decide⟩,
    tasks := ⟨[⟨.PartialBatch,denyLeft,⟨[],by decide⟩,false,.CheckOnly,⟨[],by decide⟩⟩],by decide⟩ }
def failed : server.Status :=
  ⟨.AllFailed ⟨[
    ⟨⟨0,by decide⟩,service,.Denied
      t%"Permission 'widgets.inspect' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
      inspect t%"companies/A/teams/B/widgets/w1"⟩,
    ⟨⟨1,by decide⟩,service,.NotFound⟩],by decide⟩,service,⟨[],by decide⟩⟩
def batches : Result (List Answer) := do
  return [
    ← Pending.resume partialBatch (.Batch revision ⟨[],by decide⟩),
    ← Pending.resume partialBatch (.Batch revision ⟨[(⟨1,by decide⟩,late)],by decide⟩),
    ← Pending.resume partialBatch (.Batch revision ⟨[(⟨0,by decide⟩,late)],by decide⟩)]
kernel_reduction failures : batches = .ok [
  .Ok (.Ready ⟨⟨[.Read right],by decide⟩,⟨[(⟨0,by decide⟩,denyLeft)],by decide⟩,
    ⟨[],by decide⟩,some plan,⟨[],by decide⟩⟩),.Err failed,.Err fault]
def details := server.Status.failed_requests failed
kernel_reduction retain_indices : details = .ok ⟨[(⟨0,by decide⟩,denyLeft),(⟨1,by decide⟩,late)],by decide⟩

def policyPending : Pending :=
  { first with
    effects := ⟨[.NoChange],by decide⟩,
    tasks := ⟨[⟨.HandlerPolicy predicateName,denyLeft,⟨[],by decide⟩,false,.CheckOnly,⟨[],by decide⟩⟩],by decide⟩ }
def policyOutcomes : Result (List Answer) := do
  return [
    ← Pending.resume policyPending (.Policy predicateName t%"r0" true),
    ← Pending.resume policyPending (.Policy predicateName revision false),
    ← Pending.resume policyPending (.Policy predicateName revision true)]
kernel_reduction policy_evidence : policyOutcomes = .ok [
  .Err fault,.Err denyLeft,outcome .NoChange plan]

#print axioms with_list
#print axioms without_list
#print axioms resumes
#print axioms policy_evidence
#print axioms not_ready
#print axioms point_finish
#print axioms commit
#print axioms failures
#print axioms retain_indices
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``supplement, ``replace, ``observations, ``policyOutcomes, ``pointResults, ``refused,
    ``transactions, ``batches, ``details])
#reduce (implicits := true) supplement
#reduce (implicits := true) replace
#reduce (implicits := true) observations
#reduce (implicits := true) policyOutcomes
#reduce (implicits := true) pointResults
#reduce (implicits := true) refused
#reduce (implicits := true) transactions
#reduce (implicits := true) batches
#reduce (implicits := true) details
end ServerFlow
