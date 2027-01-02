import Suite.Catalog

/-! Two fields, two rows. The first absence is visible through List, but
    cannot answer the second requirement. A failure there hides absence.
    The inputs to registration are the independent suite.proto constructor
    values checked separately by SuiteCatalogCheck. -/
open Aeneas.Bounded authz server.flow server.verdict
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
  ⟨root,⟨[t%"widgets.list"],by decide⟩,.Permit,none,false,false,false,⟨0,by decide⟩⟩
def rowRule (source : Std.Usize) : policy.Rule :=
  ⟨root,⟨[inspect,compareKey],by decide⟩,.Permit,some predicateName,false,false,false,source⟩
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
def plan : request.Plan := {
  operation := ⟨[⟨Suite.inspectKey,.Resource t%"widget.name",inspect,left.path,false,false,.Concrete left,none⟩,
      ⟨Suite.compareKey,.Resource t%"other",compareKey,right.path,false,false,.Concrete right,none⟩],by decide⟩
  items := ⟨[],by decide⟩, chosen_id := t%"", writes := ⟨[],by decide⟩, batch_mask := none, blank := none, target := none, hidden := false, parent := none
  «partial» := false, allow_missing := false, validate_only := false, invalid := false }
def demand (n : name.Name) : server.point.Demand :=
  ⟨n,⟨[predicateName],by decide⟩,⟨[],by decide⟩⟩
/-! §4.3 explains a refusal by the first of three groups: a requirement on the addressed field that keeps an
    absence undisclosed, a requirement on another field, then one that the matched row fails. -/
def undisclosed : Std.U8 := ⟨0,by decide⟩
def independent : Std.U8 := ⟨1,by decide⟩
def matched : Std.U8 := ⟨2,by decide⟩
def undecided : Verdict := { spares := false, refused := false, absent := false, concealed := false, first := none }
def cause (group : Std.U8) (order : Std.Usize) (denial : server.Status) : Option Cause := some ⟨group,order,denial⟩
/-- What is left to do, with nothing asked of a row. -/
def job (work : server.Obligation) (denial : server.Status) (release : Release := .CheckOnly) : Task :=
  { work, denial, needs := ⟨[],by decide⟩, release, reads := ⟨[],by decide⟩ }
/-- The row has to be there, whatever else is asked of it. -/
def present (denial : server.Status) : Need :=
  { key := Str.ofBytes [], denial, item := none, group := ⟨3,by decide⟩, order := ⟨0,by decide⟩, disclose := false,
    addressed := true, role := .Subject }
/-- What the call acts on has to exist. -/
def task (n : name.Name) (diagnostic : server.Status) (key : Str) (visible : Bool)
    (order : Std.Usize) (addressed : Bool) : Task :=
  { job (.Read (demand n)) diagnostic with
    needs := ⟨{ key, denial := diagnostic, item := none, group := if addressed then matched else independent, order,
                disclose := visible, addressed, role := .Known } :: if addressed then [present diagnostic] else [],
      by cases addressed <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons, List.length_nil] <;> decide⟩ }
/-- Without a List permission the caller may not learn that the addressed row is absent, which is known at once. -/
def requestRows (rules : Slice policy.Rule) (visible : Bool) : Pending := {
  revision, subject, domain := service, alerts := ⟨[],by decide⟩, rules, predicates := ⟨[predicateName],by decide⟩
  errors := .FailClosed, plan := some plan
  tasks := ⟨[task left denyLeft inspect visible ⟨0,by decide⟩ true,
      task right denyRight compareKey visible ⟨1,by decide⟩ false],by change 2 < UScalarTy.Usize.size; decide⟩
  cursor := ⟨0,by decide⟩, effects := ⟨[.Read left],by decide⟩, statuses := ⟨[],by decide⟩
  verdict := { undecided with first := if visible then none else cause undisclosed ⟨0,by decide⟩ denyLeft }
  verdicts := ⟨[],by decide⟩, batch_denial := none, outer := ⟨0,by decide⟩, refuse_after := none
  missing := false, «partial» := false, unbound := false, op_hides_missing := false, hides_missing := false, all_failed := t%"", invalid := false, allow_missing := false, kind := .Read
  parents := none, selected := ⟨[],by decide⟩, «open» := ⟨0,by decide⟩, batch := none }
def pointRead (rules : Slice policy.Rule) : server.point.PointRead :=
  ⟨demand left,denyLeft,revision,subject,rules,.FailClosed⟩
def first := requestRows supplemented true
def second : Pending := { first with cursor := ⟨1,by decide⟩ }
def afterMiss : Pending := { second with missing := true, verdict := { undecided with absent := true } }
def denied : Verdict := { undecided with refused := true, first := cause matched ⟨0,by decide⟩ denyLeft }
/-- The addressed row refuses the caller. The other field still decides which denial is told. -/
def afterDenial : Pending := { second with verdict := denied }
def alert : policy.Alert := ⟨t%"widgets.get",left,.PrivateRule⟩
kernel_reduction pending_alerts : Pending.impl.alerts {first with alerts := ⟨[alert],by decide⟩} = .ok ⟨[alert],by decide⟩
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
    ← Pending.resume first (.Policy predicateName revision .Allowed),
    ← Pending.resume first (row left true),
    ← Pending.resume second (row right true),
    ← Pending.resume first (row left false),
    ← Pending.resume afterDenial (row right true),
    ← Pending.resume afterDenial (row right false),
    ← Pending.resume afterDenial (.Row ⟨right,revision,.Absent⟩)]

kernel_reduction resumes : observations = .ok [
  .Ok (.Pending afterMiss),.Err denyLeft,.Err denyRight,.Err late,.Err fault,.Err fault,.Err fault,
  .Ok (.Pending second),.Ok ready,
  .Ok (.Pending afterDenial),.Err denyLeft,.Err denyRight,.Err denyRight]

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
    ⟨[job (.Read ⟨left,⟨[],by decide⟩,⟨[],by decide⟩⟩) denyLeft],by decide⟩ }
def target : name.Name :=
  ⟨t%"companies/A/teams/C",⟨[t%"companies",t%"A",t%"teams",t%"C"],by decide⟩⟩
def moving : Pending :=
  { missingDelete with allow_missing := false, tasks :=
    ⟨[job (.Destination target t%"w2" Suite.widgets none) denyRight .Relocate],by decide⟩ }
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
    «partial» := true, all_failed := t%"None of the requests succeeded.", statuses := ⟨[some denyLeft,none],by decide⟩,
    effects := ⟨[.Read left,.Read right],by decide⟩,
    verdicts := ⟨[denied,undecided],by decide⟩,
    tasks := ⟨[job .PartialBatch denyLeft],by decide⟩ }
def failed : server.Status :=
  ⟨.AllFailed t%"None of the requests succeeded." ⟨[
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
-- Request 0 failed, so request 1 owns the only effect. There is no request 2.
def survivors : Ready := ⟨⟨[.Read right],by decide⟩,⟨[(⟨0,by decide⟩,denyLeft)],by decide⟩,⟨[],by decide⟩,some plan,⟨[],by decide⟩⟩
def byRequest : Result (List (Option server.Effect)) := do
  return [← Ready.effect_of survivors ⟨0,by decide⟩,← Ready.effect_of survivors ⟨1,by decide⟩,← Ready.effect_of survivors ⟨2,by decide⟩]
kernel_reduction effect_of_request : byRequest = .ok [none,some (.Read right),none]
def details := server.Status.failed_requests failed
kernel_reduction retain_indices : details = .ok ⟨[(⟨0,by decide⟩,denyLeft),(⟨1,by decide⟩,late)],by decide⟩

def policyPending : Pending :=
  { first with
    effects := ⟨[.NoChange],by decide⟩,
    tasks := ⟨[job (.HandlerPolicy predicateName) denyLeft],by decide⟩ }
def policyOutcomes : Result (List Answer) := do
  return [
    ← Pending.resume policyPending (.Policy predicateName t%"r0" .Allowed),
    ← Pending.resume policyPending (.Policy predicateName revision (.Denied none none)),
    ← Pending.resume policyPending (.Policy predicateName revision (.Denied (some denyLeft) (some ⟨left.path⟩))),
    ← Pending.resume policyPending (.Policy predicateName revision (.Denied (some late) none)),
    ← Pending.resume policyPending (.Policy predicateName revision .Allowed)]
/-- A policy that names no permission and nothing that the caller sent is refused in the general words. -/
def unnamed : server.Status :=
  ⟨.Single (.Denied t%"Permission denied (or the resource might not exist)." t%"" t%""),service,⟨[],by decide⟩⟩
kernel_reduction policy_evidence : policyOutcomes = .ok [
  .Err fault,.Err unnamed,.Err denyLeft,.Err fault,outcome .NoChange plan]

/-! What a handler reads from a pending call before it fetches anything. -/
def asks (work : server.Obligation) (rules : Slice policy.Rule) : Pending :=
  { first with rules := rules, tasks := ⟨[job work denyLeft],by change 1 < UScalarTy.Usize.size; decide⟩ }
def faultyRule : policy.Rule := { rowRule ⟨4,by decide⟩ with may_error := true }
def faulty : Slice policy.Rule := ⟨[faultyRule],by decide⟩
def teamB : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def resolving := asks (.Resolve inspect Suite.widget) supplemented
def fallible := asks (.Resolve inspect Suite.widget) faulty
def listed := asks (.Resolve t%"widgets.list" Suite.widget) supplemented
def filtering : Pending := { asks (.FilterItems inspect Suite.widgets) supplemented with parents := some ⟨[teamB],by decide⟩ }
def ended : Pending := { first with cursor := ⟨2,by decide⟩ }
def bare (n : name.Name) : server.point.Demand := ⟨n,⟨[],by decide⟩,⟨[],by decide⟩⟩
def oneName : Slice Str := ⟨[predicateName],by decide⟩
def noNames : Slice Str := ⟨[],by decide⟩

def demands : Result (List (Option server.point.Demand)) := do
  return [
    ← Pending.demand_for first left,← Pending.demand_for first right,← Pending.demand_for ended left,
    ← Pending.demand_for resolving right,← Pending.demand_for resolving teamB,← Pending.demand_for fallible left,
    ← Pending.demand_for listed left,
    ← Pending.demand_for filtering left,← Pending.demand_for filtering right,← Pending.demand_for filtering teamB,
    ← Pending.demand_for moving right,← Pending.demand_for moving left,
    ← Pending.demand_for partialBatch left,← Pending.demand_for policyPending left]
-- Facts are named only for a row that could be the one, and only where the policy still depends on them.
kernel_reduction asked : demands = .ok [
  some (demand left),none,none,
  some (demand right),none,some ⟨left,oneName,⟨[⟨subject,revision,left,faultyRule⟩],by decide⟩⟩,
  some (bare left),
  some (demand left),some (bare right),none,
  some (bare right),none,
  none,none]

def names : Result (List (Slice Str)) := do
  return [← Pending.impl.predicates first,← Pending.impl.predicates ended,← Pending.impl.predicates resolving,
    ← Pending.impl.predicates listed,← Pending.impl.predicates filtering,← Pending.impl.predicates moving,
    ← Pending.impl.predicates partialBatch]
kernel_reduction named : names = .ok [oneName,noNames,oneName,noNames,oneName,noNames,noNames]

structure Views where
  obligation : server.Obligation
  revision : Str
  subject : Str
  plan : Option request.Plan
  parents : Option (Slice name.Name)
  failures : Option (Slice (Option server.Status))
  noFailures : Option (Slice (Option server.Status))
  denied : server.Status
  unavailable : server.Status
  effects : Slice server.Effect
  failed : Slice (Std.Usize × server.Status)
  readyPlan : Option request.Plan
  selected : Slice name.Name
  parent : Option name.Name
  noParent : Option name.Name
  demanded : server.point.Demand
  demandedAt : name.Name
  demandedNames : Slice Str
  demandedGrants : Slice policy.Evaluation
  demandRevision : Str
def settled : Ready :=
  ⟨⟨[.List teamB],by decide⟩,⟨[(⟨1,by decide⟩,denyRight)],by decide⟩,⟨[],by decide⟩,some plan,⟨[teamB],by decide⟩⟩
def views : Result Views := do
  let read := pointRead supplemented
  let demanded ← server.point.PointRead.impl.demand read
  return {
    obligation := ← Pending.obligation first
    revision := ← Pending.impl.revision first
    subject := ← Pending.subject_context first
    plan := ← Pending.impl.plan first
    parents := ← Pending.selected_parents filtering
    failures := ← Pending.batch_failures partialBatch
    noFailures := ← Pending.batch_failures first
    denied := ← Pending.deny second
    unavailable := ← Pending.unavailable first
    effects := ← Ready.impl.effects settled
    failed := ← Ready.failed_requests settled
    readyPlan := ← Ready.impl.plan settled
    selected := ← Ready.impl.selected settled
    parent := ← Ready.list_parent settled
    noParent := ← Ready.list_parent { settled with effects := ⟨[.Read left],by decide⟩ }
    demanded := demanded
    demandedAt := ← server.point.Demand.impl.target demanded
    demandedNames := ← server.point.Demand.impl.predicates demanded
    demandedGrants := ← server.point.Demand.impl.evaluations demanded
    demandRevision := ← server.point.PointRead.impl.revision read }
kernel_reduction viewed : views = .ok {
  obligation := .Read (demand left), revision, subject, plan := some plan
  parents := some ⟨[teamB],by decide⟩
  failures := some ⟨[some denyLeft,none],by decide⟩, noFailures := none
  denied := denyRight, unavailable := ⟨.Single .Unavailable,service,⟨[],by decide⟩⟩
  effects := ⟨[.List teamB],by decide⟩, failed := ⟨[(⟨1,by decide⟩,denyRight)],by decide⟩
  readyPlan := some plan, selected := ⟨[teamB],by decide⟩, parent := some teamB, noParent := none
  demanded := demand left, demandedAt := left, demandedNames := oneName, demandedGrants := ⟨[],by decide⟩
  demandRevision := revision }

/-! A parent alias that resolved to nothing. A caller who may search every candidate parent has the
    permission, so the item filter does not hide that the parent is absent (AIP-193). -/
def gone : name.Name := ⟨t%"companies/A/teams/gone",⟨[t%"companies",t%"A",t%"teams",t%"gone"],by decide⟩⟩
def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def searching (scope : name.Name) (effect : policy.Effect) : policy.document.Assignment :=
  ⟨.Subject t%"alice",⟨scope,.Selectors ⟨[selector t%"search"],by decide⟩,effect,.Unrestricted,none,false,false⟩⟩
def searchPolicy (grants : Slice policy.document.Assignment) : policy.document.Policy := ⟨⟨[],by decide⟩,grants,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
inductive Search where
  | invalid (error : policy.expand.PolicyError)
  | refused (reason : server.Status)
  | answer (result : Answer)
def searchGone (grants : Slice policy.document.Assignment) : Result Search := do
  match ← store.Store.new Suite.expected (searchPolicy grants) .Declarations with
  | .Err e => return .invalid e
  | .Ok store =>
  match ← server.Server.register store handlers .FailClosed with
  | .Err e => return .invalid e
  | .Ok srv =>
  match ← server.Caller.new ⟨t%"alice",subject⟩ with
  | .Err e => return .invalid e
  | .Ok alice =>
  match ← server.Server.pin srv alice revision with
  | .Err e => return .refused e
  | .Ok pin =>
  let req ← request.Call.protobuf t%"suite.v1.WidgetService/SearchWidgets" b%"\x0a\x16companies/A/teams/gone"
  return .answer (← server.point.Pin.authorize_with_aliases pin req ⟨[.Missing gone],by change 1 < UScalarTy.Usize.size; decide⟩)
def searches : Result (List Search) := do
  return [← searchGone ⟨[searching company .Permit],by decide⟩,← searchGone ⟨[searching teamB .Permit],by decide⟩,
    ← searchGone ⟨[],by decide⟩,← searchGone ⟨[searching company .Permit,searching company .Forbid],by decide⟩]
def hiddenParent : Search := .answer (.Err ⟨.Single (.Denied
  t%"Permission 'widgets.search' denied on resource 'companies/A/teams/gone' (or it might not exist)."
  t%"widgets.search" gone.path),service,⟨[],by decide⟩⟩)
kernel_reduction missing_parent : searches = .ok [.answer (.Err late),hiddenParent,hiddenParent,hiddenParent]

#print axioms with_list
#print axioms without_list
#print axioms resumes
#print axioms policy_evidence
#print axioms not_ready
#print axioms point_finish
#print axioms commit
#print axioms failures
#print axioms retain_indices
#print axioms asked
#print axioms named
#print axioms viewed
#print axioms missing_parent
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``supplement, ``replace, ``observations, ``policyOutcomes, ``pointResults, ``refused,
    ``transactions, ``batches, ``details, ``demands, ``names, ``views, ``searches])
#reduce (implicits := true) supplement
#reduce (implicits := true) replace
#reduce (implicits := true) observations
#reduce (implicits := true) policyOutcomes
#reduce (implicits := true) pointResults
#reduce (implicits := true) refused
#reduce (implicits := true) transactions
#reduce (implicits := true) batches
#reduce (implicits := true) details
#reduce (implicits := true) demands
#reduce (implicits := true) names
#reduce (implicits := true) views
#reduce (implicits := true) searches
end ServerFlow
