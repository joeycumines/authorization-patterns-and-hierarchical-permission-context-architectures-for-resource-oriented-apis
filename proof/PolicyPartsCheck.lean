import Suite.Catalog
import Suite.Etag

/-! §§3.3, 3.6. A policy written with the public builders, from a role and a grant to one
    signed-in caller. Her session carries a conditional forbid above anything she can see,
    so operators are alerted and she is not. The alert follows every answer for its reader,
    and no answer or projection names the hidden rule. -/
open Aeneas.Bounded authz
namespace PolicyPartsCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def team : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def widget : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩
def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,one t%"frozen"⟩
def seconds (n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩

/-! ## Building a grant -/

abbrev Built := core.result.Result policy.Grant policy.expand.PolicyError
structure Parts where
  grant : policy.Grant
  unnamed : Built
  scope : name.Name
  effect : policy.Effect
  selection : policy.Selection
  capped : policy.Grant
  role : policy.document.Role

def freeze : policy.Selection := .Selectors (one ⟨.Exact Suite.widgetType,.Operation t%"get"⟩)
def reads : policy.Ceiling := .Restricted (one ⟨.Exact Suite.widgetType,.Read⟩)

def write : Result Parts := do
  let get ← policy.Selector.operation Suite.widgetType t%"get"
  let start ← policy.Grant.forbid company (.Selectors (one get))
  match ← policy.Grant.when start t%"frozen" with
  | .Err _ => .fail .panic
  | .Ok held =>
  let grant ← policy.Grant.fallible held
  return {
    grant
    unnamed := ← policy.Grant.when start t%""
    scope := ← policy.Grant.impl.scope grant
    effect := ← policy.Grant.impl.effect grant
    selection := ← policy.Grant.impl.selection grant
    capped := ← policy.Grant.with_ceiling (← policy.Grant.impl.private (← policy.Grant.permit team freeze)) reads
    role := ← policy.document.Role.new t%"reader" (one (← policy.Selector.class Suite.widgetType .Read)) }

def frozen : policy.Grant := ⟨company,freeze,.Forbid,.Unrestricted,some t%"frozen",true,false⟩
def reader : policy.document.Role := ⟨t%"reader",one ⟨.Exact Suite.widgetType,.Class .Read⟩⟩
kernel_reduction builders : write = .ok {
  grant := frozen
  unnamed := .Err .InvalidPredicate
  scope := company
  effect := .Forbid
  selection := freeze
  capped := ⟨team,freeze,.Permit,reads,none,false,true⟩
  role := reader }

/-! ## One session under it -/

def document (role : policy.document.Role) : Result policy.document.Policy := do
  let start := { ← policy.document.Policy.new with roles := one role }
  policy.document.Policy.assign_subject start t%"alice" (← policy.Grant.permit team (.Roles (one t%"reader")))

/-- What a reply says to its caller, and what it says to operators. -/
structure Said where
  alerts : Slice policy.Alert
  outcome : server.point.Point
def heard (p : server.point.Point) : Result Said := do return ⟨← server.point.Point.alerts p,p⟩

structure Asked where
  scope : name.Name
  keys : Slice Str
  effect : policy.Effect
  predicate : Option Str
/-- An answer, borrowed from the output and taken out of it with what operators should see. -/
structure Queried where
  borrowed : context.Response
  taken : context.Response
  alerts : Slice policy.Alert
/-- How a call stands: it may proceed, it waits for one row, or it was refused. -/
inductive Stands where
  | ready
  | waiting (row : server.Obligation)
  | refused (status : server.Status)
structure Heard where
  alerts : Slice policy.Alert
  stands : Stands
structure Session where
  revision : Str
  alerts : Slice policy.Alert
  alert : Option (policy.AlertKind × Str × name.Name)
  asked : List Asked
  thawed : core.result.Result Said server.Status
  blocked : core.result.Result Said server.Status
  broken : core.result.Result Said server.Status
  get : Heard
  listing : Heard
  capped : Said
  queried : core.result.Result Queried server.QueryError
inductive Outcome where
  | bad (error : policy.expand.PolicyError)
  | refused (status : server.Status)
  | waited (point : server.point.Point)
  | done (session : Session)

/-- Report the rule's own run and the predicate, then ask again. -/
def finish (read : server.point.PointRead) (rule : policy.Evaluation) (ran : policy.Fault) (isFrozen : Bool) :
    Result (core.result.Result Said server.Status) := do
  let facts ← policy.Facts.evaluation_result (← policy.Facts.predicate_result (← policy.Facts.unknown) t%"frozen" isFrozen) rule ran
  match ← server.point.PointRead.finish read ⟨widget,t%"r1",.Member facts⟩ with
  | .Err s => return .Err s
  | .Ok p => return .Ok (← heard p)

def stand (r : core.result.Result server.flow.Step server.Status) : Result Heard := do
  match r with
  | .Err s => return ⟨← server.Status.impl.alerts s,.refused s⟩
  | .Ok s =>
    let alerts ← server.flow.Step.alerts s
    match s with
    | .Ready _ => return ⟨alerts,.ready⟩
    | .Pending p => return ⟨alerts,.waiting (← server.flow.Pending.obligation p)⟩

def only (alerts : Slice policy.Alert) : Result (Option (policy.AlertKind × Str × name.Name)) :=
  match alerts.val with
  | [a] => do return some (← policy.Alert.impl.kind a,← policy.Alert.impl.key a,← policy.Alert.impl.scope a)
  | _ => return none

def query (pin : server.Pin) : Result (core.result.Result Queried server.QueryError) := do
  match ← server.point.Pin.query_permission_contexts pin ⟨t%"widgets.example",one team,.GrantShaped,none⟩ ⟨⟨t%"t1",none⟩,seconds 2000,seconds 1500⟩ with
  | .Err e => return .Err e
  | .Ok out =>
    let (taken,alerts) ← server.QueryOutput.into_parts out
    return .Ok ⟨← server.QueryOutput.impl.response out,taken,alerts⟩

def session (mode : context.Projection) : Result Outcome := do
  let parts ← write
  match ← store.Store.new Suite.expected (← document parts.role) mode with
  | .Err e => return .bad e
  | .Ok store =>
  match ← server.Server.register store handlers .FailClosed with
  | .Err e => return .bad e
  | .Ok srv =>
  match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err e => return .bad e
  | .Ok start =>
  let alice ← server.Caller.with_grants start (.Supplement (one parts.grant))
  match ← server.Server.pin srv alice t%"r1" with
  | .Err s => return .refused s
  | .Ok pin =>
  match ← server.Server.pin srv (← server.Caller.with_ceiling alice (.Restricted nil)) t%"r1" with
  | .Err s => return .refused s
  | .Ok capped =>
  match ← server.point.Pin.check pin t%"widgets.get" (some widget) with
  | .NeedsFacts read =>
    match read.demand.evaluations.val with
    | rule :: _ =>
      let alerts ← server.point.Pin.alerts pin
      return .done {
        revision := ← server.point.Pin.revision pin
        alerts
        alert := ← only alerts
        asked := [⟨← policy.Evaluation.scope rule,← policy.Evaluation.keys rule,← policy.Evaluation.effect rule,← policy.Evaluation.predicate rule⟩]
        thawed := ← finish read rule .Succeeded false
        blocked := ← finish read rule .Succeeded true
        broken := ← finish read rule .Failed false
        get := ← stand (← server.point.Pin.authorize pin (← request.Call.protobuf t%"suite.v1.WidgetService/GetWidget" b%"\x0a\x1ecompanies/A/teams/B/widgets/w1"))
        listing := ← stand (← server.point.Pin.authorize pin (← request.Call.protobuf t%"suite.v1.WidgetService/ListWidgets" b%"\x0a\x13companies/A/teams/B"))
        capped := ← heard (← server.point.Pin.check capped t%"widgets.get" (some widget))
        queried := ← query pin }
    | [] => return .waited (.NeedsFacts read)
  | p => return .waited p

/-! ## What §§3.3 and 3.6 say of it -/

def alarm : Slice policy.Alert := one ⟨t%"widgets.get",company,.PrivateRule⟩
/-- A refusal names the permission and the widget, and says the same whether or not the widget exists (AIP-211). -/
def refusal : server.Status := ⟨.Single (.Denied
  t%"Permission 'widgets.get' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
  t%"widgets.get" widget.path),t%"widgets.example",alarm⟩
def allowed : Said := ⟨alarm,.Allowed alarm⟩
def denied : Said := ⟨alarm,.Denied refusal⟩
/-- Every read the role gives except the one the hidden rule may take away, and no hint that it is missing.
    `authz/v1` lists keys sorted. -/
def shown : context.Response := {
  stamp := ⟨t%"widgets.example",Suite.expectedTag,t%"alice/1",t%"t1",seconds 1500⟩
  profile := .GrantShaped
  discarded := ⟨0,by decide⟩
  key_sets := one ⟨⟨1,by decide⟩,⟨[t%"widgets.compare",t%"widgets.inspect",t%"widgets.list",t%"widgets.search"],by change 4 < UScalarTy.Usize.size; decide⟩⟩
  contexts := one ⟨team,one team,one ⟨.Resource team,⟨1,by decide⟩,.Allow,nil⟩,false⟩ }

/-- Her stored assignment is rule 0, so the session's grant is rule 1. -/
def hidden : policy.Rule :=
  ⟨company,one t%"widgets.get",.Forbid,some t%"frozen",true,false,one t%"widgets.get",⟨1,by decide⟩⟩

kernel_reduction restricted : session (.Indexed .GrantShaped none) = .ok (.done {
  revision := t%"r1"
  alerts := alarm
  alert := some (.PrivateRule,t%"widgets.get",company)
  asked := [⟨company,one t%"widgets.get",.Forbid,some t%"frozen"⟩]
  thawed := .Ok allowed
  blocked := .Ok denied
  broken := .Ok denied
  get := ⟨alarm,.waiting (.Read ⟨widget,one t%"frozen",one ⟨t%"alice/1",t%"r1",widget,hidden⟩⟩)⟩
  listing := ⟨alarm,.ready⟩
  capped := denied
  queried := .Ok ⟨shown,shown,alarm⟩ })

-- An additive store takes no forbid, even from a session. It still tells its operators why.
kernel_reduction additive : session .Direct = .ok (.refused ⟨.Single .ServerFault,t%"widgets.example",alarm⟩)

#print axioms builders
#print axioms restricted
#print axioms additive
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``write,``session])
#reduce (implicits := true) session (.Indexed .GrantShaped none)
#reduce (implicits := true) session .Direct
end PolicyPartsCheck
