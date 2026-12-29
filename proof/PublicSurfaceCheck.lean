import Suite.Catalog
import Suite.Etag

/-! What the library lets a host read back: a decoded method, a bound request, a refusal,
    a server's own state, an offer's evidence, and the small value types. -/
open Aeneas.Bounded authz
namespace PublicSurfaceCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def two {α : Type} (x y : α) : Slice α := ⟨[x,y],by change 2 < UScalarTy.Usize.size; decide⟩
local macro "u(" n:num ")" : term => `((⟨$n,by decide⟩ : Std.Usize))
def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def team : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def widget : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩

/-! ## A decoded method -/

open descriptor in
structure Told where
  rpc : Str
  input : Str
  disposition : Disposition
  effect : MethodEffect
  streaming : Bool
  itemFilter : Option Permission
  requirements : List (Permission × Target × Slice domain.Pattern × Bool × Slice Str × Option Str)
  address : Option (Standard × Str × Binding)
  batch : Option (Str × Option Binding × Slice Str × PartialSuccess)

open descriptor in
def describe (rpc : Str) : Result (Option Told) := do
  match ← Catalog.method Suite.expected rpc with
  | none => return none
  | some m =>
  let requirements ← (← Method.impl.requirements m).val.mapM fun r => do
    let b ← Requirement.impl.binding r
    return (← Requirement.impl.permission r,← Binding.impl.target b,← Binding.impl.patterns b,
      ← Binding.is_per_item b,← Binding.impl.wildcard_variables b,← Requirement.impl.condition r)
  let address ← match ← Method.impl.address m with
    | none => pure none
    | some a => do pure (some (← Address.impl.operation a,← Address.impl.resource_type a,← Address.impl.binding a))
  let batch ← match ← Method.impl.batch m with
    | none => pure none
    | some b => do pure (some (← Batch.items_field b,← Batch.impl.parent b,← Batch.hoisted_fields b,← Batch.partial_success b))
  return some ⟨← Method.impl.rpc m,← Method.input_type m,← Method.impl.disposition m,← Method.impl.effect m,
    ← Method.is_server_streaming m,← Method.impl.item_filter m,requirements,address,batch⟩

def batchRpc := t%"suite.v1.WidgetService/BatchUpdateWidgets"
def itemParent : descriptor.Binding :=
  ⟨.ParentOf t%"requests[].widget.name",Suite.widgets,true,nil⟩
def batchTold : Told := {
  rpc := batchRpc
  input := t%"suite.v1.BatchUpdateWidgetsRequest"
  disposition := .Requirements
  effect := .Mutating
  streaming := false
  itemFilter := none
  requirements := [
    (Suite.updateKey,.Resource t%"requests[].widget.name",Suite.widgets,true,nil,none),
    (Suite.createKey,.ParentOf t%"requests[].widget.name",Suite.widgets,true,nil,some t%"requests[].allow_missing")]
  address := some (.BatchUpdate,Suite.widgetType,Suite.eachBody)
  batch := some (t%"requests",none,two t%"update_mask" t%"allow_missing",.Never) }
def searchTold : Told := {
  rpc := t%"suite.v1.WidgetService/SearchWidgets"
  input := t%"suite.v1.SearchWidgetsRequest"
  disposition := .Requirements
  effect := .ReadOnly
  streaming := false
  itemFilter := some Suite.getKey
  requirements := [(Suite.searchKey,.Parent t%"parent",Suite.parents,false,nil,none)]
  address := none
  batch := none }

kernel_reduction batch_method : describe batchRpc = .ok (some batchTold)
kernel_reduction search_method : describe t%"suite.v1.WidgetService/SearchWidgets" = .ok (some searchTold)
kernel_reduction no_method : describe t%"suite.v1.WidgetService/Nothing" = .ok none

/-- Every field a caller may write, by message, with the guard that protects it. -/
def fieldParts (f : descriptor.WriteField) :
    Result (Str × Option Std.Usize × Bool × Bool × Option Str × Option descriptor.Permission) := do
  return (← descriptor.WriteField.impl.name f,← descriptor.WriteField.impl.child f,← descriptor.WriteField.is_collection f,
    ← descriptor.WriteField.is_writable f,← descriptor.WriteField.impl.oneof f,← descriptor.WriteField.impl.guard f)
def writable (rpc : Str) : Result (List (List (Str × Option Std.Usize × Bool × Bool × Option Str × Option descriptor.Permission))) := do
  match ← descriptor.Catalog.method Suite.expected rpc with
  | none => return []
  | some m => (← descriptor.Method.writable_fields m).val.mapM fun message => message.val.mapM fieldParts

kernel_reduction update_fields : writable batchRpc = .ok [
  [(t%"name",none,false,false,none,none),
   (t%"display_name",none,false,true,none,some Suite.display),
   (t%"summary",none,false,true,none,some Suite.summary),
   (t%"slot",none,false,true,some t%"placement",none),
   (t%"owner",none,false,true,some t%"placement",some Suite.owner),
   (t%"items",some u(1),true,true,none,none),
   (t%"create_time",none,false,false,none,none),
   (t%"metadata",some u(2),false,true,none,none),
   (t%"policy",some u(3),false,true,none,none)],
  [(t%"owner",none,false,true,none,some Suite.itemOwner),(t%"label",none,false,true,none,some Suite.itemLabel)],
  [(t%"review_owner",none,false,true,none,some Suite.reviewer)],
  [(t%"reader",some u(4),false,true,some t%"access",none),(t%"writer",some u(5),false,true,some t%"access",none)],
  [(t%"owner",none,false,true,none,some Suite.readerOwner)],
  [(t%"label",none,false,true,none,none)]]
kernel_reduction read_fields : writable t%"suite.v1.WidgetService/GetWidget" = .ok []

structure Listed where
  service : Str
  resource : List (Str × Str × Slice (Slice domain.Atom))
  key : Option (Str × Str × Str × descriptor.AccessClass × Bool)
def listing : Result Listed := do
  let resources ← (← descriptor.Catalog.impl.resources Suite.expected).val.mapM fun r => do
    let atoms ← (← descriptor.Resource.impl.patterns r).val.mapM domain.Pattern.impl.atoms
    return (← descriptor.Resource.impl.resource_type r,← descriptor.Resource.impl.plural r,atoms)
  let key ← match ← descriptor.Catalog.key Suite.expected t%"widgets.setOwner" with
    | none => pure none
    | some k => do
      let p ← descriptor.Key.impl.permission k
      pure (some (← descriptor.Permission.impl.key p,← descriptor.Permission.impl.resource_type p,
        ← descriptor.Permission.impl.operation p,← descriptor.Permission.impl.class p,← descriptor.Permission.is_explicit_grant_only p))
  match resources with
  | [(type,plural,[atoms])] => return ⟨← descriptor.Catalog.service_symbol Suite.expected,[(type,plural,one atoms)],key⟩
  | _ => .fail .panic
def widgetAtoms : Slice domain.Atom := ⟨[.Literal t%"companies",.Id t%"company",.Literal t%"teams",.Id t%"team",
  .Literal t%"widgets",.Id t%"widget"],by change 6 < UScalarTy.Usize.size; decide⟩
kernel_reduction catalog_parts : listing = .ok ⟨t%"suite.v1.WidgetService",[(Suite.widgetType,t%"widgets",one widgetAtoms)],
  some (t%"widgets.setOwner",Suite.widgetType,t%"setOwner",.Admin,false)⟩

/-! ## A bound request

One item writes `display_name` under the batch's shared mask, has no mask of its own, and may create its widget, so it
needs the update and its guard on the widget, and create and the same guard on its team (§§4.3, 4.5). -/

abbrev CheckParts := descriptor.Permission × descriptor.Target × request.Address × Str × Str × Bool
def checkParts (c : request.Check) : Result CheckParts := do
  return (← request.Check.impl.permission c,← request.Check.impl.target c,← request.Check.impl.address c,
    ← request.Check.impl.supplied c,← request.Check.reported_key c,← request.Check.is_indirect c)
structure Write where
  item : Option Std.Usize
  body : Str
  populated : Option (Slice Str)
  masks : Slice (Slice Str)
  upsert : Bool
  replaces : Bool
  fields : Slice (Std.Usize × Std.Usize)
structure Bound where
  checks : List CheckParts
  target : Option request.Address
  count : Std.Usize
  first : Option (List CheckParts)
  past : Option (List CheckParts)
  firstTarget : Option request.Address
  pastTarget : Option request.Address
  writes : List Write
  batchMask : Option (Slice Str)
  validateOnly : Bool
  allowMissing : Bool
def parts : Option (Slice request.Check) → Result (Option (List CheckParts))
  | none => return none
  | some cs => do return some (← cs.val.mapM checkParts)
def bind (rpc : Str) (body : Slice Std.U8) : Result (Option (core.result.Result Bound wire.DecodeError)) := do
  match ← descriptor.Catalog.method Suite.expected rpc with
  | none => return none
  | some m =>
  match ← request.bind_with_aliases Suite.expected m (← request.Call.protobuf rpc body) (.Verified nil) with
  | .Err e => return some (.Err e)
  | .Ok p => return some (.Ok {
      checks := ← (← request.Plan.checks p).val.mapM checkParts
      target := ← request.Plan.impl.target p
      count := ← request.Plan.item_count p
      first := ← parts (← request.Plan.item_checks p u(0))
      past := ← parts (← request.Plan.item_checks p u(1))
      firstTarget := ← request.Plan.item_target p u(0)
      pastTarget := ← request.Plan.item_target p u(1)
      writes := ← (← request.Plan.impl.writes p).val.mapM fun w => do
        return ⟨← request.WriteSelection.impl.item w,← request.WriteSelection.impl.body w,← request.WriteSelection.impl.populated w,
          ← request.WriteSelection.impl.masks w,← request.WriteSelection.impl.upsert w,← request.WriteSelection.replaces w,
          ← request.WriteSelection.impl.fields w⟩
      batchMask := ← request.Plan.impl.batch_mask p
      validateOnly := ← request.Plan.impl.validate_only p
      allowMissing := ← request.Plan.impl.allow_missing p })

-- requests { widget { name display_name } } update_mask { paths: "display_name" } allow_missing: true
def shared := b%"\x0a\x27\x0a\x25\x0a\x1ecompanies/A/teams/B/widgets/w1\x12\x03New\x12\x0e\x0a\x0cdisplay_name\x18\x01"

def named := t%"companies/A/teams/B/widgets/w1"
def onWidget (p : descriptor.Permission) : CheckParts :=
  (p,.Resource t%"requests[].widget.name",.Concrete widget,named,p.key,false)
def onTeam (p : descriptor.Permission) : CheckParts :=
  (p,.ParentOf t%"requests[].widget.name",.Concrete team,named,p.key,false)
kernel_reduction shared_mask : bind batchRpc shared = .ok (some (.Ok {
  checks := []
  target := none
  count := u(1)
  first := some [onWidget Suite.updateKey,onTeam Suite.createKey,onWidget Suite.display,onTeam Suite.display]
  past := none
  firstTarget := some (.Concrete widget)
  pastTarget := none
  writes := [⟨some u(0),t%"requests[].widget",some (one t%"display_name"),nil,true,false,one (u(0),u(1))⟩]
  batchMask := some (one t%"display_name")
  validateOnly := false
  allowMissing := true }))

-- A singular read checks and targets one name, and a truncated body has no plan.
def getRpc := t%"suite.v1.WidgetService/GetWidget"
def getPlan : Bound :=
  ⟨[(Suite.getKey,.Resource t%"name",.Concrete widget,named,t%"widgets.get",false)],
    some (.Concrete widget),u(0),none,none,none,none,[],none,false,false⟩
kernel_reduction single_read : bind getRpc b%"\x0a\x1ecompanies/A/teams/B/widgets/w1" = .ok (some (.Ok getPlan))
kernel_reduction truncated : bind getRpc b%"\x0a\x1fcompanies/A/teams/B/widgets/w1" = .ok (some (.Err .Malformed))

/-! ## Refusals (§4.3, AIP-193) -/

structure Refused where
  code : server.Code
  message : Str
  reason : Str
  domain : Str
  permission : Str
  resource : Str
def told (s : server.Status) : Result Refused := do
  return ⟨← server.Status.code s,← server.Status.message s,← server.Status.reason s,← server.Status.impl.domain s,
    ← server.Status.permission s,← server.Status.resource s⟩
def api := t%"widgets.example"
def plain (r : server.Refusal) : server.Status := ⟨.Single r,api,nil⟩
def alarmed (s : server.Status) : server.Status := {s with alerts := one ⟨t%"widgets.get",company,.PrivateRule⟩}
def refusals : Result (List Refused × List (Std.Usize × Refused)) := do
  let onOne ← server.Status.denied_diagnostic api t%"widgets.get" named
  let onRoot ← server.Status.denied_diagnostic api t%"widgets.list" t%""
  let all ← server.Status.all_failed api t%"Every item failed." (⟨[none,some onOne,some (plain .NotFound)],by change 3 < UScalarTy.Usize.size; decide⟩)
  let singles ← [onOne,onRoot,← server.Status.invalid_argument api,← server.Status.not_found api,← server.Status.already_exists api,
    ← server.Status.unimplemented api,← server.Status.unavailable api,← server.Status.failed_precondition api,
    ← server.Status.aborted api,plain .ServerFault,all].mapM told
  let items ← (← server.Status.failed_requests all).val.mapM fun (i,s) => do return (i,← told s)
  return (singles,items ++ (← (← server.Status.failed_requests onOne).val.mapM fun (i,s) => do return (i,← told s)))
def oneDenied : Refused := ⟨.PermissionDenied,
  t%"Permission 'widgets.get' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist).",
  t%"PERMISSION_DENIED",api,t%"widgets.get",named⟩
def missing : Refused := ⟨.NotFound,t%"Resource not found.",t%"NOT_FOUND",api,t%"",t%""⟩
def everyFailed : Refused := ⟨.Aborted,t%"Every item failed.",t%"ABORTED",api,t%"",t%""⟩
def aborted : Refused := ⟨.Aborted,t%"Operation aborted.",t%"ABORTED",api,t%"",t%""⟩
kernel_reduction every_refusal : refusals = .ok ([oneDenied,
  ⟨.PermissionDenied,t%"Permission 'widgets.list' denied (or the resource might not exist).",t%"PERMISSION_DENIED",api,t%"widgets.list",t%""⟩,
  ⟨.InvalidArgument,t%"Invalid argument.",t%"INVALID_ARGUMENT",api,t%"",t%""⟩,
  missing,
  ⟨.AlreadyExists,t%"Resource already exists.",t%"ALREADY_EXISTS",api,t%"",t%""⟩,
  ⟨.Unimplemented,t%"Method not implemented.",t%"UNIMPLEMENTED",api,t%"",t%""⟩,
  ⟨.Unavailable,t%"Service unavailable.",t%"UNAVAILABLE",api,t%"",t%""⟩,
  ⟨.FailedPrecondition,t%"Failed precondition.",t%"FAILED_PRECONDITION",api,t%"",t%""⟩,
  aborted,
  ⟨.ServerFault,t%"Authorization unavailable.",t%"AUTHORIZATION_ERROR",api,t%"",t%""⟩,
  everyFailed],[(u(1),oneDenied),(u(2),missing)])

-- Two refusals are one answer to a caller unless some field she can see differs. Alerts never are.
def failures (at_ : Std.Usize) (r : server.Refusal) : server.Status := ⟨.AllFailed t%"Every item failed." (one ⟨at_,api,r⟩),api,nil⟩
def same (pairs : List (server.Status × server.Status)) : Result (List Bool) :=
  pairs.mapM fun (a,b) => server.Status.wire_eq a b
kernel_reduction seen_alike : same [
  (plain .NotFound,alarmed (plain .NotFound)),
  (plain .NotFound,plain .Aborted),
  (plain .NotFound,{plain .NotFound with domain := t%"other.example"}),
  (failures u(0) .NotFound,alarmed (failures u(0) .NotFound)),
  (failures u(0) .NotFound,failures u(1) .NotFound),
  (failures u(0) .NotFound,failures u(0) .Aborted),
  (failures u(0) .NotFound,⟨.AllFailed t%"Every item failed." nil,api,nil⟩),
  (failures u(0) .NotFound,⟨.AllFailed t%"No item succeeded." (one ⟨u(0),api,.NotFound⟩),api,nil⟩),
  (plain .Aborted,failures u(0) .NotFound),
  (failures u(0) .NotFound,plain .Aborted)] = .ok [true,false,false,true,false,false,false,false,false,false]

/-! ## A server's state across policy changes (§3.6) -/

structure State where
  service : Str
  tag : Str
  revision : Std.U64
  policy : policy.document.Policy
def look (s : server.Server) : Result State := do
  let kept ← server.Server.impl.store s
  return ⟨← descriptor.Catalog.service_symbol (← store.Store.impl.catalog kept),← server.Server.impl.descriptor_etag s,
    ← store.Store.impl.revision kept,← store.Store.impl.policy kept⟩
def empty : policy.document.Policy := ⟨nil,nil,nil,nil,nil,nil,nil⟩
def permit (when : Option Str) : policy.document.Policy := {empty with
  bindings := one ⟨.Subject t%"alice",⟨team,.Selectors (one ⟨.Exact Suite.widgetType,.Class .Read⟩),.Permit,.Unrestricted,when,false,false⟩⟩}
def bad : policy.document.Policy := {empty with roles := one ⟨t%"",one ⟨.Exact Suite.widgetType,.Class .Read⟩⟩}
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,nil⟩

def replaceAll (s : server.Server) : List policy.document.Policy →
    Result (List (core.result.Result Std.U64 policy.expand.PolicyError × State))
  | [] => return []
  | p :: rest => do
    let (r,s) ← server.Server.replace_policy s p
    return (r,← look s) :: (← replaceAll s rest)
def life : Result (Option (State × List (core.result.Result Std.U64 policy.expand.PolicyError × State))) := do
  match ← store.Store.new Suite.expected empty (.Indexed .ScopedClaims none) with
  | .Err _ => return none
  | .Ok kept =>
  match ← server.Server.register kept handlers .FailClosed with
  | .Err _ => return none
  | .Ok s => return some (← look s,← replaceAll s [permit (some t%"owner"),permit none,bad,empty])
def at_ (n : Nat) (p : policy.document.Policy) : State :=
  ⟨t%"suite.v1.WidgetService",Suite.expectedTag,UScalar.wrap .U64 n,p⟩
-- An unregistered predicate and a nameless role each leave the published policy and revision alone.
kernel_reduction policy_changes : life = .ok (some (at_ 0 empty,[
  (.Err .MissingHandler,at_ 0 empty),
  (.Ok ⟨1,by decide⟩,at_ 1 (permit none)),
  (.Err .InvalidRole,at_ 1 (permit none)),
  (.Ok ⟨2,by decide⟩,at_ 2 empty)]))

/-! ## What a client reads -/

def open_ (session : Str) : Result (core.result.Result Str client.ClientError) := do
  match ← client.Client.new Suite.expected session .Multi with
  | .Err e => return .Err e
  | .Ok c => return .Ok (← descriptor.Catalog.service_symbol (← client.Client.impl.catalog c))
def sessions : Result (core.result.Result Str client.ClientError × core.result.Result Str client.ClientError) := do
  return (← open_ t%"alice/1",← open_ t%"")
kernel_reduction opened : sessions =
  .ok (.Ok t%"suite.v1.WidgetService",.Err .EmptySession)

def replies : List client.Receipt :=
  [.Ignored,.Cleared .WrongService,.Incomplete u(3),.Rejected .StaleFloor,.Accepted .RefreshDescriptors u(2),.Accepted .None u(0)]
def receipts : Result (List (Bool × Std.Usize × client.RefreshAction)) := replies.mapM fun r => do
  return (← client.Receipt.accepted r,← client.Receipt.discarded_contexts r,← client.Receipt.refresh r)
kernel_reduction read_receipts : receipts = .ok [(false,u(0),.None),(false,u(0),.None),(false,u(3),.None),(false,u(0),.None),
  (true,u(2),.RefreshDescriptors),(true,u(0),.None)]

/-- A Scoped Claims reply that allows every read in a team except one widget. -/
def frame : client.Frame := ⟨⟨0,by decide⟩,⟨api,Suite.expectedTag,t%"alice/1",t%"t1",⟨⟨100,by decide⟩,⟨0,by decide⟩⟩⟩,.ScopedClaims,
  one ⟨team,one ⟨t%"widgets.get",.Allow,⟨team,one widget⟩⟩⟩⟩
def offered (maximum : context.Profile) : Result (List (Str × List (Str × List domain.Region))) := do
  let advice : client.Advice := ⟨Suite.expected,one frame,⟨⟨1,by decide⟩,⟨0,by decide⟩⟩,.ScopedClaims⟩
  let found ← client.Advice.discover (← client.Advice.with_profile advice maximum) .Unrestricted
  found.val.mapM fun m => do
    let keys ← (← client.UsableMethod.impl.requirements m).val.mapM fun c => do
      return (← client.Coverage.impl.key c,(← client.Coverage.impl.regions c).val)
    return (← client.UsableMethod.impl.rpc m,keys)
def exceptOne : List (Str × List domain.Region) := [(t%"widgets.get",[⟨team,one widget⟩])]
kernel_reduction scoped_offers : offered .ScopedClaims =
  .ok [(getRpc,exceptOne),(t%"suite.v1.WidgetService/BatchGetWidgets",exceptOne)]
-- A host that acts only on hole-free claims finds nothing in the same reply (§3.5).
kernel_reduction capped_offers : offered .GrantShaped = .ok []

/-! ## Regions, tokens and time (§§3.6, 3.8) -/

def region (holes : Slice name.Name) : Result (core.result.Result (name.Name × Slice name.Name) domain.RegionError) := do
  match ← domain.Region.new team holes with
  | .Err e => return .Err e
  | .Ok r => return .Ok (← domain.Region.impl.scope r,← domain.Region.impl.holes r)
-- A hole lies strictly inside its scope.
kernel_reduction regions : [nil,one widget,one team,one company,two widget company].mapM region = .ok
  [.Ok (team,nil),.Ok (team,one widget),.Err .InvalidHole,.Err .InvalidHole,.Err .InvalidHole]

def reused : Result (Option (List Bool)) := do
  let a ← freshness.SnapshotToken.new t%"a"; let b ← freshness.SnapshotToken.new t%"b"
  match a,b with
  | .Ok a,.Ok b => return some [← freshness.SnapshotToken.is_new_to a nil,← freshness.SnapshotToken.is_new_to a (one b),
      ← freshness.SnapshotToken.is_new_to a (two b a)]
  | _,_ => return none
kernel_reduction reuse : reused = .ok (some [true,true,false])

/-- A replica at revision 2:7 of its authority, or a source with one opaque token. -/
def fences : Result (Option (Str × Std.U64 × Std.U64 × List Bool × List Bool)) := do
  match ← freshness.Revision.new t%"auth" ⟨2,by decide⟩ ⟨7,by decide⟩,← freshness.Source.current t%"t1" with
  | .Ok r,.Ok only =>
    match ← freshness.Source.impl.replica r ⟨2,by decide⟩ .Active with
    | .Err _ => return none
    | .Ok replica =>
      let mine := t%"v1:auth:2:7"
      return some (← freshness.Revision.impl.authority r,← freshness.Revision.impl.epoch r,← freshness.Revision.impl.counter r,
        ← [(none,mine),(some t%"",mine),(some mine,mine),(some t%"v1:auth:1:9",mine),(some t%"v1:other:9:9",mine),
          (some t%"v1:auth:2:8",mine),(some t%"v1:auth:3:0",mine),(some t%"junk",mine),(none,t%"v1:auth:2:6")].mapM
            (fun (floor,sent) => freshness.Source.accepts replica floor sent),
        ← [(none,t%"t1"),(some t%"junk",t%"t1"),(none,t%"t2")].mapM (fun (floor,sent) => freshness.Source.accepts only floor sent))
  | _,_ => return none
kernel_reduction fenced : fences = .ok (some (t%"auth",⟨2,by decide⟩,⟨7,by decide⟩,
  [true,true,true,true,true,false,false,false,false],[true,true,false]))

def moment (s : Std.I64) (n : Std.U32) : Result (Option (Std.I64 × Std.U32 × Std.I64)) := do
  match ← freshness.Timestamp.new s n with
  | none => return none
  | some t => return some (← freshness.Timestamp.impl.seconds t,← freshness.Timestamp.impl.nanos t,← freshness.Timestamp.as_millis t)
def times : Result (List (Option (Std.I64 × Std.U32 × Std.I64))) := do
  return [← moment ⟨-1,by decide⟩ ⟨999999999,by decide⟩,← moment ⟨-62135596800,by decide⟩ ⟨0,by decide⟩,
    ← moment ⟨253402300799,by decide⟩ ⟨999999999,by decide⟩,← moment ⟨-62135596801,by decide⟩ ⟨0,by decide⟩,
    ← moment ⟨253402300800,by decide⟩ ⟨0,by decide⟩,← moment ⟨0,by decide⟩ ⟨1000000000,by decide⟩]
kernel_reduction moments : times = .ok [some (⟨-1,by decide⟩,⟨999999999,by decide⟩,⟨-1,by decide⟩),
  some (⟨-62135596800,by decide⟩,⟨0,by decide⟩,⟨-62135596800000,by decide⟩),
  some (⟨253402300799,by decide⟩,⟨999999999,by decide⟩,⟨253402300799999,by decide⟩),none,none,none]

#print axioms batch_method
#print axioms search_method
#print axioms no_method
#print axioms update_fields
#print axioms read_fields
#print axioms catalog_parts
#print axioms shared_mask
#print axioms single_read
#print axioms truncated
#print axioms every_refusal
#print axioms seen_alike
#print axioms policy_changes
#print axioms opened
#print axioms read_receipts
#print axioms scoped_offers
#print axioms capped_offers
#print axioms regions
#print axioms reuse
#print axioms fenced
#print axioms moments
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``describe,``writable,``listing,``bind,``refusals,``same,``life,``sessions,``receipts,``offered,``region,``reused,``fences,``times])
#reduce (implicits := true) describe batchRpc
#reduce (implicits := true) writable batchRpc
#reduce (implicits := true) listing
#reduce (implicits := true) bind batchRpc shared
#reduce (implicits := true) refusals
#reduce (implicits := true) life
#reduce (implicits := true) sessions
#reduce (implicits := true) receipts
#reduce (implicits := true) offered .ScopedClaims
#reduce (implicits := true) fences
#reduce (implicits := true) times
end PublicSurfaceCheck
