import Suite.Catalog
import Suite.Etag

/-! §§3.4, 4.4. One Grant-Shaped root reply, read without a stored client. Alice may
    get and list everywhere and search within company A, so the reply proves exactly
    that: which methods to show at a scope, where each may be used, and which keys she
    holds. A name she knows to be an alias is offered over every name it could be. -/
open Aeneas.Bounded authz
namespace RootCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def root : name.Name := ⟨t%"",⟨[],by decide⟩⟩
def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def someone : name.Name := ⟨t%"companies/me",⟨[t%"companies",t%"me"],by decide⟩⟩
def teamA : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def teamZ : name.Name := ⟨t%"companies/Z/teams/B",⟨[t%"companies",t%"Z",t%"teams",t%"B"],by decide⟩⟩
/-- A collection, which no alias can name. -/
def collection : name.Name := ⟨t%"companies/A/teams",⟨[t%"companies",t%"A",t%"teams"],by decide⟩⟩
def latest : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/latest",⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"latest"],by decide⟩⟩
def widget : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩
def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def two {α : Type} (x y : α) : Slice α := ⟨[x,y],by change 2 < UScalarTy.Usize.size; decide⟩
def selector (op : Str) : policy.Selector := ⟨.Exact Suite.widgetType,.Operation op⟩
def permit (scope : name.Name) (ops : Slice policy.Selector) : policy.document.Assignment :=
  ⟨.Subject t%"alice",⟨scope,.Selectors ops,.Permit,.Unrestricted,none,false,false⟩⟩
def document : policy.document.Policy :=
  ⟨nil,two (permit root (two (selector t%"get") (selector t%"list"))) (permit company (one (selector t%"search"))),nil,nil,nil,nil,nil⟩
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,nil⟩
def seconds (n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩
def snapshot : context.Snapshot := ⟨⟨t%"t1",.Current none⟩,seconds 2000,seconds 1500⟩

abbrev Offered := core.result.Result client.Offer client.Unavailable
/-- One RPC, and for each key it needs the regions where the reply proves it. -/
abbrev Reach := Str × List (Str × List domain.Region)
structure Listed where
  accepted : Bool
  refresh : client.RefreshAction
  discarded : Std.Usize
  tag : Option Str
  drifted : client.RefreshAction
  atA : Slice Str
  atZ : Slice Str
  everywhere : List Reach
  keysAtWidget : Option (Slice Str)
  keysAtCompany : Option (Slice Str)
  keysAnywhere : Option (Slice Str)
  offers : List Offered
  plain : List Offered
inductive Trace where
  | badPolicy (error : policy.expand.PolicyError)
  | unanswered (error : server.QueryError)
  | done (seen : Listed)

def getLatest := (t%"suite.v1.WidgetService/GetWidget",b%"\x0a\x22companies/A/teams/B/widgets/latest")
def listMine := (t%"suite.v1.WidgetService/ListWidgets",b%"\x0a\x14companies/me/teams/B")
def searchMine := (t%"suite.v1.WidgetService/SearchWidgets",b%"\x0a\x14companies/me/teams/B")

/-- Each call with what the client knows of the names in it. -/
def known : List ((Str × Slice Std.U8) × Slice alias.AliasHint) := [
  (getLatest,one (.InPlace latest)),
  (getLatest,one (.Resolved latest widget)),
  (getLatest,one (.Unknown latest)),
  (listMine,one (.InPlace someone)),
  (searchMine,one (.InPlace someone)),
  (searchMine,one (.Resolved someone company)),
  (listMine,one (.Resolved someone collection)),
  (getLatest,two (.InPlace latest) (.Resolved latest widget))]

def offers (advice : client.Advice) : List ((Str × Slice Std.U8) × Slice alias.AliasHint) → Result (List Offered)
  | [] => return []
  | ((rpc,body),hints) :: rest => do
    let call ← request.Call.protobuf rpc body
    let offer ← client.Advice.offer_with_aliases advice call .Unrestricted hints
    return offer :: (← offers advice rest)

def fromRoot (response : context.Response) (now : freshness.Timestamp) (item : Str × Slice Std.U8) (ceiling : policy.Ceiling) : Result Offered := do
  client.Catalog.offer_from_root Suite.expected response (← request.Call.protobuf item.1 item.2) ceiling now

def reach (methods : Slice client.UsableMethod) : Result (List Reach) := methods.val.mapM fun m => do
  let keys ← (← client.UsableMethod.impl.requirements m).val.mapM fun c => do
    return (← client.Coverage.impl.key c,(← client.Coverage.impl.regions c).val)
  return (← client.UsableMethod.impl.rpc m,keys)

def ask : Result Trace := do
  match ← store.Store.new Suite.expected document (.Indexed .GrantShaped none) with
  | .Err e => return .badPolicy e
  | .Ok store =>
  match ← server.Server.register store handlers .FailClosed with
  | .Err e => return .badPolicy e
  | .Ok srv =>
  match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err e => return .badPolicy e
  | .Ok alice =>
  match ← server.Server.query_permission_contexts srv alice ⟨t%"widgets.example",one root,.GrantShaped,none⟩ snapshot with
  | .Err e => return .unanswered e
  | .Ok output =>
  let response := output.response
  let seen ← client.Catalog.root_snapshot Suite.expected response (some Suite.expectedTag) (seconds 1000)
  let drifted ← client.Catalog.root_snapshot Suite.expected response (some t%"\"older\"") (seconds 1000)
  let advice ← client.RootSnapshot.advice seen
  return .done {
    accepted := ← client.RootSnapshot.accepted seen
    refresh := ← client.RootSnapshot.impl.refresh seen
    discarded := ← client.RootSnapshot.discarded_contexts seen
    tag := ← client.RootSnapshot.descriptor_etag seen
    drifted := ← client.RootSnapshot.impl.refresh drifted
    atA := ← client.Advice.usable_methods_at advice teamA .Unrestricted
    atZ := ← client.Advice.usable_methods_at advice teamZ .Unrestricted
    everywhere := ← reach (← client.Advice.discover advice .Unrestricted)
    keysAtWidget := ← client.Advice.allowed_keys advice widget
    keysAtCompany := ← client.Advice.allowed_keys advice company
    keysAnywhere := ← client.Advice.allowed_keys advice root
    offers := ← offers advice known
    plain := [← fromRoot response (seconds 1000) listMine .Unrestricted,← fromRoot response (seconds 1000) searchMine .Unrestricted,
      ← fromRoot response (seconds 1500) listMine .Unrestricted] }

/-! What §§3.4 and 4.4 say of that policy and those names. -/
def get := t%"suite.v1.WidgetService/GetWidget"
def list := t%"suite.v1.WidgetService/ListWidgets"
def search := t%"suite.v1.WidgetService/SearchWidgets"
def batch := t%"suite.v1.WidgetService/BatchGetWidgets"
def covers (key : Str) (scope : name.Name) : List (Str × List domain.Region) := [(key,[⟨scope,nil⟩])]
/-- A company is a name the API implies, so keys and aliases may stand there (§4.1). -/
def held : Slice Str := ⟨[t%"widgets.get",t%"widgets.list",t%"widgets.search"],by change 3 < UScalarTy.Usize.size; decide⟩
def answer : Trace := .done {
  accepted := true
  refresh := .None
  discarded := ⟨0,by decide⟩
  tag := some Suite.expectedTag
  drifted := .RefreshDescriptors
  atA := ⟨[get,list,search,batch],by change 4 < UScalarTy.Usize.size; decide⟩
  atZ := ⟨[get,list,batch],by change 3 < UScalarTy.Usize.size; decide⟩
  everywhere := [(get,covers t%"widgets.get" root),(list,covers t%"widgets.list" root),
    (search,covers t%"widgets.search" company),(batch,covers t%"widgets.get" root)]
  keysAtWidget := some (one t%"widgets.get")
  keysAtCompany := some held
  keysAnywhere := some held
  -- The last two hints are malformed: a collection is no resource, and one name has two readings.
  offers := [.Ok (.Atomic .Allow),.Ok (.Atomic .Allow),.Ok (.Atomic .Unloaded),.Ok (.Atomic .Allow),
    .Ok (.Atomic .Unloaded),.Ok (.Atomic .Allow),.Ok (.Atomic .Defer),.Ok (.Atomic .Defer)]
  plain := [.Ok (.Atomic .Allow),.Ok (.Atomic .Unloaded),.Ok (.Atomic .Unloaded)] }

kernel_reduction listed : ask = .ok answer

#print axioms listed
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``ask])
#reduce (implicits := true) ask
end RootCheck
