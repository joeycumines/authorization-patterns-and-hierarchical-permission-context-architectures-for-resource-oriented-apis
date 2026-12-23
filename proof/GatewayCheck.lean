import Suite.Catalog

/-! §4.1 and AIP-127. An HTTP request becomes the one ProtoJSON call both
    engines read. A PATCH merges its path capture and query into the body and
    then meets the guard on the field it writes; a custom verb decodes each
    path segment once. Every refusal of a route or a request is listed. -/
open Aeneas.Bounded authz request.gateway
namespace GatewayCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def getRpc := t%"suite.v1.WidgetService/GetWidget"
def updateRpc := t%"suite.v1.WidgetService/UpdateWidget"
def updateRoute := t%"/v1/{widget.name=companies/*/teams/*/widgets/*}"
def lookupRoute := t%"/legacy/{name=**}:lookup"
def widget := t%"/v1/companies/A/teams/B/widgets/w1"

abbrev Normal := core.result.Result GatewayRequest GatewayError
def send (rpc : Str) (verb : HttpMethod) (route : Str) (mapping : Option Str) (asked : HttpMethod) (target : Str)
    (body : Slice Std.U8) (headers : Slice (Str × Str)) : Result Normal := do
  match ← Gateway.new Suite.expected rpc verb route mapping with
  | .Err e => return .Err e
  | .Ok gateway => Gateway.normalize gateway asked target body headers

def patch := send updateRpc .Patch updateRoute (some t%"widget") .Patch
  t%"/v1/companies/A/teams/B/widgets/w1?updateMask=owner" b%"{\"owner\":\"alice\"}"
  ⟨[(t%"Descriptor-ETag",t%"x"),(t%"X-Other",t%"y")],by change 2 < UScalarTy.Usize.size; decide⟩
def patched : GatewayRequest := ⟨⟨updateRpc,.ProtoJson,
  b%"{\"widget\":{\"owner\":\"alice\",\"name\":\"companies/A/teams/B/widgets/w1\"},\"updateMask\":\"owner\"}"⟩,
  one (t%"descriptor_etag",t%"x")⟩

def lookup := send getRpc .Get lookupRoute none .Get
  t%"/legacy/companies/A/teams/B/widgets/%C3%A9:lookup?counts=1&counts=2&note=a+b" nil nil
def looked : GatewayRequest := ⟨⟨getRpc,.ProtoJson,
  b%"{\"name\":\"companies/A/teams/B/widgets/é\",\"counts\":[1,2],\"note\":\"a b\"}"⟩,nil⟩

/-- Alice may update widgets of the team but not set an owner. -/
def policy_ : policy.document.Policy := ⟨nil,one ⟨.Subject t%"alice",
  ⟨⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩,
    .Selectors (one ⟨.Exact Suite.widgetType,.Operation t%"update"⟩),.Permit,.Unrestricted,none,false,false⟩⟩,
  nil,nil,nil,nil,nil⟩
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,nil⟩
inductive Answer where
  | badPolicy (error : policy.expand.PolicyError)
  | badRequest (error : GatewayError)
  | answer (reply : core.result.Result server.flow.Step server.Status)
/-- From the HTTP request to the decision. -/
def served : Result Answer := do
  match ← store.Store.new Suite.expected policy_ .Direct with
  | .Err e => return .badPolicy e
  | .Ok store =>
  match ← server.Server.register store handlers .FailClosed with
  | .Err e => return .badPolicy e
  | .Ok srv =>
  match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err e => return .badPolicy e
  | .Ok alice =>
  match ← patch with
  | .Err e => return .badRequest e
  | .Ok sent => return .answer (← server.Server.authorize srv alice (← request.EncodedCall.as_call sent.call))
def denied : Answer := .answer (.Err ⟨.Single (.Denied
  t%"Permission 'widgets.setOwner' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
  t%"widgets.setOwner" t%"companies/A/teams/B/widgets/w1"),t%"widgets.example",nil⟩)

def get (route target : Str) (headers : Slice (Str × Str) := nil) := send getRpc .Get route none .Get target nil headers
def named (name : Slice Std.U8) : Normal := .Ok ⟨⟨getRpc,.ProtoJson,name⟩,nil⟩
/-- A wildcard without a name binds nothing, and `**` matches no segments too
    (`google/api/http.proto`). -/
def wildcards : Result (List Normal) := do
  return [← get t%"/*/{name=**}" widget,← get t%"/v1/{name=**}" t%"/v1"]
/-- AIP-127: a body mapping names a singular field that the path does not
    bind, and a query sets only what the body and the path leave. -/
def conflicts : Result (List Normal) := do
  return [
    ← send getRpc .Post t%"/v1/{name=**}" (some t%"counts") .Post widget nil nil,
    ← send getRpc .Post t%"/v1/{name=**}" (some t%"name") .Post widget nil nil,
    ← send updateRpc .Patch updateRoute (some t%"*") .Patch t%"/v1/companies/A/teams/B/widgets/w1?updateMask=owner" b%"{}" nil,
    ← send updateRpc .Patch updateRoute (some t%"widget") .Patch t%"/v1/companies/A/teams/B/widgets/w1?widget.owner=bob" b%"{}" nil,
    ← get t%"/v1/{name=**}" t%"/v1/companies/A?name=x",
    ← get t%"/v1/{name=**}" t%"/v1/companies/A?note=a&note=a"]
def refusals : Result (List Normal) := do
  return [
    ← send t%"suite.v1.WidgetService/None" .Get lookupRoute none .Get widget nil nil,
    ← get t%"v1/{name}" widget,
    ← get t%"/v1/{name=**}/more" widget,
    ← send getRpc .Get t%"/v1/{name=**}" (some t%"*") .Get widget nil nil,
    ← send getRpc .Get t%"/v1/{name=**}" none .Post widget nil nil,
    ← get t%"/v1/{name=companies/*/teams/*/widgets/*}" t%"/v1/companies/A/teams/B/widgets/w%2F1",
    ← get t%"/v1/{name=**}" widget ⟨[(t%"Descriptor-ETag",t%"x"),(t%"descriptor_etag",t%"x")],by change 2 < UScalarTy.Usize.size; decide⟩,
    ← get t%"/v1/{name=**}" t%"/v1/companies/A?note=%2",
    ← get t%"/v1/{name=**}" t%"/v1/companies/A?nope=1",
    ← get t%"/v1/{name=**}" t%"/v1/companies/A?counts=no",
    ← send updateRpc .Patch updateRoute (some t%"widget") .Patch widget b%"{\"name\":\"x\"}" nil]

kernel_reduction patch_merges : patch = .ok (.Ok patched)
kernel_reduction verb_decodes : lookup = .ok (.Ok looked)
kernel_reduction guard_met : served = .ok denied
kernel_reduction refused : refusals = .ok [.Err .UnknownMethod,.Err .InvalidTemplate,.Err .InvalidTemplate,
  .Err .InvalidBodyMapping,.Err .NoRoute,.Err .NoRoute,.Err .InvalidMetadata,.Err .InvalidQuery,
  .Err .UnknownField,.Err .MalformedBody,.Err .ConflictingField]

kernel_reduction wildcards_match : wildcards = .ok [named b%"{\"name\":\"companies/A/teams/B/widgets/w1\"}",named b%"{\"name\":\"\"}"]
kernel_reduction conflicts_refused : conflicts = .ok [.Err .InvalidBodyMapping,.Err .InvalidBodyMapping,.Err .ConflictingField,
  .Err .ConflictingField,.Err .ConflictingField,.Err .InvalidQuery]

#print axioms patch_merges
#print axioms verb_decodes
#print axioms guard_met
#print axioms refused
#print axioms wildcards_match
#print axioms conflicts_refused
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``patch,``lookup,``served,``refusals,``wildcards,``conflicts])
#reduce (implicits := true) patch
#reduce (implicits := true) lookup
#reduce (implicits := true) served
#reduce (implicits := true) refusals
#reduce (implicits := true) wildcards
#reduce (implicits := true) conflicts
end GatewayCheck
