import Suite.Catalog
import Suite.Etag

/-! §§3.6, 4.3, 4.4. One policy, one encoded reply, and the same request bytes
    put to both sides. For each parent the client's offer, read from the bytes
    the server sent, stands beside what the server does with that call. In the
    first policy the permit is private at its key's own boundary, where it still
    projects, and company Z lies outside the anchor, so the client knows nothing
    of it. In the second team C carries a visible forbid, so both sides refuse a
    wildcard over the teams. -/
open Aeneas.Bounded authz
namespace OfferCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def teamB : name.Name :=
  ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def teamC : name.Name :=
  ⟨t%"companies/A/teams/C",⟨[t%"companies",t%"A",t%"teams",t%"C"],by decide⟩⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def listing : policy.Selection := .Selectors (one ⟨.Exact Suite.widgetType,.Operation t%"list"⟩)
def permit (hidden : Bool) : policy.document.Assignment :=
  ⟨.Subject t%"alice",⟨company,listing,.Permit,.Unrestricted,none,false,hidden⟩⟩
def forbid : policy.document.Assignment :=
  ⟨.Subject t%"alice",⟨teamC,listing,.Forbid,.Unrestricted,none,false,false⟩⟩
def boundary : policy.document.Boundary :=
  ⟨t%"widgets.list",⟨⟨[.Literal t%"companies",.Id t%"company"],by decide⟩⟩⟩
/-- Alice may name both scopes, as §3.6 asks of a private permit and of a visible forbid. -/
def document (boundaries : Slice policy.document.Boundary) (rules : Slice policy.document.Assignment) : policy.document.Policy :=
  ⟨nil,rules,nil,boundaries,⟨[⟨t%"alice",company⟩,⟨t%"alice",teamC⟩],by change 2 < UScalarTy.Usize.size; decide⟩,nil,nil⟩
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,nil⟩
def seconds (n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩
def snapshot : context.Snapshot := ⟨⟨t%"t1",.Current none⟩,seconds 2000,seconds 1500⟩
def rpc := t%"suite.v1.WidgetService/ListWidgets"

abbrev Offered := core.result.Result client.Offer client.Unavailable
abbrev Enforced := core.result.Result server.flow.Step server.Status
inductive Trace where
  | badPolicy (error : policy.expand.PolicyError)
  | badClient (error : client.ClientError)
  | badPin (status : server.Status)
  | unanswered (error : server.QueryError)
  | unsent (error : context.ContextError)
  | done (receipt : client.Receipt) (calls : List (Offered × Enforced))

def both (advice : client.Advice) (pin : server.Pin) : List (Slice Std.U8) → Result (List (Offered × Enforced))
  | [] => return []
  | body :: rest => do
    let call ← request.Call.protobuf rpc body
    let offered ← client.Advice.offer advice call .Unrestricted
    let enforced ← server.point.Pin.authorize pin call
    return (offered,enforced) :: (← both advice pin rest)

def ask (boundaries : Slice policy.document.Boundary) (rules : Slice policy.document.Assignment) (bodies : List (Slice Std.U8)) : Result Trace := do
  match ← store.Store.new Suite.expected (document boundaries rules) (.Indexed .ScopedClaims none) with
  | .Err e => return .badPolicy e
  | .Ok store =>
  match ← server.Server.register store handlers .FailClosed with
  | .Err e => return .badPolicy e
  | .Ok srv =>
  match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err e => return .badPolicy e
  | .Ok alice =>
  match ← client.Client.new Suite.expected t%"session-1" .Multi with
  | .Err e => return .badClient e
  | .Ok start =>
  match ← client.Client.dispatch start (one company) .ScopedClaims with
  | (.Err e,_) => return .badClient e
  | (.Ok (query,ticket),waiting) =>
  match ← server.Server.query_permission_contexts srv alice query snapshot with
  | .Err e => return .unanswered e
  | .Ok output =>
  let wire ← context.codec.Response.encode_protobuf output.response
  match ← context.codec.Response.decode_protobuf wire with
  | .Err e => return .unsent e
  | .Ok response =>
  let received ← client.Client.receive waiting ticket response (seconds 1000)
  match ← server.Server.pin srv alice t%"r1" with
  | .Err e => return .badPin e
  | .Ok pin => return .done received.1 (← both (← client.Client.at received.2 (seconds 1000)) pin bodies)

def toB := b%"\x0a\x13companies/A/teams/B"
def toC := b%"\x0a\x13companies/A/teams/C"
def toAll := b%"\x0a\x13companies/A/teams/-"
def toZ := b%"\x0a\x13companies/Z/teams/B"

/-! What §§3.6 and 4.3 say of those policies. -/
def teams : domain.Pattern :=
  ⟨⟨[.Literal t%"companies",.Literal t%"A",.Literal t%"teams",.Id t%"team"],by decide⟩⟩
def plan (supplied : Str) (address : request.Address) : request.Plan :=
  ⟨one ⟨Suite.listKey,.Parent t%"parent",t%"widgets.list",supplied,false,false,address,none⟩,nil,t%"",nil,none,none,
    some address,false,none,false,false,false,false⟩
def lists (supplied : Str) (address : request.Address) (effect : server.Effect) : Enforced :=
  .Ok (.Ready ⟨one effect,nil,nil,some (plan supplied address),nil⟩)
def denied (supplied message : Str) : Enforced :=
  .Err ⟨.Single (.Denied message t%"widgets.list" supplied),t%"widgets.example",nil⟩
def accepted : client.Receipt := .Accepted .None ⟨0,by decide⟩

def open_ := ask (one boundary) (one (permit true)) [toB,toAll,toZ]
def openAnswer : Trace := .done accepted [
  (.Ok (.Atomic .Allow),lists t%"companies/A/teams/B" (.Concrete teamB) (.List teamB)),
  (.Ok (.Atomic .Allow),lists t%"companies/A/teams/-" (.Wildcard teams) (.ListRange teams)),
  (.Ok (.Atomic .Unloaded),denied t%"companies/Z/teams/B"
    t%"Permission 'widgets.list' denied on resource 'companies/Z/teams/B' (or it might not exist).")]
def cut := ask nil ⟨[permit false,forbid],by change 2 < UScalarTy.Usize.size; decide⟩ [toB,toC,toAll]
def cutAnswer : Trace := .done accepted [
  (.Ok (.Atomic .Allow),lists t%"companies/A/teams/B" (.Concrete teamB) (.List teamB)),
  (.Ok (.Atomic .DenyPolicy),denied t%"companies/A/teams/C"
    t%"Permission 'widgets.list' denied on resource 'companies/A/teams/C' (or it might not exist)."),
  (.Ok (.Atomic .DenyPolicy),denied t%"companies/A/teams/-"
    t%"Permission 'widgets.list' denied on resource 'companies/A/teams/-' (or it might not exist).")]

kernel_reduction open_agrees : open_ = .ok openAnswer
kernel_reduction cut_agrees : cut = .ok cutAnswer

#print axioms open_agrees
#print axioms cut_agrees
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``open_,``cut])
#reduce (implicits := true) open_
#reduce (implicits := true) cut
end OfferCheck
