import Suite.Catalog
import Suite.Etag

/-! §4.6 from the adopter's side. The server answers a root query, the client
    discovers and offers a guarded update, an administrator revokes it, the
    server refuses, and the client forgets, asks again and stops offering.
    Every answer, receipt, offer and client state is compared whole. -/
open Aeneas.Bounded authz
namespace Walkthrough
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def root : name.Name := ⟨t%"",⟨[],by decide⟩⟩
def team : name.Name :=
  ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def widget : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",
    ⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩

def selector (op : Str) : policy.Selector := ⟨.Exact Suite.widgetType,.Operation op⟩
def policyOf (ops : Slice policy.Selector) : policy.document.Policy :=
  ⟨nil,one ⟨.Subject t%"alice",⟨team,.Selectors ops,.Permit,.Unrestricted,none,false,false⟩⟩,nil,nil,nil,nil,nil⟩
def editor := policyOf ⟨[selector t%"get",selector t%"update",selector t%"setDisplayName"],by decide⟩
def reader := policyOf (one (selector t%"get"))
def handlers : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,nil⟩

def seconds (n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩
def now := seconds 1000
def snapshot (token : Str) : context.Snapshot := ⟨⟨token,none⟩,seconds 2000,seconds 1500⟩
def updateRpc := t%"suite.v1.WidgetService/UpdateWidget"
def updateBody := b%"\x0a\x25\x0a\x1ecompanies/A/teams/B/widgets/w1\x12\x03New\x12\x0e\x0a\x0cdisplay_name"

abbrev Fetch := core.result.Result (context.Query × client.Ticket) client.ClientError × client.Client
abbrev Reply := core.result.Result server.QueryOutput server.QueryError
abbrev Offered := core.result.Result client.Offer client.Unavailable
inductive Trace where
  | badPolicy (error : policy.expand.PolicyError)
  | badClient (error : client.ClientError)
  | unsent (fetch : Fetch)
  | unanswered (fetch : Fetch) (reply : Reply)
  | done (first : Fetch) (granted : Reply) (accepted : client.Receipt × client.Client)
      (methods : alloc.vec.Vec client.UsableMethod) (offered : Offered)
      (refusal : core.result.Result server.flow.Step server.Status)
      (cleared : client.Client) (blank : Offered)
      (again : Fetch) (narrowed : Reply) (refreshed : client.Receipt × client.Client) (final : Offered)

def execution : Result Trace := do
  let deploy (p : policy.document.Policy) := do
    match ← store.Store.new Suite.expected p (.Indexed .ScopedClaims none) with
    | .Err e => return .Err e
    | .Ok store => server.Server.register store handlers .FailClosed
  match ← deploy editor with
  | .Err e => return .badPolicy e
  | .Ok before =>
  match ← deploy reader with
  | .Err e => return .badPolicy e
  | .Ok after =>
  match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err e => return .badPolicy e
  | .Ok alice =>
  match ← client.Client.new Suite.expected t%"session-1" .Multi with
  | .Err e => return .badClient e
  | .Ok start =>
    let first ← client.Client.dispatch start (one root) .ScopedClaims
    match first.1 with
    | .Err _ => return .unsent first
    | .Ok (query,ticket) =>
      let granted ← server.Server.query_permission_contexts before alice query (snapshot t%"t1")
      match granted with
      | .Err _ => return .unanswered first granted
      | .Ok reply =>
        let accepted ← client.Client.receive first.2 ticket reply.response now
        let update ← request.Call.protobuf updateRpc updateBody
        let advice ← client.Client.at accepted.2 now
        let methods ← client.Advice.discover advice .Unrestricted
        let offered ← client.Advice.offer advice update .Unrestricted
        let refusal ← server.Server.authorize after alice update
        let cleared ← client.Client.invalidate accepted.2
        let blank ← client.Advice.offer (← client.Client.at cleared now) update .Unrestricted
        let again ← client.Client.dispatch cleared (one widget) .ScopedClaims
        match again.1 with
        | .Err _ => return .unsent again
        | .Ok (query,ticket) =>
          let narrowed ← server.Server.query_permission_contexts after alice query (snapshot t%"t2")
          match narrowed with
          | .Err _ => return .unanswered again narrowed
          | .Ok reply =>
            let refreshed ← client.Client.receive again.2 ticket reply.response now
            let final ← client.Advice.offer (← client.Client.at refreshed.2 now) update .Unrestricted
            return .done first granted accepted methods offered refusal cleared blank again narrowed refreshed final

/-! What the policies above entail. -/
def held : List Str := [t%"widgets.get",t%"widgets.setDisplayName",t%"widgets.update"]
def unheld : List Str := [t%"widgets.compare",t%"widgets.create",t%"widgets.inspect",t%"widgets.list",
  t%"widgets.search",t%"widgets.setItemLabel",t%"widgets.setItemOwner",t%"widgets.setOwner",
  t%"widgets.setReaderOwner",t%"widgets.setReviewer",t%"widgets.setSummary"]
/-- Of the keys that target a widget, the reader keeps only `get`. -/
def lost : List Str := [t%"widgets.compare",t%"widgets.inspect",t%"widgets.setDisplayName",
  t%"widgets.setItemLabel",t%"widgets.setItemOwner",t%"widgets.setOwner",t%"widgets.setReaderOwner",
  t%"widgets.setReviewer",t%"widgets.setSummary",t%"widgets.update"]

def initial : client.Client :=
  ⟨Suite.expected,t%"session-1",.Multi,⟨0,by decide⟩,⟨0,by decide⟩,none,none,none,nil⟩
def askedOnce : client.Client := {initial with issued := ⟨1,by decide⟩}
def ticket (number : Std.U64) (floor : Option Str) : client.Ticket :=
  ⟨t%"widgets.example",t%"session-1",number,.ScopedClaims,floor,.Multi⟩
def stamp (token : Str) : context.Stamp := ⟨t%"widgets.example",Suite.expectedTag,t%"alice/1",token,seconds 1500⟩
def reply (token : Str) (sets : Slice context.KeySet) (c : context.Context) : Reply :=
  .Ok ⟨⟨stamp token,.ScopedClaims,sets,one c,⟨0,by decide⟩⟩,nil,t%"alice",seconds 2000,⟨0,by decide⟩⟩
def claim (kind : context.Kind) (scope : name.Name) (holes : Slice name.Name) (key : Str) : client.Claim :=
  ⟨key,kind,⟨scope,holes⟩⟩
def frame (token : Str) (anchor : name.Name) (claims : Slice client.Claim) : client.Frame :=
  ⟨stamp token,.ScopedClaims,one ⟨anchor,claims⟩⟩

def grantedReply : Reply := reply t%"t1"
  ⟨[⟨⟨1,by decide⟩,⟨held,by change 3 < UScalarTy.Usize.size; decide⟩⟩,
    ⟨⟨2,by decide⟩,⟨unheld,by change 11 < UScalarTy.Usize.size; decide⟩⟩],by change 2 < UScalarTy.Usize.size; decide⟩
  ⟨root,one root,⟨[⟨.Root,⟨1,by decide⟩,.Deny,one (.Resource team)⟩,
    ⟨.Resource team,⟨1,by decide⟩,.Allow,nil⟩,
    ⟨.Root,⟨2,by decide⟩,.Deny,nil⟩],by change 3 < UScalarTy.Usize.size; decide⟩,false⟩
def loaded : client.Client := {askedOnce with
  subject := some t%"alice/1", floor := some t%"t1", loaded_etag := some Suite.expectedTag
  history := one (frame t%"t1" root
    ⟨held.map (claim .Deny root (one team)) ++ held.map (claim .Allow team nil) ++ unheld.map (claim .Deny root nil),
      by change 17 < UScalarTy.Usize.size; decide⟩)}
def usable (rpc key : Str) : client.UsableMethod := ⟨rpc,one ⟨key,one ⟨team,nil⟩⟩⟩
def methods : Slice client.UsableMethod := ⟨[
  usable t%"suite.v1.WidgetService/GetWidget" t%"widgets.get",
  usable updateRpc t%"widgets.update",
  usable t%"suite.v1.WidgetService/BatchGetWidgets" t%"widgets.get",
  usable t%"suite.v1.WidgetService/BatchUpdateWidgets" t%"widgets.update"],by change 4 < UScalarTy.Usize.size; decide⟩
def denied : server.Status :=
  ⟨.Single (.Denied
    t%"Permission 'widgets.update' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
    t%"widgets.update" t%"companies/A/teams/B/widgets/w1"),t%"widgets.example",nil⟩
def cleared : client.Client := {loaded with invalid_through := ⟨1,by decide⟩, history := nil}
def askedAgain : client.Client := {cleared with issued := ⟨2,by decide⟩}
def narrowedReply : Reply := reply t%"t2"
  ⟨[⟨⟨1,by decide⟩,one t%"widgets.get"⟩,⟨⟨2,by decide⟩,⟨lost,by change 10 < UScalarTy.Usize.size; decide⟩⟩],
    by change 2 < UScalarTy.Usize.size; decide⟩
  ⟨widget,one widget,⟨[⟨.Resource widget,⟨1,by decide⟩,.Allow,nil⟩,
    ⟨.Resource widget,⟨2,by decide⟩,.Deny,nil⟩],by change 2 < UScalarTy.Usize.size; decide⟩,false⟩
def refreshed : client.Client := {askedAgain with
  floor := some t%"t2"
  history := one (frame t%"t2" widget
    ⟨claim .Allow widget nil t%"widgets.get" :: lost.map (claim .Deny widget nil),
      by change 11 < UScalarTy.Usize.size; decide⟩)}
def accepted : client.Receipt := .Accepted .None ⟨0,by decide⟩

def expected : Trace := .done
  (.Ok (⟨t%"widgets.example",one root,.ScopedClaims,none⟩,ticket ⟨1,by decide⟩ none),askedOnce)
  grantedReply (accepted,loaded) methods (.Ok (.Atomic .Allow)) (.Err denied)
  cleared (.Ok (.Atomic .Unloaded))
  (.Ok (⟨t%"widgets.example",one widget,.ScopedClaims,some t%"t1"⟩,ticket ⟨2,by decide⟩ (some t%"t1")),askedAgain)
  narrowedReply (accepted,refreshed) (.Ok (.Atomic .DenyPolicy))

kernel_reduction walkthrough : execution = .ok expected
#print axioms walkthrough
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``execution,``expected])
#reduce (implicits := true) execution
end Walkthrough
