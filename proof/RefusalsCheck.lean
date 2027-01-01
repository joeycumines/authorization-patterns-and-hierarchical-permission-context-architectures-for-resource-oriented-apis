import Suite.Catalog
import Suite.Etag

/-! §§3.8, 4.1 to 4.4. What the entry points of a service and of its clients refuse, with the reason each gives. Beside
    every refusal stands the nearest input that is accepted, so a check that always refused would fail too. -/
open Aeneas.Bounded authz
namespace RefusalsCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def nil {α : Type} : Slice α := ⟨[],by change 0 < UScalarTy.Usize.size; decide⟩
def one {α : Type} (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size; decide⟩
def two {α : Type} (x y : α) : Slice α := ⟨[x,y],by change 2 < UScalarTy.Usize.size; decide⟩
/-- The refusal, or `none` when the call was accepted. -/
def why {α ε : Type} : core.result.Result α ε → Option ε
  | .Ok _ => none
  | .Err e => some e

def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def someone : name.Name := ⟨t%"companies/me",⟨[t%"companies",t%"me"],by decide⟩⟩
def team : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def teams : name.Name := ⟨t%"companies/A/teams",⟨[t%"companies",t%"A",t%"teams"],by decide⟩⟩
def widget : name.Name :=
  ⟨t%"companies/A/teams/B/widgets/w1",⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"w1"],by decide⟩⟩
def seconds (n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩

/-! ## Starting a service (§§3.6, 4.2, 4.3) -/

def reads (when : Option Str) (effect : policy.Effect) : policy.Grant :=
  ⟨team,.Selectors (one ⟨.Exact Suite.widgetType,.Class .Read⟩),effect,.Unrestricted,when,false,false⟩
def written (grant : policy.Grant) : policy.document.Policy := ⟨nil,one ⟨.Subject t%"alice",grant⟩,nil,nil,nil,nil,nil⟩
def filtered : server.Handlers := ⟨nil,nil,one t%"suite.v1.WidgetService/SearchWidgets",nil,nil,one t%"mine"⟩

def installed (handlers : server.Handlers) (policy_ : policy.document.Policy) : Result (Option policy.expand.PolicyError) := do
  match ← store.Store.new Suite.expected policy_ (.Indexed .GrantShaped none) with
  | .Err e => return some e
  | .Ok store => return why (← server.Server.register store handlers .FailClosed)
def starts : Result (List (Option policy.expand.PolicyError)) := do
  return [
    -- A server without handlers cannot filter what SearchWidgets returns.
    why (← server.Server.new Suite.expected (written (reads none .Permit))),
    -- It serves the additive projection, which takes no forbid, and reads its policy first.
    why (← server.Server.new Suite.expected (written (reads none .Forbid))),
    ← installed ⟨nil,nil,nil,nil,nil,nil⟩ (written (reads none .Permit)),
    -- Nor may a stored grant name a predicate that no handler evaluates.
    ← installed filtered (written (reads (some t%"theirs") .Permit)),
    ← installed filtered (written (reads (some t%"mine") .Permit))]
kernel_reduction started : starts =
  .ok [some .MissingHandler,some .NotAdditive,some .MissingHandler,some .MissingHandler,none]

def callers : Result (List (core.result.Result server.Caller policy.expand.PolicyError)) :=
  [(t%"",t%"alice/1"),(t%"alice",t%""),(t%"alice",t%"alice/1")].mapM fun (who,context_) => server.Caller.new ⟨who,context_⟩
kernel_reduction identified : callers =
  .ok [.Err .InvalidSubject,.Err .InvalidSubject,.Ok ⟨t%"alice",t%"alice/1",.Unrestricted,nil,.Supplement nil⟩]

/-! ## Asking for contexts (§§3.4, 3.8, 4.1, 4.3) -/

/-- A replica at revision 7 of epoch 2, and what its deployment knows of that epoch. -/
def replica (epoch : Std.U64) (state : freshness.ReplicaState) : Result (Option freshness.Source) := do
  match ← freshness.Revision.new t%"auth" ⟨2,by decide⟩ ⟨7,by decide⟩ with
  | .Err _ => return none
  | .Ok at_ => match ← freshness.Source.replica at_ epoch state with
    | .Err _ => return none
    | .Ok source => return some source

def question (anchors : Slice name.Name) (floor : Option Str) : context.Query := ⟨t%"widgets.example",anchors,.GrantShaped,floor⟩
def moved (target : name.Name) : alias.Alias := .Resolved someone target .Readable

inductive Trace (α : Type) where
  | stopped
  | badPolicy (error : policy.expand.PolicyError)
  | refused (status : server.Status)
  | done (seen : α)

def pinned {α : Type} (mode : context.Projection) (policy_ : policy.document.Policy) (next : server.Pin → Result α) : Result (Trace α) := do
  match ← store.Store.new Suite.expected policy_ mode with
  | .Err e => return .badPolicy e
  | .Ok store =>
  match ← server.Server.register store filtered .FailClosed with
  | .Err e => return .badPolicy e
  | .Ok srv =>
  match ← server.Caller.new ⟨t%"alice",t%"alice/1"⟩ with
  | .Err e => return .badPolicy e
  | .Ok alice =>
  match ← server.Server.pin srv alice t%"r1" with
  | .Err s => return .refused s
  | .Ok pin => return .done (← next pin)

def current : freshness.Source := ⟨t%"t1",.Current none⟩
def ask (pin : server.Pin) (q : context.Query) (source : freshness.Source) : Result (Option server.QueryError) := do
  return why (← server.point.Pin.query_permission_contexts pin q ⟨source,seconds 2000,seconds 1500⟩)
def asks : Result (Trace (List (Option server.QueryError) × List (Option server.QueryError))) := do
  match ← replica ⟨2,by decide⟩ .Active,← replica ⟨2,by decide⟩ .Retired,← replica ⟨3,by decide⟩ .Active,← replica ⟨2,by decide⟩ .FloorUnplaceable with
  | some active,some retired,some superseded,some unplaced =>
    pinned (.Indexed .GrantShaped none) (written (reads none .Permit)) fun pin => do
      let plain := question (one team)
      let refusals ← [
        ({question (one team) none with service := t%"other.example"},current),
        (question nil none,current),
        (question (one teams) none,current),
        (question (two team team) none,current),
        (plain (some t%"junk"),active),
        (plain (some t%"v1:auth:2:8"),active),
        (plain (some t%"v1:auth:3:0"),active),
        (plain none,retired),
        (plain none,superseded),
        (plain (some t%"v1:auth:2:6"),unplaced),
        -- One current source ignores any floor. A replica answers its own, an older and another authority's.
        (plain (some t%"junk"),current),
        (plain (some t%"v1:auth:2:7"),active),
        (plain (some t%"v1:auth:1:9"),active),
        (plain (some t%"v1:other:9:9"),active),
        (plain none,unplaced)].mapM fun (q,source) => ask pin q source
      -- The host's own alias table is at fault when a name has two readings or stands for a collection.
      let aliased ← [two (moved company) (moved team),one (moved teams),one (moved company),one (.Missing someone)].mapM fun table => do
        return why (← server.point.Pin.query_with_aliases pin (question (one someone) none) ⟨current,seconds 2000,seconds 1500⟩ table)
      return (refusals,aliased)
  | _,_,_,_ => return .stopped
def off : Result (Trace (Option server.QueryError)) :=
  pinned .Declarations (written (reads none .Permit)) fun pin => ask pin (question (one team) none) current

def refusal (kind : context.ContextError) : Option server.QueryError := some ⟨kind,nil⟩
kernel_reduction answered : asks = .ok (.done (
  [refusal .InvalidQuery,refusal .InvalidQuery,refusal .InvalidQuery,refusal .InvalidQuery,
    refusal .InvalidSnapshot,refusal .Unavailable,refusal .Unavailable,refusal .Unavailable,refusal .Unavailable,
    refusal .Unavailable,none,none,none,none,none],
  [refusal .Fault,refusal .Fault,none,none]))
kernel_reduction not_projected : off = .ok (.done (refusal .Disabled))

/-! ## A handler that cannot fetch rows (§4.3)

A pending step is a refusal to one that can only take a finished answer. A finished one passes through. -/

structure Finished where
  effects : Slice server.Effect
  failed : Slice (Std.Usize × server.Status)
  alerts : Slice policy.Alert
  planned : Bool
  selected : Slice name.Name
abbrev Settled := core.result.Result (core.result.Result Finished server.Status) server.Status
def settle (rpc : Str) (body : Slice Std.U8) (pin : server.Pin) : Result Settled := do
  match ← server.point.Pin.authorize pin (← request.Call.protobuf rpc body) with
  | .Err s => return .Err s
  | .Ok step => match ← server.flow.Step.require_ready step with
    | .Err s => return .Ok (.Err s)
    | .Ok r => return .Ok (.Ok ⟨r.effects,r.failed,r.alerts,r.plan.isSome,r.selected⟩)
def get := t%"suite.v1.WidgetService/GetWidget"
def onWidget := b%"\x0a\x1ecompanies/A/teams/B/widgets/w1"
def waits : Result (Trace Settled) :=
  pinned (.Indexed .GrantShaped none) (written (reads (some t%"mine") .Permit)) (settle get onWidget)
def passes : Result (Trace Settled) :=
  pinned (.Indexed .GrantShaped none) (written (reads none .Permit)) (settle t%"suite.v1.WidgetService/ListWidgets" b%"\x0a\x13companies/A/teams/B")
kernel_reduction undecided : waits = .ok (.done (.Ok (.Err ⟨.Single (.Denied
  t%"Permission 'widgets.get' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist)."
  t%"widgets.get" widget.path),t%"widgets.example",nil⟩)))
kernel_reduction decided : passes = .ok (.done (.Ok (.Ok ⟨one (.List team),nil,nil,true,nil⟩)))

/-! ## The client (§§3.7, 3.8, 4.4) -/

structure Held where
  session : Str
  subject : Option Str
  tag : Option Str
def held (c : client.Client) : Held := ⟨c.session,c.subject,c.loaded_etag⟩
def clients : Result (Option (List (Option client.ClientError × Option Held))) := do
  match ← client.Client.new Suite.expected t%"alice/1" .Multi with
  | .Err _ => return none
  | .Ok c =>
  match ← client.Client.with_etag c Suite.expectedTag with
  | .Err _ => return none
  | .Ok tagged =>
    let (refused,kept) ← client.Client.sign_in tagged t%""
    let (accepted,other) ← client.Client.sign_in tagged t%"bob/1"
    return some [(why (← client.Client.with_etag c t%""),none),(why refused,some (held kept)),(why accepted,some (held other))]
-- A refused sign-in leaves the session alone, and a new one keeps the descriptors it already has.
kernel_reduction signed : clients = .ok (some [(some .EmptyEtag,none),
  (some .EmptySession,some ⟨t%"alice/1",none,some Suite.expectedTag⟩),
  (none,some ⟨t%"bob/1",none,some Suite.expectedTag⟩)])

def tokens : Result (List (core.result.Result freshness.SnapshotToken freshness.SourceError)) :=
  [t%"",t%"t1"].mapM freshness.SnapshotToken.new
kernel_reduction named : tokens = .ok [.Err .EmptyToken,.Ok t%"t1"]

abbrev Offered := core.result.Result client.Offer client.Unavailable
def readOnly : policy.Ceiling := .Restricted (one ⟨.Exact Suite.widgetType,.Read⟩)
/-- A client that has heard nothing yet, asked in each of the three ways. The reply holds no context for the root,
    so it proves nothing either. -/
def offers (rpc : Str) (body : Slice Std.U8) (ceiling : policy.Ceiling) : Result (List Offered) := do
  let advice : client.Advice := ⟨Suite.expected,nil,seconds 1000,.GrantShaped⟩
  let call ← request.Call.protobuf rpc body
  let reply : context.Response :=
    ⟨⟨t%"widgets.example",Suite.expectedTag,t%"alice/1",t%"t1",seconds 1500⟩,.GrantShaped,nil,nil,⟨0,by decide⟩⟩
  return [← client.Advice.offer advice call ceiling,← client.Advice.offer_with_aliases advice call ceiling nil,
    ← client.Catalog.offer_from_root Suite.expected reply call ceiling (seconds 1000)]
def offered : Result (List (List Offered)) := do
  return [
    -- An update needs a permission that no read-only credential can carry.
    ← offers t%"suite.v1.WidgetService/UpdateWidget" (one ⟨0,by decide⟩) readOnly,
    -- What an RPC outside the descriptors does is unknown.
    ← offers t%"suite.v1.WidgetService/PurgeWidgets" nil readOnly,
    ← offers t%"suite.v1.WidgetService/PurgeWidgets" nil .Unrestricted,
    ← offers get onWidget readOnly]
def thrice (o : Offered) : List Offered := [o,o,o]
kernel_reduction withheld : offered = .ok [thrice (.Err .Ceiling),thrice (.Err .Effect),
  thrice (.Ok (.Atomic .Defer)),thrice (.Ok (.Atomic .Unloaded))]

#print axioms started
#print axioms identified
#print axioms answered
#print axioms not_projected
#print axioms undecided
#print axioms decided
#print axioms signed
#print axioms named
#print axioms withheld
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``starts,``callers,``asks,``off,``waits,``passes,``clients,``tokens,``offered])
#reduce (implicits := true) starts
#reduce (implicits := true) callers
#reduce (implicits := true) asks
#reduce (implicits := true) off
#reduce (implicits := true) waits
#reduce (implicits := true) passes
#reduce (implicits := true) clients
#reduce (implicits := true) tokens
#reduce (implicits := true) offered
end RefusalsCheck
