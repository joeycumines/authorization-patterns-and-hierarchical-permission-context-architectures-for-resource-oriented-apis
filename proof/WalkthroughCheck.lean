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
  | badEdit (error : policy.expand.PolicyError)
  | badClient (error : client.ClientError)
  | unsent (fetch : Fetch)
  | unanswered (fetch : Fetch) (reply : Reply)
  | done (first : Fetch) (granted : Reply) (accepted : client.Receipt × client.Client)
      (methods : alloc.vec.Vec client.UsableMethod) (offered : Offered)
      (refusal : core.result.Result server.flow.Step server.Status)
      (cleared : client.Client) (blank : Offered)
      (again : Fetch) (narrowed : Reply) (refreshed : client.Receipt × client.Client) (final : Offered)

def execution : Result Trace := do
  match ← store.Store.new Suite.expected editor (.Indexed .ScopedClaims none) with
  | .Err e => return .badPolicy e
  | .Ok store =>
  match ← server.Server.register store handlers .FailClosed with
  | .Err e => return .badPolicy e
  | .Ok before =>
  -- The revocation: one edit of the running service, which advances its publication.
  match ← server.Server.replace_policy before reader with
  | (.Err e, _) => return .badEdit e
  | (.Ok _, after) =>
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
  ⟨Suite.expected,t%"session-1",.Multi,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,none,none,none,nil⟩
def askedOnce : client.Client := {initial with issued := ⟨1,by decide⟩}
def ticket (number : Std.U64) (floor : Option Str) : client.Ticket :=
  ⟨t%"widgets.example",t%"session-1",number,.ScopedClaims,floor,.Multi⟩
def stamp (token : Str) : context.Stamp := ⟨t%"widgets.example",Suite.expectedTag,t%"alice/1",token,seconds 1500⟩
def reply (token : Str) (publication : Std.U64) (sets : Slice context.KeySet) (c : context.Context) : Reply :=
  .Ok ⟨⟨stamp token,.ScopedClaims,sets,one c,⟨0,by decide⟩⟩,nil,t%"alice",seconds 2000,publication⟩
def claim (kind : context.Kind) (scope : name.Name) (holes : Slice name.Name) (key : Str) : client.Claim :=
  ⟨key,kind,⟨scope,holes⟩⟩
def frame (slot : Nat) (token : Str) (anchor : name.Name) (claims : Slice client.Claim) (fits : slot < UScalarTy.U64.size := by decide) : client.Frame :=
  ⟨⟨slot,fits⟩,stamp token,.ScopedClaims,one ⟨anchor,claims⟩⟩

def grantedReply : Reply := reply t%"t1" ⟨0,by decide⟩
  ⟨[⟨⟨1,by decide⟩,⟨held,by change 3 < UScalarTy.Usize.size; decide⟩⟩,
    ⟨⟨2,by decide⟩,⟨unheld,by change 11 < UScalarTy.Usize.size; decide⟩⟩],by change 2 < UScalarTy.Usize.size; decide⟩
  ⟨root,one root,⟨[⟨.Root,⟨1,by decide⟩,.Deny,one (.Resource team)⟩,
    ⟨.Resource team,⟨1,by decide⟩,.Allow,nil⟩,
    ⟨.Root,⟨2,by decide⟩,.Deny,nil⟩],by change 3 < UScalarTy.Usize.size; decide⟩,false⟩
def loaded : client.Client := {askedOnce with
  next_slot := ⟨1,by decide⟩
  subject := some t%"alice/1", floor := some t%"t1", loaded_etag := some Suite.expectedTag
  history := one (frame 0 t%"t1" root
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
def narrowedReply : Reply := reply t%"t2" ⟨1,by decide⟩
  ⟨[⟨⟨1,by decide⟩,one t%"widgets.get"⟩,⟨⟨2,by decide⟩,⟨lost,by change 10 < UScalarTy.Usize.size; decide⟩⟩],
    by change 2 < UScalarTy.Usize.size; decide⟩
  ⟨widget,one widget,⟨[⟨.Resource widget,⟨1,by decide⟩,.Allow,nil⟩,
    ⟨.Resource widget,⟨2,by decide⟩,.Deny,nil⟩],by change 2 < UScalarTy.Usize.size; decide⟩,false⟩
def refreshed : client.Client := {askedAgain with
  next_slot := ⟨2,by decide⟩
  floor := some t%"t2"
  history := one (frame 1 t%"t2" widget
    ⟨claim .Allow widget nil t%"widgets.get" :: lost.map (claim .Deny widget nil),
      by change 11 < UScalarTy.Usize.size; decide⟩)}
def accepted : client.Receipt := .Accepted .None ⟨0,by decide⟩

def expected : Trace := .done
  (.Ok (⟨t%"widgets.example",one root,.ScopedClaims,none⟩,ticket ⟨1,by decide⟩ none),askedOnce)
  grantedReply (accepted,loaded) methods (.Ok (.Atomic .Allow)) (.Err denied)
  cleared (.Ok (.Atomic .Unloaded))
  (.Ok (⟨t%"widgets.example",one widget,.ScopedClaims,some t%"t1"⟩,ticket ⟨2,by decide⟩ (some t%"t1")),askedAgain)
  narrowedReply (accepted,refreshed) (.Ok (.Atomic .DenyPolicy))

/-! The longer story, from its own descriptor bytes: one root context, then one
    per team, under roles and a team-wide forbid. After the revocation the client
    still offers the update until the server's refusal makes it forget; asking
    about the team again leaves only the reads. -/
namespace Teams

open Lean Elab Term in
elab "walkthroughDescriptors" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/walkthrough.pb"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

def descriptors : Slice Std.U8 := ⟨walkthroughDescriptors,by decide +kernel⟩
def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def teamC : name.Name :=
  ⟨t%"companies/A/teams/C",⟨[t%"companies",t%"A",t%"teams",t%"C"],by decide⟩⟩
def reads : policy.Selector := ⟨.Exact Suite.widgetType,.Class .Read⟩
def roles : Slice policy.document.Role := ⟨[⟨t%"viewer",one reads⟩,
  ⟨t%"widget-writer",⟨[selector t%"update",selector t%"create"],by decide⟩⟩],by change 2 < UScalarTy.Usize.size; decide⟩
def assigned (scope : name.Name) (action : policy.Selection) (effect : policy.Effect) : policy.document.Assignment :=
  ⟨.Subject t%"alice",⟨scope,action,effect,.Unrestricted,none,false,false⟩⟩
def viewer := assigned company (.Roles (one t%"viewer")) .Permit
def writer := assigned team (.Roles (one t%"widget-writer")) .Permit
def closed := assigned teamC (.Selectors (one reads)) .Forbid
def named (n : name.Name) : policy.document.VisibleParent := ⟨t%"alice",n⟩
def document (bindings : Slice policy.document.Assignment) : policy.document.Policy :=
  ⟨roles,bindings,nil,nil,⟨[named company,named team,named teamC],by change 3 < UScalarTy.Usize.size; decide⟩,nil,nil⟩
def active := document ⟨[viewer,writer,closed],by change 3 < UScalarTy.Usize.size; decide⟩
def revoked := document ⟨[viewer,closed],by change 2 < UScalarTy.Usize.size; decide⟩
def noHandlers : server.Handlers := ⟨nil,nil,nil,nil,nil,nil⟩
def at_ (token : Str) : context.Snapshot := ⟨⟨token,none⟩,seconds 2000,seconds 2000⟩
def token1 := t%"v1:auth:1:1"
def token2 := t%"v1:auth:1:2"
def token3 := t%"v1:auth:1:3"
def token4 := t%"v1:auth:1:4"
def getRpc := t%"suite.v1.WidgetService/GetWidget"
def listRpc := t%"suite.v1.WidgetService/ListWidgets"

/-- Everything a client keeps except its catalog, which no step here changes and
    the ETag in every reply identifies. -/
structure State where
  session : Str
  retention : client.Retention
  issued : Std.U64
  invalid_through : Std.U64
  subject : Option Str
  floor : Option Str
  loaded_etag : Option Str
  history : Slice client.Frame
def state (c : client.Client) : State :=
  ⟨c.session,c.retention,c.issued,c.invalid_through,c.subject,c.floor,c.loaded_etag,c.history⟩
/-- One round trip: what was sent, answered, reported and kept. -/
structure Round where
  sent : context.Query × client.Ticket
  waiting : State
  reply : Reply
  receipt : client.Receipt
  kept : State
inductive Story where
  | badDescriptors (error : descriptor.RegistrationError)
  | badPolicy (error : policy.expand.PolicyError)
  | badClient (error : client.ClientError)
  | unanswered (error : server.QueryError)
  | done (first : Round) (found : alloc.vec.Vec client.UsableMethod)
      (second : Round) (inTeam : alloc.vec.Vec Str) (teamOffer : Offered) (third : Round) (closedOffer : Offered)
      (refusal : core.result.Result server.flow.Step server.Status) (stale : Offered)
      (cleared : State) (blank : Offered) (fourth : Round) (left : alloc.vec.Vec Str) (final : Offered)

def ask (srv : server.Server) (alice : server.Caller) (c : client.Client) (anchor : name.Name)
    (profile : context.Profile) (token : Str) (next : Round → client.Client → Result Story) : Result Story := do
  let fetch ← client.Client.dispatch c (one anchor) profile
  match fetch.1 with
  | .Err e => return .badClient e
  | .Ok (query,ticket) =>
    let reply ← server.Server.query_permission_contexts srv alice query (at_ token)
    match reply with
    | .Err e => return .unanswered e
    | .Ok out =>
      let received ← client.Client.receive fetch.2 ticket out.response now
      next ⟨(query,ticket),state fetch.2,reply,received.1,state received.2⟩ received.2

def offer (c : client.Client) (call : request.Call) : Result Offered := do
  client.Advice.offer (← client.Client.at c now) call .Unrestricted
def within (c : client.Client) (scope : name.Name) : Result (alloc.vec.Vec Str) := do
  client.Advice.usable_methods_at (← client.Client.at c now) scope .Unrestricted

def story : Result Story := do
  match ← descriptor.register.Catalog.interpret descriptors t%"suite.v1.WidgetService" with
  | .Err e => return .badDescriptors e
  | .Ok catalog =>
  match ← store.Store.new catalog active (.Indexed .ScopedClaims none) with
  | .Err e => return .badPolicy e
  | .Ok store =>
  match ← server.Server.register store noHandlers .FailClosed with
  | .Err e => return .badPolicy e
  | .Ok before =>
  match ← server.Server.replace_policy before revoked with
  | (.Err e, _) => return .badPolicy e
  | (.Ok _, after) =>
  match ← server.Caller.new ⟨t%"alice",t%"alice/session-1"⟩ with
  | .Err e => return .badPolicy e
  | .Ok alice =>
  match ← client.Client.new catalog t%"session-1" .Multi with
  | .Err e => return .badClient e
  | .Ok start =>
  let update ← request.Call.protobuf updateRpc b%"\x0a\x20\x0a\x1ecompanies/A/teams/B/widgets/w1"
  let get ← request.Call.protobuf getRpc b%"\x0a\x1ecompanies/A/teams/C/widgets/w1"
  ask before alice start root .GrantShaped token1 fun first c1 => do
  let found ← client.Advice.discover (← client.Client.at c1 now) .Unrestricted
  ask before alice c1 team .ScopedClaims token2 fun second c2 => do
  let inTeam ← within c2 team
  let teamOffer ← offer c2 update
  ask before alice c2 teamC .ScopedClaims token3 fun third c3 => do
  let closedOffer ← offer c3 get
  let refusal ← server.Server.authorize after alice update
  let stale ← offer c3 update
  let forgot ← client.Client.invalidate c3
  let blank ← offer forgot update
  ask after alice forgot team .ScopedClaims token4 fun fourth c4 => do
  return .done first found second inTeam teamOffer third closedOffer refusal stale (state forgot) blank
    fourth (← within c4 team) (← offer c4 update)

/-! What the descriptors and policies above entail. -/
/-- §3.8's length-prefixed grammar, read off `walkthrough.proto`. -/
def tag : Str := ⟨⟨literalBytes%[
  "\"v1S15:widgets.example;R1[22:widgets.example/Widget;7:widgets;15:suite.v1.Widget;15:widgets.example;6:Widget;4:name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]]",
  "K4[",
  "11:widgets.get;22:widgets.example/Widget;3:get;r01[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "12:widgets.list;22:widgets.example/Widget;4:list;r01[4(L9:companies;V7:company;L5:teams;V4:team;)]",
  "14:widgets.update;22:widgets.example/Widget;6:update;u01[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "14:widgets.create;22:widgets.example/Widget;6:create;c01[4(L9:companies;V7:company;L5:teams;V4:team;)]",
  "]M3[",
  "32:suite.v1.WidgetService/GetWidget;25:suite.v1.GetWidgetRequest;QRU1[11:widgets.get;22:widgets.example/Widget;3:get;r0X4:name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-]--Ag22:widgets.example/Widget;X4:name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-",
  "34:suite.v1.WidgetService/ListWidgets;27:suite.v1.ListWidgetsRequest;QRU1[12:widgets.list;22:widgets.example/Widget;4:list;r0P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]01(4:team;)-]--Al22:widgets.example/Widget;P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]01(4:team;)-",
  "35:suite.v1.WidgetService/UpdateWidget;28:suite.v1.UpdateWidgetRequest;QWU2[14:widgets.update;22:widgets.example/Widget;6:update;u0X11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-14:widgets.create;22:widgets.example/Widget;6:create;c0Q11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()C13:allow_missing;]--Au22:widgets.example/Widget;X11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()U16:widget;X11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()",
  "12{4:name;1os0-12:display_name;1ws0-}",
  "]\""],by decide +kernel⟩⟩

def number (n : Nat) : Std.U64 := UScalar.wrap .U64 n
def sent (anchor : name.Name) (profile : context.Profile) (floor : Option Str) (n : Nat) : context.Query × client.Ticket :=
  (⟨t%"widgets.example",one anchor,profile,floor⟩,
    ⟨t%"widgets.example",t%"session-1",number n,profile,floor,.Multi⟩)
def stampOf (token : Str) : context.Stamp := ⟨t%"widgets.example",tag,t%"alice/session-1",token,seconds 2000⟩
def told (token : Str) (publication : Std.U64) (profile : context.Profile) (sets : Slice context.KeySet) (anchor : name.Name)
    (claims : Slice context.Group) : Reply :=
  .Ok ⟨⟨stampOf token,profile,sets,one ⟨anchor,one anchor,claims,false⟩,⟨0,by decide⟩⟩,nil,t%"alice",seconds 2000,publication⟩
def learned (slot : Nat) (token : Str) (profile : context.Profile) (anchor : name.Name) (claims : Slice client.Claim) (fits : slot < UScalarTy.U64.size := by decide) : client.Frame :=
  ⟨⟨slot,fits⟩,stampOf token,profile,one ⟨anchor,claims⟩⟩
def two {α : Type} (x y : α) : Slice α := ⟨[x,y],by change 2 < UScalarTy.Usize.size; decide⟩
def claims (cs : List client.Claim) (fits : cs.length < 5 := by decide) : Slice client.Claim :=
  ⟨cs,Nat.lt_trans fits (by decide)⟩
def set (n : Nat) (keys : Slice Str) : context.KeySet := ⟨UScalar.hcast .I32 (UScalar.wrap .U32 n),keys⟩
def group (scope : name.Name) (n : Nat) (kind : context.Kind) : context.Group :=
  ⟨.Resource scope,UScalar.hcast .I32 (UScalar.wrap .U32 n),kind,nil⟩

def writes := two t%"widgets.create" t%"widgets.update"
def readKeys := two t%"widgets.get" t%"widgets.list"
def every : Slice Str := ⟨[t%"widgets.create",t%"widgets.get",t%"widgets.list",t%"widgets.update"],
  by change 4 < UScalarTy.Usize.size; decide⟩

/-- Reads turn at team C, so a grant-shaped root shows only what team B may write. -/
def frame1 := learned 0 token1 .GrantShaped root (claims (writes.val.map (claim .Allow team nil)))
def frame2 := learned 1 token2 .ScopedClaims team (claims (every.val.map (claim .Allow team nil)))
def frame3 := learned 2 token3 .ScopedClaims teamC (claims (every.val.map (claim .Deny teamC nil)))
def frame4 := learned 3 token4 .ScopedClaims team
  (claims (readKeys.val.map (claim .Allow team nil) ++ writes.val.map (claim .Deny team nil)))

def fresh (n : Nat) : State := ⟨t%"session-1",.Multi,number n,number 0,none,none,none,nil⟩
def holding (n old : Nat) (floor : Str) (frames : Slice client.Frame) : State :=
  ⟨t%"session-1",.Multi,number n,number old,some t%"alice/session-1",some floor,some tag,frames⟩
def threeFrames : Slice client.Frame := ⟨[frame1,frame2,frame3],by change 3 < UScalarTy.Usize.size; decide⟩

def expected : Story := .done
  ⟨sent root .GrantShaped none 1,fresh 1,
    told token1 (number 0) .GrantShaped (one (set 1 writes)) root (one (group team 1 .Allow)),
    accepted,holding 1 0 token1 (one frame1)⟩
  (one (usable updateRpc t%"widgets.update"))
  ⟨sent team .ScopedClaims (some token1) 2,holding 2 0 token1 (one frame1),
    told token2 (number 0) .ScopedClaims (one (set 1 every)) team (one (group team 1 .Allow)),
    accepted,holding 2 0 token2 (two frame1 frame2)⟩
  ⟨[getRpc,listRpc,updateRpc],by change 3 < UScalarTy.Usize.size; decide⟩ (.Ok (.Atomic .Allow))
  ⟨sent teamC .ScopedClaims (some token2) 3,holding 3 0 token2 (two frame1 frame2),
    told token3 (number 0) .ScopedClaims (one (set 1 every)) teamC (one (group teamC 1 .Deny)),
    accepted,holding 3 0 token3 threeFrames⟩
  (.Ok (.Atomic .DenyPolicy)) (.Err denied) (.Ok (.Atomic .Allow))
  (holding 3 3 token3 nil) (.Ok (.Atomic .Unloaded))
  ⟨sent team .ScopedClaims (some token3) 4,holding 4 3 token3 nil,
    told token4 (number 1) .ScopedClaims (two (set 1 readKeys) (set 2 writes)) team (two (group team 1 .Allow) (group team 2 .Deny)),
    accepted,holding 4 3 token4 (one frame4)⟩
  (two getRpc listRpc) (.Ok (.Atomic .DenyPolicy))

end Teams

/-! Two answers that need no policy: a catalog that names no service refuses every
    query, well formed or not, and a service with no grants still answers for its root. -/
def bare (service : Option Str) : descriptor.Catalog :=
  ⟨t%"suite.v1.WidgetService",service,nil,nil,nil,
    ⟨t%"authz.v1",descriptor.extensions.AuthzExtensions.REFERENCE,false,nil,nil,nil,nil,nil,
      ⟨nil,nil⟩,⟨nil,nil⟩,⟨nil,nil⟩,⟨nil,nil,nil,nil,nil,nil,nil⟩⟩⟩
def asked (service : Option Str) (query : context.Query) : Result (Except policy.expand.PolicyError Reply) := do
  match ← server.Server.new (bare service) ⟨nil,nil,nil,nil,nil,nil,nil⟩ with
  | .Err e => return .error e
  | .Ok srv =>
    match ← server.Caller.new ⟨t%"alice",t%"alice/session-1"⟩ with
    | .Err e => return .error e
    | .Ok alice =>
      return .ok (← server.Server.query_permission_contexts srv alice query ⟨⟨t%"t",none⟩,now,now⟩)
def rootQuery : context.Query := ⟨t%"widgets.example",one root,.ScopedClaims,none⟩
def nameless : Result (List (Except policy.expand.PolicyError Reply)) := do
  return [← asked none ⟨t%"",nil,.GrantShaped,none⟩,← asked none rootQuery]
def ungranted := asked (some t%"widgets.example") rootQuery
def ungrantedReply : Reply := .Ok
  ⟨⟨⟨t%"widgets.example",t%"\"v1S15:widgets.example;R0[]K0[]M0[]\"",t%"alice/session-1",t%"t",now⟩,
    .GrantShaped,nil,one ⟨root,one root,nil,false⟩,⟨0,by decide⟩⟩,nil,t%"alice",now,⟨0,by decide⟩⟩

kernel_reduction walkthrough : execution = .ok expected
kernel_reduction teams_story : Teams.story = .ok Teams.expected
kernel_reduction nameless_service_refuses :
  nameless = .ok [.ok (.Err ⟨.InvalidQuery,nil⟩),.ok (.Err ⟨.InvalidQuery,nil⟩)]
kernel_reduction ungranted_root_answers : ungranted = .ok (.ok ungrantedReply)

#print axioms walkthrough
#print axioms teams_story
#print axioms nameless_service_refuses
#print axioms ungranted_root_answers
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``execution,``expected,``Teams.story,``Teams.expected,``nameless,``ungranted])
#reduce (implicits := true) execution
#reduce (implicits := true) Teams.story
#reduce (implicits := true) nameless
#reduce (implicits := true) ungranted
end Walkthrough
