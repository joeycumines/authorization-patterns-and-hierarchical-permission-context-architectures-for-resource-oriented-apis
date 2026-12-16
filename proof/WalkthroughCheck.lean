import Generated
import Lean

/-! §4.6 adopter walkthrough on a real protoc-compiled walkthrough.pb descriptor set
    with the minimal suite Get/List/Update Widget schema. The generated
    entry points perform descriptor interpretation, indexed server
    registration, root and scoped project/codec flow, client dispatch/receive,
    update/deny offers, authoritative denial eviction, revocation and refresh.
    The raw inputs are embedded by the elaborator; expectations are written
    independently from the adapter contract and proto fixture. -/

open Aeneas.Bounded authz
set_option maxRecDepth 100000
set_option maxHeartbeats 600000000

open Lean Elab Term in
elab "wtBytes" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/walkthrough.pb"
  unless file.size = 5146 do throwError "unexpected walkthrough fixture size"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

open Lean in
macro "utf8% " text:str : term => do
  let bytes := text.getString.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `(Str.ofBytes [$bytes,*])

def suiteFds : Slice Std.U8 := ⟨wtBytes, by decide +kernel⟩
def serviceText : name.Text := (utf8% "suite.v1.WidgetService").bytes
def typeText : name.Text := (utf8% "widgets.example/Widget").bytes
def company : name.Name := ⟨⟨[(utf8% "companies").bytes, (utf8% "A").bytes], by decide⟩⟩
def teamB : name.Name := ⟨⟨[(utf8% "companies").bytes, (utf8% "A").bytes, (utf8% "teams").bytes, (utf8% "B").bytes], by decide⟩⟩
def teamC : name.Name := ⟨⟨[(utf8% "companies").bytes, (utf8% "A").bytes, (utf8% "teams").bytes, (utf8% "C").bytes], by decide⟩⟩
def rootName : name.Name := ⟨⟨[], by decide⟩⟩
def aliceText : name.Text := (utf8% "alice").bytes
def viewerName : name.Text := (utf8% "viewer").bytes
def writerName : name.Text := (utf8% "widget-writer").bytes
def readSelector : policy.Selector := ⟨.Exact typeText, .Class .Read⟩
def updateSelector : policy.Selector := ⟨.Exact typeText, .Operation (utf8% "update").bytes⟩
def createSelector : policy.Selector := ⟨.Exact typeText, .Operation (utf8% "create").bytes⟩
def viewerRole : store.Role := ⟨viewerName, ⟨[readSelector], by decide⟩⟩
def writerRole : store.Role := ⟨writerName, ⟨[updateSelector, createSelector], by decide⟩⟩
def permitViewer : policy.Grant :=
  ⟨company, .Roles ⟨[viewerName], by decide⟩, .Permit, .Unrestricted, none, false, false, false⟩
def permitWriter : policy.Grant :=
  ⟨teamB, .Roles ⟨[writerName], by decide⟩, .Permit, .Unrestricted, none, false, false, false⟩
def forbidConf : policy.Grant :=
  ⟨teamC, .Selectors ⟨[readSelector], by decide⟩, .Forbid, .Unrestricted, none, false, true, false⟩
def assignmentOf (g : policy.Grant) : store.Assignment := ⟨.Subject aliceText, g⟩
def parentEntry (n : name.Name) : store.VisibleParent := ⟨aliceText, n⟩
def policyActive : store.Policy :=
  ⟨⟨[viewerRole, writerRole], by decide⟩,
   ⟨[assignmentOf permitViewer,
     assignmentOf permitWriter,
     assignmentOf forbidConf], by decide⟩,
   ⟨[], by decide⟩, ⟨[], by decide⟩,
   ⟨[parentEntry company, parentEntry teamB, parentEntry teamC], by decide⟩,
   ⟨[], by decide⟩, ⟨[], by decide⟩⟩
def policyRevoked : store.Policy :=
  ⟨⟨[viewerRole, writerRole], by decide⟩,
   ⟨[assignmentOf permitViewer,
     assignmentOf forbidConf], by decide⟩,
   ⟨[], by decide⟩, ⟨[], by decide⟩,
   ⟨[parentEntry company, parentEntry teamB, parentEntry teamC], by decide⟩,
   ⟨[], by decide⟩, ⟨[], by decide⟩⟩
def ts1000 : freshness.Timestamp :=
  ⟨UScalar.hcast .I64 (⟨1000, by decide⟩ : Std.U64),
   UScalar.cast .U32 (⟨0, by decide⟩ : Std.U64)⟩
def ts2000 : freshness.Timestamp :=
  ⟨UScalar.hcast .I64 (⟨2000, by decide⟩ : Std.U64),
   UScalar.cast .U32 (⟨0, by decide⟩ : Std.U64)⟩
def snap (token : name.Text) : context.Snapshot :=
  ⟨.Current token, ts2000, ts2000⟩
def indexedProjection : context.Projection := .Indexed .ScopedClaims none
def bytesOf (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : Slice Std.U8 :=
  (Str.ofBytes bytes fits byteRange).bytes
def updateBody : Slice Std.U8 :=
  bytesOf [10, 32, 10, 30, 99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47, 116, 101, 97, 109, 115, 47, 66, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49]
def confGetBody : Slice Std.U8 :=
  bytesOf [10, 30, 99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47, 116, 101, 97, 109, 115, 47, 67, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49]

namespace Walkthrough

def sBytes (s : Str) : List Nat := s.bytes.val.map (fun b => b.val)
def textBytes (t : name.Text) : List Nat := t.val.map (fun b => b.val)
def optBytes : Option name.Text → List Nat
  | none => [] | some t => textBytes t
def optionPresent : Option name.Text → Bool
  | none => false | some _ => true
def methodRpcs (ms : alloc.vec.Vec client.UsableMethod) : List (List Nat) :=
  ms.val.map (fun m => textBytes m.rpc)
def regionHolesEmpty (r : domain.Region) : Bool := r.holes.val.isEmpty
def nameIsTeamB (n : name.Name) : Bool :=
  n.segments.val.map textBytes == [sBytes (utf8% "companies"), sBytes (utf8% "A"),
    sBytes (utf8% "teams"), sBytes (utf8% "B")]
def rootUpdateHasTeamRegion (ms : alloc.vec.Vec client.UsableMethod) : Bool :=
  ms.val.any fun m =>
    textBytes m.rpc == sBytes (utf8% "suite.v1.WidgetService/UpdateWidget") &&
    m.regions.val.any fun r => nameIsTeamB r.scope && regionHolesEmpty r

inductive Trace where
 | badDesc (e : descriptor.RegistrationError)
 | badPolicy (e : policy.expand.PolicyError)
 | dispatchErr (e : client.ClientError)
 | queryErr (e : context.ContextError)
 | done
   (rootReceipt : client.Receipt) (rootRpcs : List (List Nat)) (rootUpdateRegion : Bool)
   (teamReceipt : client.Receipt) (teamRpcs : List (List Nat))
   (offerTeam : core.result.Result client.Offer client.Unavailable)
   (confReceipt : client.Receipt)
   (offerConf : core.result.Result client.Offer client.Unavailable)
   (deniedStatus : server.Status)
   (staleOffer : core.result.Result client.Offer client.Unavailable)
   (afterPending : Bool) (afterHistory : Nat)
   (afterSubject : List Nat) (afterFloor : List Nat) (afterEtag : Bool)
   (unloadedOffer : core.result.Result client.Offer client.Unavailable)
   (refreshReceipt : client.Receipt) (afterRpcs : List (List Nat))
   (finalOffer : core.result.Result client.Offer client.Unavailable)
   (finalPending : Bool) (finalHistory : Nat)
   (finalSubject : List Nat) (finalFloor : List Nat) (finalEtag : Bool)
   (finalFrameSent : Nat) (finalFrameContexts : Nat) (finalFrameClaims : Nat)

def etagText : name.Text := (utf8% "etag").bytes

def execution : Result Trace := do
  match ← descriptor.register.Catalog.interpret suiteFds (utf8% "suite.v1.WidgetService") with
  | .Err e => return .badDesc e
  | .Ok catalog =>
  match ← server.Server.register catalog policyActive indexedProjection (← server.Handlers.none) .FailClosed with
  | .Err e => return .badPolicy e
  | .Ok active =>
  let caller ← server.Caller.new (utf8% "alice") (utf8% "alice/session-1")
  let rulesActive ← match ← policy.expand.effective_grants catalog policyActive caller indexedProjection with
    | .Err e => return .badPolicy e
    | .Ok rules => pure rules
  let c0 ← client.Client.new catalog (utf8% "session-1").bytes .Multi
  let (dr0, c1) ← client.Client.dispatch c0 ⟨[rootName], by decide⟩ .GrantShaped
  match dr0 with
  | .Err e => return .dispatchErr e
  | .Ok pair0 =>
    let (query0, ticket0) := pair0
    match ← context.project catalog rulesActive query0
      (snap ((utf8% "v1:auth:1:1").bytes)) etagText caller.subject_context ⟨[], by decide⟩
      indexedProjection .FailClosed with
    | .Err e => return .queryErr e
    | .Ok response0 =>
      let (rootReceipt, c2) ← client.Client.receive c1 ticket0 response0 ts1000
      let rootMethods ← client.Client.usable_methods c2 none .Unrestricted ts1000
      let (dr1, c3) ← client.Client.dispatch c2 ⟨[teamB], by decide⟩ .ScopedClaims
      match dr1 with
      | .Err e => return .dispatchErr e
      | .Ok pair1 =>
        let (query1, ticket1) := pair1
        match ← context.project catalog rulesActive query1
          (snap ((utf8% "v1:auth:1:2").bytes)) etagText caller.subject_context ⟨[], by decide⟩
          indexedProjection .FailClosed with
        | .Err e => return .queryErr e
        | .Ok response1 =>
          let (teamReceipt, c4) ← client.Client.receive c3 ticket1 response1 ts1000
          let teamMethods ← client.Client.usable_methods c4 (some teamB) .Unrestricted ts1000
          let updateCall ← request.Call.protobuf (utf8% "suite.v1.WidgetService/UpdateWidget") updateBody
          let offerTeam ← client.Client.offer c4 updateCall .Unrestricted ts1000
          let (dr2, c5) ← client.Client.dispatch c4 ⟨[teamC], by decide⟩ .ScopedClaims
          match dr2 with
          | .Err e => return .dispatchErr e
          | .Ok pair2 =>
            let (query2, ticket2) := pair2
            match ← context.project catalog rulesActive query2
              (snap ((utf8% "v1:auth:1:3").bytes)) etagText caller.subject_context ⟨[], by decide⟩
              indexedProjection .FailClosed with
            | .Err e => return .queryErr e
            | .Ok response2 =>
              let (confReceipt, c6) ← client.Client.receive c5 ticket2 response2 ts1000
              let confCall ← request.Call.protobuf (utf8% "suite.v1.WidgetService/GetWidget") confGetBody
              let offerConf ← client.Client.offer c6 confCall .Unrestricted ts1000
              match ← server.Server.register catalog policyRevoked indexedProjection (← server.Handlers.none) .FailClosed with
              | .Err e => return .badPolicy e
              | .Ok revoked =>
                let rulesRevoked ← match ← policy.expand.effective_grants catalog policyRevoked caller indexedProjection with
                  | .Err e => return .badPolicy e
                  | .Ok rules => pure rules
                let denied ← server.Server.authorize revoked caller updateCall (utf8% "r43")
                let deniedStatus : server.Status := match denied with
                  | .Err st => st
                  | .Ok _ => ⟨.PermissionDenied, (utf8% "").bytes, (utf8% "").bytes,
                      (utf8% "").bytes, (utf8% "").bytes, (utf8% "").bytes⟩
                let staleOffer ← client.Client.offer c6 updateCall .Unrestricted ts1000
                let c7 ← client.Client.note_authoritative_denial c6 (some teamB)
                let unloadedOffer ← client.Client.offer c7 updateCall .Unrestricted ts1000
                let (dr3, c8) ← client.Client.dispatch c7 ⟨[teamB], by decide⟩ .ScopedClaims
                match dr3 with
                | .Err e => return .dispatchErr e
                | .Ok pair3 =>
                  let (query3, ticket3) := pair3
                  match ← context.project catalog rulesRevoked query3
                    (snap ((utf8% "v1:auth:1:4").bytes)) etagText caller.subject_context ⟨[], by decide⟩
                    indexedProjection .FailClosed with
                  | .Err e => return .queryErr e
                  | .Ok response3 =>
                    let (refreshReceipt, c9) ← client.Client.receive c8 ticket3 response3 ts1000
                    let afterMethods ← client.Client.usable_methods c9 (some teamB) .Unrestricted ts1000
                    let finalOffer ← client.Client.offer c9 updateCall .Unrestricted ts1000
                    let frameSent := match c9.history.val with
                      | f :: _ => f.sent.val | [] => 0
                    let frameContexts := match c9.history.val with
                      | f :: _ => f.contexts.val.length | [] => 0
                    let frameClaims := match c9.history.val with
                      | f :: _ => (f.contexts.val.map fun p => p.claims.val.length).sum | [] => 0
                    return .done rootReceipt (methodRpcs rootMethods)
                      (rootUpdateHasTeamRegion rootMethods)
                      teamReceipt (methodRpcs teamMethods) offerTeam
                      confReceipt offerConf deniedStatus staleOffer
                      c7.pending c7.history.val.length (optBytes c7.subject) (optBytes c7.floor)
                      (optionPresent c7.loaded_etag)
                      unloadedOffer refreshReceipt (methodRpcs afterMethods) finalOffer
                      c9.pending c9.history.val.length (optBytes c9.subject) (optBytes c9.floor)
                      (optionPresent c9.loaded_etag) frameSent frameContexts frameClaims


private def okReceipt : client.Receipt :=
  ⟨true, true, client.RefreshAction.None, ⟨0, by decide⟩⟩

private def deniedStatus : server.Status :=
  ⟨server.Code.PermissionDenied,
   (utf8% "Permission 'widgets.update' denied on resource 'companies/A/teams/B/widgets/w1' (or it might not exist).").bytes,
   (utf8% "PERMISSION_DENIED").bytes,
   (utf8% "widgets.example").bytes,
   (utf8% "widgets.update").bytes,
   (utf8% "companies/A/teams/B/widgets/w1").bytes⟩

private def rootRpcNames : List (List Nat) :=
  [sBytes (utf8% "suite.v1.WidgetService/UpdateWidget")]

private def teamRpcNames : List (List Nat) :=
  [sBytes (utf8% "suite.v1.WidgetService/GetWidget"),
   sBytes (utf8% "suite.v1.WidgetService/ListWidgets"),
   sBytes (utf8% "suite.v1.WidgetService/UpdateWidget")]

private def afterRpcNames : List (List Nat) :=
  [sBytes (utf8% "suite.v1.WidgetService/GetWidget"),
   sBytes (utf8% "suite.v1.WidgetService/ListWidgets")]

private def aliceSession : List Nat := sBytes (utf8% "alice/session-1")
private def token3 : List Nat := sBytes (utf8% "v1:auth:1:3")
private def token4 : List Nat := sBytes (utf8% "v1:auth:1:4")

private def expectedTrace : Trace :=
  .done okReceipt rootRpcNames true okReceipt teamRpcNames
    (.Ok (.Atomic .Allow)) okReceipt (.Ok (.Atomic .DenyPolicy)) deniedStatus
    (.Ok (.Atomic .Allow)) false 0 aliceSession token3 true
    (.Ok (.Atomic .Unloaded)) okReceipt afterRpcNames
    (.Ok (.Atomic .DenyPolicy)) false 1 aliceSession token4 true 1 1 4

theorem walkthrough :
    execution = .ok expectedTrace := rfl

-- The public query entry point refuses a server with no service before
-- producing any context, and its empty catalog ETag reduces directly.
private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩
private def emptyPolicy : store.Policy :=
  ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
private def emptyQuery : context.Query :=
  ⟨(utf8% "").bytes, ⟨[], by decide⟩, .GrantShaped, none⟩
private def emptySnap : context.Snapshot :=
  ⟨.Current (utf8% "t").bytes, ts2000, ts2000⟩

private theorem query_permission_contexts_invalid_query_reduce :
    (do
      let service ← server.Server.new emptyCatalog emptyPolicy
      let caller ← server.Caller.new (utf8% "alice") (utf8% "alice/session-1")
      match service with
      | .Ok s =>
        let r ← server.Server.query_permission_contexts s caller emptyQuery emptySnap ⟨[], by decide⟩
        match r with
        | .Err e => pure (some e)
        | .Ok _ => pure none
      | .Err _ => pure none) = .ok (some context.ContextError.InvalidQuery) := rfl


private def serviceCatalog : descriptor.Catalog :=
  ⟨some (utf8% "widgets.example").bytes, ⟨[], by decide⟩, ⟨[], by decide⟩,
   ⟨[], by decide⟩,
   ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def rootQuery : context.Query :=
  ⟨(utf8% "widgets.example").bytes, ⟨[rootName], by decide⟩, .ScopedClaims, none⟩

private def rootSnap : context.Snapshot :=
  ⟨.Current (utf8% "t").bytes, ts1000, ts1000⟩

private def rootResponse : context.Response :=
  ⟨⟨(utf8% "widgets.example").bytes,
    (utf8% "\"v1S15:widgets.example;R0[]K0[]M0[]\"").bytes,
    (utf8% "alice/session-1").bytes, (utf8% "t").bytes, ts1000⟩,
   .GrantShaped, ⟨[], by decide⟩,
   ⟨[⟨rootName, ⟨[rootName], by decide⟩, ⟨[], by decide⟩, false⟩], by decide⟩⟩

private theorem query_permission_contexts_root_reduce :
    (do
      let s ← server.Server.new serviceCatalog emptyPolicy
      let caller ← server.Caller.new (utf8% "alice") (utf8% "alice/session-1")
      match s with
      | .Ok srv =>
        server.Server.query_permission_contexts srv caller rootQuery rootSnap ⟨[], by decide⟩
      | .Err _ => pure (core.result.Result.Err context.ContextError.InvalidQuery)) =
    .ok (.Ok rootResponse) := rfl

#print axioms walkthrough
#print axioms query_permission_contexts_invalid_query_reduce
#print axioms query_permission_contexts_root_reduce
end Walkthrough
