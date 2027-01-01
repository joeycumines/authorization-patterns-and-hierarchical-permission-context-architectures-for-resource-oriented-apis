import ContextWireCheck
import Suite.Catalog

/-! §4.4. All states and all tickets, including superseded and invalidated
deliveries. A client may have no keys: a complete empty root is still
different from having loaded nothing. -/
open Aeneas.Bounded authz Suite ContextWire
namespace ClientHistoryCheck
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 500000

def catalog : descriptor.Catalog :=
  ⟨t%"shop.v1.Shop",some t%"s",⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,
    ⟨t%"authz.v1",descriptor.extensions.AuthzExtensions.REFERENCE,false,
      ⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,
      ⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,
      ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩⟩⟩
def now : freshness.Timestamp := ⟨⟨1,by decide⟩,⟨0,by decide⟩⟩
def session := t%"session"
def firstQuery : context.Query := ⟨t%"s",roots,.GrantShaped,none⟩
def frame : client.Frame := ⟨⟨0,by decide⟩,stamp,.GrantShaped,⟨[⟨root,⟨[],by decide⟩⟩],by decide⟩⟩
def accepted : client.Receipt := .Accepted .None ⟨0,by decide⟩
def zero : Std.U64 := ⟨0,by decide⟩
def one : Std.U64 := ⟨1,by decide⟩
def two : Std.U64 := ⟨2,by decide⟩
def three : Std.U64 := ⟨3,by decide⟩
def initial (mode : client.Retention) : client.Client :=
  ⟨catalog,session,mode,zero,zero,zero,none,none,none,⟨[],by decide⟩⟩
def dispatched (mode : client.Retention) (number invalid : Std.U64) : client.Client :=
  {initial mode with issued := number, invalid_through := invalid}
def ticket (mode : client.Retention) (number : Std.U64) (floor : Option Str) : client.Ticket :=
  ⟨t%"s",session,number,.GrantShaped,floor,mode⟩
def installed (mode : client.Retention) (invalid : Std.U64) : client.Client :=
  {dispatched mode two invalid with
    next_slot := one
    floor := some t%"t", subject := some t%"a"
    loaded_etag := some t%"\"d\"", history := ⟨[frame],by decide⟩}

abbrev Fetch := core.result.Result (context.Query × client.Ticket) client.ClientError × client.Client
abbrev Receipt := client.Receipt × client.Client
inductive History where
  | noClient (e : client.ClientError)
  | noFirst (start : client.Client) (first : Fetch)
  | noSecond (start : client.Client) (first bad second : Fetch)
  | noThird (start : client.Client) (first bad second : Fetch) (newest older : Receipt) (third : Fetch)
  | complete (start : client.Client) (first bad second : Fetch) (newest older : Receipt)
      (third : Fetch) (malformed : Receipt) (cleared : client.Client)

def execution (mode : client.Retention) (oldResponse : context.Response) : Result History := do
  match ← client.Client.new catalog session mode with
  | .Err e => return .noClient e
  | .Ok start =>
    let first ← client.Client.dispatch_root start
    match first.1 with
    | .Err _ => return .noFirst start first
    | .Ok (_,t1) =>
      let bad ← client.Client.dispatch first.2 ⟨[root,root],by decide⟩ .GrantShaped
      let second ← client.Client.dispatch_root bad.2
      match second.1 with
      | .Err _ => return .noSecond start first bad second
      | .Ok (_,t2) =>
        let newest ← client.Client.receive second.2 t2 response now
        let older ← client.Client.receive newest.2 t1 oldResponse now
        let third ← client.Client.dispatch_root older.2
        match third.1 with
        | .Err _ => return .noThird start first bad second newest older third
        | .Ok (_,t3) =>
          let malformed ← client.Client.receive_malformed third.2 t3
          let cleared ← client.Client.invalidate malformed.2
          return .complete start first bad second newest older third malformed cleared

def single := execution .Single response
def loaded := installed .Single two
def waiting := {loaded with issued := three}
def empty := {waiting with invalid_through := three,history := ⟨[],by decide⟩}
kernel_reduction latest_only : single = .ok (.complete (initial .Single)
  (.Ok (firstQuery,ticket .Single one none),dispatched .Single one zero)
  (.Err .SingleRequiresRoot,dispatched .Single one zero)
  (.Ok (firstQuery,ticket .Single two none),dispatched .Single two one)
  (accepted,loaded) (.Ignored,loaded)
  (.Ok (query,ticket .Single three (some t%"t")),waiting)
  (.Cleared .Malformed,empty) empty)

def multi := execution .Multi {response with stamp := {stamp with token := t%"other"}}
def multiLoaded := installed .Multi zero
def multiWait := {multiLoaded with issued := three}
kernel_reduction stale_floor : multi = .ok (.complete (initial .Multi)
  (.Ok (firstQuery,ticket .Multi one none),dispatched .Multi one zero)
  (.Err .DuplicateAnchor,dispatched .Multi one zero)
  (.Ok (firstQuery,ticket .Multi two none),dispatched .Multi two zero)
  (accepted,multiLoaded) (.Rejected .StaleFloor,multiLoaded)
  (.Ok (query,ticket .Multi three (some t%"t")),multiWait)
  (.Rejected .Malformed,multiWait)
  {multiWait with invalid_through := three,history := ⟨[],by decide⟩})

def matching := execution .Multi response
def merged := multiLoaded
def mergedWait := {merged with issued := three}
kernel_reduction same_snapshot : matching = .ok (.complete (initial .Multi)
  (.Ok (firstQuery,ticket .Multi one none),dispatched .Multi one zero)
  (.Err .DuplicateAnchor,dispatched .Multi one zero)
  (.Ok (firstQuery,ticket .Multi two none),dispatched .Multi two zero)
  (accepted,multiLoaded) (accepted,merged)
  (.Ok (query,ticket .Multi three (some t%"t")),mergedWait)
  (.Rejected .Malformed,mergedWait)
  {mergedWait with invalid_through := three,history := ⟨[],by decide⟩})

/-! What a fetch comes to. One that ends without a reply leaves what the client holds alone. A reply that cannot be
    read costs a client with a single snapshot that snapshot, and one with several nothing. The ticket of a single
    snapshot answers once. The snapshot it brings replaces the one that was held, under a slot of its own. -/
def finished (start : client.Client) (mode : client.Retention) (delivery : client.Delivery) : Result (Receipt × Receipt) := do
  let first ← client.Client.finish start (ticket mode three (some t%"t")) delivery now
  return (first,← client.Client.finish first.2 (ticket mode three (some t%"t")) delivery now)
def raw (bytes : Slice Std.U8) : client.Delivery := .RawBytes .Protobuf bytes
/-- The reply above, with a profile that this client does not know. -/
def later := b%"\x0a\x01s\x12\x03\"d\"\x1a\x01a\x22\x01t\x2a\x04\x08\x01\x10\x01\x30\x09\x42\x08\x0a\x02\x0a\x00\x22\x02\x0a\x00"
def deliveries : List client.Delivery := [.TransportError,.Cancelled,.Malformed,raw b%"\x0a",raw later,
  .Typed response,raw responsePB,.RawBytes .ProtoJson responseJSON]
def endings (start : client.Client) (mode : client.Retention) := deliveries.mapM (finished start mode)
def spent := {waiting with invalid_through := three}
def renewed := {spent with next_slot := two, history := ⟨[{frame with slot := one}],by decide⟩}
kernel_reduction single_endings : endings waiting .Single = .ok [
  ((.Unchanged,spent),(.Ignored,spent)),((.Unchanged,spent),(.Ignored,spent)),
  ((.Cleared .Malformed,empty),(.Ignored,empty)),((.Cleared .Malformed,empty),(.Ignored,empty)),
  ((.Cleared .WrongProfile,empty),(.Ignored,empty)),((accepted,renewed),(.Ignored,renewed)),
  ((accepted,renewed),(.Ignored,renewed)),((accepted,renewed),(.Ignored,renewed))]
kernel_reduction multi_endings : endings multiWait .Multi = .ok [
  ((.Unchanged,multiWait),(.Unchanged,multiWait)),((.Unchanged,multiWait),(.Unchanged,multiWait)),
  ((.Rejected .Malformed,multiWait),(.Rejected .Malformed,multiWait)),
  ((.Rejected .Malformed,multiWait),(.Rejected .Malformed,multiWait)),
  ((.Rejected .WrongProfile,multiWait),(.Rejected .WrongProfile,multiWait)),
  ((accepted,mergedWait),(accepted,mergedWait)),((accepted,mergedWait),(accepted,mergedWait)),
  ((accepted,mergedWait),(accepted,mergedWait))]

def maximum := {multiLoaded with issued := (⟨18446744073709551615,by decide⟩ : Std.U64)}
def exhausted := client.Client.dispatch_root maximum
kernel_reduction exhausted_checked : exhausted = .ok (.Err .GenerationExhausted,maximum)
def switched := client.Client.sign_in maximum t%"new"
kernel_reduction switched_checked : switched = .ok (.Ok (),
  {maximum with
    session := t%"new",invalid_through := ⟨18446744073709551615,by decide⟩
    subject := none,floor := none,history := ⟨[],by decide⟩})

/-- Monotonic slot counter across consecutive empty replies and covering-anchor compaction. -/
def emptyReply : context.Response := {response with stamp := {stamp with token := t%"gap"}, contexts := ⟨[],by decide⟩}
def emptySameReply : context.Response := {response with contexts := ⟨[],by decide⟩}
def laterStamp : context.Stamp := {stamp with expires := ⟨⟨5,by decide⟩,⟨0,by decide⟩⟩}
def laterFrame : client.Frame := ⟨⟨2,by decide⟩,laterStamp,.GrantShaped,⟨[⟨root,⟨[],by decide⟩⟩],by decide⟩⟩
def gapSequence : Result (client.Receipt × client.Client) := do
  let (sg, c1) ← client.Client.dispatch_root multiLoaded
  match sg with
  | .Err _ => return (.Ignored, c1)
  | .Ok (_, tg) =>
    let (_, c2) ← client.Client.receive c1 tg emptyReply now
    let (s3, c3) ← client.Client.dispatch_root c2
    match s3 with
    | .Err _ => return (.Ignored, c3)
    | .Ok (_, tr) => client.Client.receive c3 tr {response with stamp := laterStamp} now
kernel_reduction gap_and_compact : gapSequence = .ok (accepted,
  {multiLoaded with issued := ⟨4,by decide⟩, next_slot := three, history := ⟨[laterFrame],by decide⟩})

def roundTripFrame : client.Frame := ⟨⟨3,by decide⟩,laterStamp,.GrantShaped,⟨[⟨root,⟨[],by decide⟩⟩],by decide⟩⟩
def emptyRoundTrip : Result (client.Receipt × client.Client) := do
  let (s1, c1) ← client.Client.dispatch_root multiLoaded
  match s1 with
  | .Err _ => return (.Ignored, c1)
  | .Ok (_, t1) =>
    let (_, c2) ← client.Client.receive c1 t1 emptyReply now
    let (s2, c3) ← client.Client.dispatch_root c2
    match s2 with
    | .Err _ => return (.Ignored, c3)
    | .Ok (_, t2) =>
      let (_, c4) ← client.Client.receive c3 t2 emptySameReply now
      let (s3, c5) ← client.Client.dispatch_root c4
      match s3 with
      | .Err _ => return (.Ignored, c5)
      | .Ok (_, t3) => client.Client.receive c5 t3 {response with stamp := laterStamp} now
kernel_reduction empty_round_trip : emptyRoundTrip = .ok (accepted,
  {multiLoaded with issued := ⟨5,by decide⟩, next_slot := ⟨4,by decide⟩, history := ⟨[roundTripFrame],by decide⟩})

/-- Partial eviction: live ancestor prevents dropping expired revocation; once both expire, both drop. -/
def twoEraClient : client.Client :=
  {multiLoaded with
    issued := ⟨4,by decide⟩
    next_slot := two
    history := ⟨[{laterFrame with slot := zero}, {frame with slot := one, stamp := {stamp with token := t%"t2", expires := ⟨⟨2,by decide⟩,⟨0,by decide⟩⟩}}], by decide⟩}
def evictStillLive := client.Client.evict_expired twoEraClient ⟨⟨3,by decide⟩,⟨0,by decide⟩⟩
def evictBothExpired := client.Client.evict_expired twoEraClient ⟨⟨5,by decide⟩,⟨0,by decide⟩⟩
def retainOne := client.Client.retain_slots twoEraClient ⟨1,by decide⟩
def retainZero := client.Client.retain_slots twoEraClient ⟨0,by decide⟩
kernel_reduction evict_keeps_live_prefix : evictStillLive = .ok (⟨0,by decide⟩, twoEraClient)
kernel_reduction evict_drops_expired_all : evictBothExpired = .ok (⟨2,by decide⟩, {twoEraClient with history := ⟨[],by decide⟩})
kernel_reduction retain_one_drops_oldest : retainOne = .ok (⟨1,by decide⟩,
  {twoEraClient with history := ⟨[{frame with slot := one, stamp := {stamp with token := t%"t2", expires := ⟨⟨2,by decide⟩,⟨0,by decide⟩⟩}}],by decide⟩})
kernel_reduction retain_zero_keeps_floor : retainZero = .ok (⟨2,by decide⟩, {twoEraClient with history := ⟨[],by decide⟩})

/-! Advice, compaction, and eviction edge reductions on `Suite.expected`. -/
def companyA : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def teamB : name.Name := ⟨t%"companies/A/teams/B",⟨[t%"companies",t%"A",t%"teams",t%"B"],by decide⟩⟩
def teamC : name.Name := ⟨t%"companies/A/teams/C",⟨[t%"companies",t%"A",t%"teams",t%"C"],by decide⟩⟩
def teamD : name.Name := ⟨t%"companies/A/teams/D",⟨[t%"companies",t%"A",t%"teams",t%"D"],by decide⟩⟩
def widget1 : name.Name := ⟨t%"companies/A/teams/B/widgets/W1",⟨[t%"companies",t%"A",t%"teams",t%"B",t%"widgets",t%"W1"],by decide⟩⟩
def widget2 : name.Name := ⟨t%"companies/A/teams/C/widgets/W2",⟨[t%"companies",t%"A",t%"teams",t%"C",t%"widgets",t%"W2"],by decide⟩⟩
def ts (n : Nat) : freshness.Timestamp := ⟨UScalar.hcast .I64 (UScalar.wrap .U64 n),⟨0,by decide⟩⟩
def advStamp (tok : Str) (exp : Nat) : context.Stamp :=
  ⟨t%"widgets.example",t%"\"d\"",t%"a",tok,ts exp⟩
def ksInspect : context.KeySet := ⟨⟨1,by decide⟩,⟨[t%"widgets.compare",t%"widgets.inspect"],by decide⟩⟩
def ksList : context.KeySet := ⟨⟨2,by decide⟩,⟨[t%"widgets.list"],by decide⟩⟩
def grp (sc : name.Name) (ks : Std.I32) (kind : context.Kind) : context.Group :=
  ⟨.Resource sc,ks,kind,⟨[],by decide⟩⟩
def ctxOf (anc : name.Name) (ks : Std.I32) (kind : context.Kind) : context.Context :=
  ⟨anc,⟨[anc],by simp only [List.length_cons, List.length_nil]; decide⟩,
    ⟨[grp anc ks kind],by simp only [List.length_cons, List.length_nil]; decide⟩,false⟩
def advResp (tok : Str) (exp : Nat) (prof : context.Profile) (sets : Slice context.KeySet)
    (ctxs : Slice context.Context) : context.Response :=
  ⟨advStamp tok exp,prof,sets,ctxs,⟨0,by decide⟩⟩
def deliver (c : client.Client) (anc : name.Name) (prof : context.Profile) (r : context.Response) (when : Nat) :
    Result (client.Receipt × client.Client) := do
  let (s, c1) ← client.Client.dispatch c ⟨[anc],by simp only [List.length_cons, List.length_nil]; decide⟩ prof
  match s with
  | .Err _ => return (.Ignored, c1)
  | .Ok (_, tk) => client.Client.receive c1 tk r (ts when)
def inspectCall : request.Call :=
  ⟨t%"suite.v1.WidgetService/InspectWidget",.Protobuf,
    b%"\x12\x20\x0a\x1ecompanies/A/teams/B/widgets/W1\x1a\x1ecompanies/A/teams/C/widgets/W2"⟩
def advStart : client.Client :=
  ⟨Suite.expected,session,.Multi,zero,zero,zero,none,none,none,⟨[],by decide⟩⟩
def setsInspect : Slice context.KeySet := ⟨[ksInspect],by decide⟩
def setsList : Slice context.KeySet := ⟨[ksList],by decide⟩
def noCtxs : Slice context.Context := ⟨[],by decide⟩

/-- Empty round-trip `T1(A) -> T2([]) -> T1([]) -> T1(B)` yields `Offer::Atomic(Unloaded)`
    across separated slots 0 and 3, and follow-on `T1(C)` shares slot 3. -/
def emptyRoundTripOffer : Result (core.result.Result client.Offer client.Unavailable × Option Std.U64 × Std.U64) := do
  let (_, c1) ← deliver advStart teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsInspect ⟨[ctxOf teamB ⟨1,by decide⟩ .Allow],by decide⟩) 1
  let (_, c2) ← deliver c1 teamB .ScopedClaims (advResp t%"T2" 5 .ScopedClaims ⟨[],by decide⟩ noCtxs) 1
  let (_, c3) ← deliver c2 teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims ⟨[],by decide⟩ noCtxs) 1
  let (_, c4) ← deliver c3 teamC .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsInspect ⟨[ctxOf teamC ⟨1,by decide⟩ .Allow],by decide⟩) 1
  let adv ← client.Client.at c4 (ts 1)
  let offered ← client.Advice.offer adv inspectCall .Unrestricted
  let (_, c5) ← deliver c4 teamD .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsInspect ⟨[ctxOf teamD ⟨1,by decide⟩ .Allow],by decide⟩) 1
  let slotC := c5.history.val.getLast?.map (·.slot)
  return (offered, slotC, c5.next_slot)
kernel_reduction empty_round_trip_offer :
  emptyRoundTripOffer = .ok (.Ok (.Atomic .Unloaded), some three, ⟨4,by decide⟩)

/-- Consecutive same-token empty reply `T1(A) -> T1([]) -> T1(B)` shares slot 0
    and offers `Allow` on the two-check call. -/
def sameTokenEmptyOffer : Result (core.result.Result client.Offer client.Unavailable × Std.U64) := do
  let (_, c1) ← deliver advStart teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsInspect ⟨[ctxOf teamB ⟨1,by decide⟩ .Allow],by decide⟩) 1
  let (_, c2) ← deliver c1 teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims ⟨[],by decide⟩ noCtxs) 1
  let (_, c3) ← deliver c2 teamC .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsInspect ⟨[ctxOf teamC ⟨1,by decide⟩ .Allow],by decide⟩) 1
  let adv ← client.Client.at c3 (ts 1)
  let offered ← client.Advice.offer adv inspectCall .Unrestricted
  return (offered, c3.next_slot)
kernel_reduction same_token_empty_reply_offer :
  sameTokenEmptyOffer = .ok (.Ok (.Atomic .Allow), one)

/-- Cold-start empty reply `T1([]) -> T1(A)` sets `floor = some T1`, installs `A` at slot 1, and leaves `next_slot = 2`. -/
def coldStartEmpty : Result (Option Str × Option Std.U64 × Std.U64) := do
  let (_, c1) ← deliver advStart teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims ⟨[],by decide⟩ noCtxs) 1
  let (_, c2) ← deliver c1 teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf teamB ⟨2,by decide⟩ .Allow],by decide⟩) 1
  return (c2.floor, c2.history.val.getLast?.map (·.slot), c2.next_slot)
kernel_reduction cold_start_empty_reply :
  coldStartEmpty = .ok (some t%"T1", some one, two)

/-- Expired disjoint tail behind a live older slot blocks prefix eviction (`0`) and
    returns `allowed_keys = none` at the tail's target (no revival of slot 0). -/
def expiredDisjointTail : Result (Std.Usize × Option (alloc.vec.Vec Str)) := do
  let (_, c1) ← deliver advStart teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf teamB ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (_, c2) ← deliver c1 teamC .ScopedClaims (advResp t%"T2" 2 .ScopedClaims setsList ⟨[ctxOf teamC ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (ev, c3) ← client.Client.evict_expired c2 (ts 3)
  let adv ← client.Client.at c3 (ts 3)
  let ks ← client.Advice.allowed_keys adv teamC
  return (ev, ks)
kernel_reduction expired_disjoint_tail :
  expiredDisjointTail = .ok (⟨0,by decide⟩, none)

/-- Same-slot mixed expiry conflict: live ALLOW at `companyA` + expired DENY at `teamB`
    in slot 0 blocks prefix eviction (`0`) and yields `(Unloaded, some 0)`. -/
def mixedExpiryConflict : Result (Std.Usize × (client.Verdict × Option Std.U64)) := do
  let (_, c1) ← deliver advStart companyA .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf companyA ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (_, c2) ← deliver c1 teamB .ScopedClaims (advResp t%"T1" 2 .ScopedClaims setsList ⟨[ctxOf teamB ⟨2,by decide⟩ .Deny],by decide⟩) 1
  let (ev, c3) ← client.Client.evict_expired c2 (ts 3)
  let adv ← client.Client.at c3 (ts 3)
  let v ← client.Advice.evaluate_key adv t%"widgets.list" teamB (ts 3) .ScopedClaims
  return (ev, v)
kernel_reduction same_slot_mixed_expiry_conflict :
  mixedExpiryConflict = .ok (⟨0,by decide⟩, (.Unloaded, some zero))

/-- Compaction boundaries: covering anchor drops older frames; same-slot sibling refresh
    keeps sibling and preserves same-slot conflict (`Unloaded`). -/
def compactionBounds : Result (Nat × Nat × (client.Verdict × Option Std.U64)) := do
  let (_, c1) ← deliver advStart teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf teamB ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (_, c2) ← deliver c1 teamC .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf teamC ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (_, c3) ← deliver c2 teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf teamB ⟨2,by decide⟩ .Deny],by decide⟩) 1
  let sibLen := c3.history.val.length
  let (_, c4) ← deliver c3 companyA .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf companyA ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (_, c5) ← deliver c4 teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf teamB ⟨2,by decide⟩ .Deny],by decide⟩) 1
  let adv ← client.Client.at c5 (ts 1)
  let v ← client.Advice.evaluate_key adv t%"widgets.list" teamB (ts 1) .ScopedClaims
  let (_, c6) ← deliver c5 companyA .ScopedClaims (advResp t%"T2" 5 .ScopedClaims setsList ⟨[ctxOf companyA ⟨2,by decide⟩ .Allow],by decide⟩) 1
  return (sibLen, c6.history.val.length, v)
kernel_reduction compaction_boundaries :
  compactionBounds = .ok (2, 1, (.Unloaded, some zero))

/-- Whole-slot `retain_slots(1)` / `(0)` keeps floor, counters, and allows an
    in-flight ticket issued before eviction to deliver at `next_slot` (not `0`). -/
def retainKeepsTickets : Result (Std.Usize × Std.Usize × client.Receipt × Option Str × Option Std.U64 × Std.U64) := do
  let (_, c1) ← deliver advStart teamB .ScopedClaims (advResp t%"T1" 5 .ScopedClaims setsList ⟨[ctxOf teamB ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (_, c2) ← deliver c1 teamC .ScopedClaims (advResp t%"T2" 5 .ScopedClaims setsList ⟨[ctxOf teamC ⟨2,by decide⟩ .Allow],by decide⟩) 1
  let (sInf, c3) ← client.Client.dispatch c2 ⟨[teamD],by decide⟩ .ScopedClaims
  match sInf with
  | .Err _ => return (⟨0,by decide⟩, ⟨0,by decide⟩, .Ignored, none, none, zero)
  | .Ok (_, tInf) =>
    let (r1, c4) ← client.Client.retain_slots c3 ⟨1,by decide⟩
    let (r0, c5) ← client.Client.retain_slots c4 ⟨0,by decide⟩
    let (rec_, c6) ← client.Client.receive c5 tInf (advResp t%"T2" 5 .ScopedClaims setsList ⟨[ctxOf teamD ⟨2,by decide⟩ .Allow],by decide⟩) (ts 1)
    return (r1, r0, rec_, c6.floor, c6.history.val.getLast?.map (·.slot), c6.next_slot)
kernel_reduction retain_keeps_tickets :
  retainKeepsTickets = .ok (⟨1,by decide⟩, ⟨1,by decide⟩, accepted, some t%"T2", some two, three)

#print axioms latest_only
#print axioms stale_floor
#print axioms same_snapshot
#print axioms single_endings
#print axioms multi_endings
#print axioms exhausted_checked
#print axioms switched_checked
#print axioms gap_and_compact
#print axioms empty_round_trip
#print axioms evict_keeps_live_prefix
#print axioms evict_drops_expired_all
#print axioms retain_one_drops_oldest
#print axioms retain_zero_keeps_floor
#print axioms empty_round_trip_offer
#print axioms same_token_empty_reply_offer
#print axioms cold_start_empty_reply
#print axioms expired_disjoint_tail
#print axioms same_slot_mixed_expiry_conflict
#print axioms compaction_boundaries
#print axioms retain_keeps_tickets
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``single,``multi,``matching,``endings,``exhausted,``switched,``gapSequence,``emptyRoundTrip,
    ``evictStillLive,``evictBothExpired,``retainOne,``retainZero,
    ``emptyRoundTripOffer,``sameTokenEmptyOffer,``coldStartEmpty,
    ``expiredDisjointTail,``mixedExpiryConflict,``compactionBounds,``retainKeepsTickets])
#reduce (implicits := true) single
#reduce (implicits := true) multi
#reduce (implicits := true) matching
#reduce (implicits := true) endings waiting .Single
#reduce (implicits := true) endings multiWait .Multi
#reduce (implicits := true) exhausted
#reduce (implicits := true) switched
#reduce (implicits := true) gapSequence
#reduce (implicits := true) emptyRoundTrip
#reduce (implicits := true) evictStillLive
#reduce (implicits := true) evictBothExpired
#reduce (implicits := true) retainOne
#reduce (implicits := true) retainZero
#reduce (implicits := true) emptyRoundTripOffer
#reduce (implicits := true) sameTokenEmptyOffer
#reduce (implicits := true) coldStartEmpty
#reduce (implicits := true) expiredDisjointTail
#reduce (implicits := true) mixedExpiryConflict
#reduce (implicits := true) compactionBounds
#reduce (implicits := true) retainKeepsTickets
end ClientHistoryCheck
