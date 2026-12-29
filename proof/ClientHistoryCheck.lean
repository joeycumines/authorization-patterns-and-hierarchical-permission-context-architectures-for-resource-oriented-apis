import ContextWireCheck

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
  ⟨catalog,session,mode,zero,zero,none,none,none,⟨[],by decide⟩⟩
def dispatched (mode : client.Retention) (number invalid : Std.U64) : client.Client :=
  {initial mode with issued := number, invalid_through := invalid}
def ticket (mode : client.Retention) (number : Std.U64) (floor : Option Str) : client.Ticket :=
  ⟨t%"s",session,number,.GrantShaped,floor,mode⟩
def installed (mode : client.Retention) (invalid : Std.U64) : client.Client :=
  {dispatched mode two invalid with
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
def merged := {multiLoaded with history := ⟨[frame,frame],by decide⟩}
def mergedWait := {merged with issued := three}
kernel_reduction same_snapshot : matching = .ok (.complete (initial .Multi)
  (.Ok (firstQuery,ticket .Multi one none),dispatched .Multi one zero)
  (.Err .DuplicateAnchor,dispatched .Multi one zero)
  (.Ok (firstQuery,ticket .Multi two none),dispatched .Multi two zero)
  (accepted,multiLoaded) (accepted,merged)
  (.Ok (query,ticket .Multi three (some t%"t")),mergedWait)
  (.Rejected .Malformed,mergedWait)
  {mergedWait with invalid_through := three,history := ⟨[],by decide⟩})

def maximum := {multiLoaded with issued := (⟨18446744073709551615,by decide⟩ : Std.U64)}
def exhausted := client.Client.dispatch_root maximum
kernel_reduction exhausted_checked : exhausted = .ok (.Err .GenerationExhausted,maximum)
def switched := client.Client.sign_in maximum t%"new"
kernel_reduction switched_checked : switched = .ok (.Ok (),
  {maximum with
    session := t%"new",invalid_through := ⟨18446744073709551615,by decide⟩
    subject := none,floor := none,history := ⟨[],by decide⟩})

#print axioms latest_only
#print axioms stale_floor
#print axioms same_snapshot
#print axioms exhausted_checked
#print axioms switched_checked
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``single,``multi,``matching,``exhausted,``switched])
#reduce (implicits := true) single
#reduce (implicits := true) multi
#reduce (implicits := true) matching
#reduce (implicits := true) exhausted
#reduce (implicits := true) switched
end ClientHistoryCheck
