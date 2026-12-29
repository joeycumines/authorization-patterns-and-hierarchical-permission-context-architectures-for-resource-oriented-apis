import ContextWireCheck

/-! §§3.8, 4.4. What a client does with a reply it may not use. The client holds one
    root answer and has asked again. A single-snapshot client drops what it held. A
    multi-snapshot client keeps it. A stateless root reading holds nothing. -/
open Aeneas.Bounded authz Suite ContextWire
namespace RejectedReplyCheck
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
def time (nanos : Std.U32) : freshness.Timestamp := ⟨⟨1,by decide⟩,nanos⟩
/-- The reply expires at one second and one nanosecond. -/
def before := time ⟨0,by decide⟩
def expiry := time ⟨1,by decide⟩
def n (k : Nat) : Std.Usize := UScalar.wrap .Usize k
def frame : client.Frame := ⟨⟨0,by decide⟩,stamp,.GrantShaped,⟨[⟨root,⟨[],by decide⟩⟩],by decide⟩⟩
def holding (mode : client.Retention) : client.Client :=
  {catalog := catalog, session := t%"session", retention := mode
   issued := ⟨1,by decide⟩, invalid_through := ⟨0,by decide⟩, next_slot := ⟨1,by decide⟩
   subject := some t%"a", floor := some t%"t", loaded_etag := some t%"\"d\"", history := ⟨[frame],by decide⟩}

def cx : context.Context := ⟨root,roots,⟨[],by decide⟩,false⟩
/-- Each reply is wrong in one way. -/
def unusable : List (context.Response × freshness.Timestamp) := [
  ({response with stamp := {stamp with service := t%"other"}},before),
  ({response with profile := .ScopedClaims},before),
  (response,expiry),
  ({response with stamp := {stamp with token := t%""}},before),
  ({response with stamp := {stamp with subject := t%""}},before),
  ({response with stamp := {stamp with descriptor_etag := t%""}},before),
  ({response with contexts := ⟨[cx,cx],by decide⟩},before),
  ({response with discarded := n 4096},before)]
def reasons : List client.Rejection :=
  [.WrongService,.WrongProfile,.Expired,.Malformed,.Malformed,.Malformed,.Malformed,.Malformed]
/-- Usable replies that do not prove the whole root: something was left out. -/
def partialReplies : List (context.Response × freshness.Timestamp) := [
  ({response with contexts := ⟨[{cx with descendants_omitted := true}],by decide⟩},before),
  ({response with discarded := n 4095},before)]

def deliver (mode : client.Retention) (reply : context.Response × freshness.Timestamp) :
    Result (Option (client.Receipt × client.Client)) := do
  let (sent,waiting) ← client.Client.dispatch_root (holding mode)
  match sent with
  | .Err _ => return none
  | .Ok (_,ticket) => return some (← client.Client.receive waiting ticket reply.1 reply.2)

def waiting (mode : client.Retention) := {holding mode with issued := ⟨2,by decide⟩}
def dropped := {waiting .Single with invalid_through := ⟨2,by decide⟩,history := ⟨[],by decide⟩}
def both := waiting .Multi

kernel_reduction single_drops : unusable.mapM (deliver .Single) =
  .ok (reasons.map fun why => some (.Cleared why,dropped))
kernel_reduction multi_keeps : unusable.mapM (deliver .Multi) =
  .ok (reasons.map fun why => some (.Rejected why,waiting .Multi))
kernel_reduction single_needs_all : partialReplies.mapM (deliver .Single) =
  .ok [some (.Incomplete (n 0),dropped),some (.Incomplete (n 4095),dropped)]
kernel_reduction multi_takes_part : partialReplies.mapM (deliver .Multi) =
  .ok [some (.Accepted .None (n 0),both),some (.Accepted .None (n 4095),both)]

/-- Another subject's reply replaces everything held for the first. -/
def bob := {stamp with subject := t%"b"}
def switched := deliver .Multi ({response with stamp := bob},before)
kernel_reduction subject_switched : switched = .ok (some (.Accepted .None (n 0),{waiting .Multi with
  invalid_through := ⟨2,by decide⟩, next_slot := ⟨2,by decide⟩, subject := some t%"b",
  history := ⟨[{frame with slot := ⟨1,by decide⟩, stamp := bob}],by decide⟩}))

/-- A changed tag is reported only for a reply that is used. -/
def read (reply : context.Response × freshness.Timestamp) :=
  client.Catalog.root_snapshot catalog reply.1 (some t%"\"new\"") reply.2
def nothing (now : freshness.Timestamp) (discarded : Std.Usize) : client.RootSnapshot :=
  ⟨catalog,⟨[],by decide⟩,now,.None,discarded⟩
kernel_reduction root_refused : unusable.mapM read =
  .ok (unusable.map fun reply => nothing reply.2 (n 0))
kernel_reduction root_partial : partialReplies.mapM read = .ok [nothing before (n 0),nothing before (n 4095)]
kernel_reduction root_used : read (response,before) =
  .ok ⟨catalog,⟨[frame],by decide⟩,before,.RefreshDescriptors,n 0⟩
/-- Descriptors without one API service name cannot say whose reply this is. -/
def nameless := client.Catalog.root_snapshot {catalog with service := none} response none before
kernel_reduction root_nameless : nameless =
  .ok {nothing before (n 0) with catalog := {catalog with service := none}}

def results := (unusable.mapM (deliver .Single),unusable.mapM (deliver .Multi),
  partialReplies.mapM (deliver .Single),partialReplies.mapM (deliver .Multi),
  switched,
  unusable.mapM read,partialReplies.mapM read,read (response,before),nameless)

#print axioms single_drops
#print axioms multi_keeps
#print axioms single_needs_all
#print axioms multi_takes_part
#print axioms subject_switched
#print axioms root_refused
#print axioms root_partial
#print axioms root_used
#print axioms root_nameless
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``results])
#reduce (implicits := true) results
end RejectedReplyCheck
