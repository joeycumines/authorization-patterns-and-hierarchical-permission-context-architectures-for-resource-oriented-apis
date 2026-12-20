import AuthzProof.ClientHistory
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! §4.4. A refused duplicate preserves the first pending request.
An authoritative denial cancels it before the next fetch. A late response to the first
must leave the second pending. Include all replies and client states. -/
open Aeneas.Bounded authz
namespace ClientHistoryCheck
set_option Elab.async false
set_option maxRecDepth 10000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 500000

def service := (Str.ofBytes [83] (by decide) (by decide)).bytes
def session := (Str.ofBytes [65] (by decide) (by decide)).bytes
def catalog : descriptor.Catalog :=
  ⟨some service, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩
def root : name.Name := ⟨⟨[], by decide⟩⟩
def anchors : alloc.vec.Vec name.Name := ⟨[root], by decide⟩
def now : freshness.Timestamp := ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩
def response : context.Response :=
  ⟨⟨service,session,session,session,now⟩,.GrantShaped,⟨[],by decide⟩,⟨[],by decide⟩,⟨0,by decide⟩⟩
abbrev Fetch := AuthzProof.ClientHistory.Reply × client.Client
abbrev Received := client.Receipt × client.Client

def execution : Result (client.Client × Fetch × Fetch × client.Client × Fetch × Option Received) := do
  let initial ← client.Client.new catalog session .Multi
  let first ← client.Client.dispatch initial anchors .GrantShaped
  let refused ← client.Client.dispatch first.2 ⟨[root,root],by decide⟩ .GrantShaped
  let cleared ← client.Client.note_authoritative_denial refused.2 none
  let second ← client.Client.dispatch cleared anchors .GrantShaped
  match first.1 with
  | .Err _ => return (initial,first,refused,cleared,second,none)
  | .Ok (_,ticket) =>
    let receipt ← client.Client.receive second.2 ticket response now
    return (initial,first,refused,cleared,second,some receipt)

def initial : client.Client :=
  ⟨catalog,session,.Multi,⟨[],by decide⟩,false,none,none,none,⟨[],by decide⟩⟩
def pending (v : alloc.vec.Vec Std.U8) : client.Client :=
  {initial with generation := v, pending := true}
def one : alloc.vec.Vec Std.U8 := ⟨[⟨1,by decide⟩],by decide⟩
def two : alloc.vec.Vec Std.U8 := ⟨[⟨2,by decide⟩],by decide⟩
def sent (v : alloc.vec.Vec Std.U8) : Fetch :=
  (.Ok (⟨service,anchors,.GrantShaped,none⟩, ⟨service,session,v,.GrantShaped,none,false⟩),pending v)

kernel_reduction late :
    execution = .ok (initial,sent one,(.Err .DuplicateAnchor,pending one),
      {initial with generation := one},sent two,
      some (⟨false,false,.None,⟨0,by decide⟩⟩,pending two))

def carry := client.Client.dispatch (pending ⟨[⟨255,by decide⟩],by decide⟩) anchors .GrantShaped
kernel_reduction carry_checked :
    carry = .ok (sent ⟨[⟨1,by decide⟩,⟨0,by decide⟩],by decide⟩)

def maximum : client.Client :=
  pending (Str.ofBytes [31,255,255,255,255,255,255] (by decide) (by decide)).bytes
def exhausted := client.Client.dispatch maximum anchors .GrantShaped
kernel_reduction exhausted_checked :
    exhausted = .ok (.Err .GenerationExhausted,maximum)

def switched := client.Client.sign_in maximum service
kernel_reduction switched_checked :
    switched = .ok {maximum with session := service, pending := false}

#print axioms switched_checked
#print axioms late
#print axioms carry_checked
#print axioms exhausted_checked
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``execution, ``carry, ``exhausted, ``sent, ``switched,
    ``client.Client.refresh_catalog, ``client.Client.note_authoritative_denial])
#reduce execution
#reduce carry
#reduce exhausted
#reduce switched
end ClientHistoryCheck
