import Suite.Catalog
import Suite.Etag

/-! §§4.2, 4.4. A client reads its own descriptors. It says which it loaded, takes a newer
    bundle in place, and keeps its sign-in, freshness floor and dispatch counter when it
    does. An empty tag, unreadable bytes and another service's catalog change nothing. -/
open Aeneas.Bounded authz
namespace ClientDescriptorsCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def bytes : Slice Std.U8 := ⟨suiteDescriptors,by decide +kernel⟩
def service := t%"suite.v1.WidgetService"
def session := t%"session"
def tags := descriptor.extensions.AuthzExtensions.REFERENCE
def zero : Std.U64 := ⟨0,by decide⟩
def two : Std.U64 := ⟨2,by decide⟩
def one : Std.U64 := ⟨1,by decide⟩

abbrev Update := core.result.Result Unit client.ClientError × client.Client
structure Seen where
  unread : core.result.Result client.Client client.ClientError
  signedOut : core.result.Result client.Client client.ClientError
  tag : Option Str
  subject : Option Str
  untagged : Update
  garbled : Update
  foreign : Update
  replaced : Update
  renewed : Update
  subjectAfter : Option Str
inductive Outcome where
  | none (e : client.ClientError)
  | untagged (e : client.ClientError)
  | seen (s : Seen)

/-- A catalog for some other service. -/
def other : descriptor.Catalog := { Suite.expected with service := some t%"other.example" }

/-- Midway through a sign-in: a subject, a floor and one fetch in flight. -/
def midway (c : client.Client) : client.Client :=
  { c with subject := some t%"alice", floor := some t%"t1", issued := two, invalid_through := one }

def load (data : Slice Std.U8) (name : Str) := client.Client.from_descriptors data t%"suite.v1.WidgetService" tags .FieldGuards name .Single
def run : Result Outcome := do
  match ← load bytes session with
  | .Err e => return .none e
  | .Ok start =>
  match ← client.Client.with_etag start Suite.expectedTag with
  | .Err e => return .untagged e
  | .Ok loaded =>
  let held := midway loaded
  let replaced ← client.Client.refresh_catalog held Suite.expected t%"\"next\""
  return .seen {
    unread := ← load b%"\xff" session
    signedOut := ← load bytes t%""
    tag := ← client.Client.impl.loaded_etag loaded
    subject := ← client.Client.subject_context loaded
    untagged := ← client.Client.refresh_descriptors held bytes service tags .FieldGuards t%""
    garbled := ← client.Client.refresh_descriptors held b%"\xff" service tags .FieldGuards t%"\"next\""
    foreign := ← client.Client.refresh_catalog held other t%"\"next\""
    replaced := replaced
    renewed := ← client.Client.refresh_descriptors held bytes service tags .FieldGuards t%"\"next\""
    subjectAfter := ← client.Client.subject_context replaced.2 }

def start : client.Client := ⟨Suite.expected,session,.Single,zero,zero,zero,none,none,some Suite.expectedTag,⟨[],by decide⟩⟩
def next : client.Client := { midway start with invalid_through := two, loaded_etag := some t%"\"next\"" }
def answer : Outcome := .seen {
  unread := .Err (.Descriptors .MalformedDescriptor)
  signedOut := .Err .EmptySession
  tag := some Suite.expectedTag
  subject := none
  untagged := (.Err .EmptyEtag,midway start)
  garbled := (.Err (.Descriptors .MalformedDescriptor),midway start)
  foreign := (.Err .NoService,midway start)
  replaced := (.Ok (),next)
  renewed := (.Ok (),next)
  subjectAfter := some t%"alice" }

kernel_reduction descriptors : run = .ok answer

#print axioms descriptors
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``run,``answer])
#reduce (implicits := true) run
end ClientDescriptorsCheck
