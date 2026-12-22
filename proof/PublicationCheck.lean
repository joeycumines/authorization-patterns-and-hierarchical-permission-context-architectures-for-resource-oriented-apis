import Suite.Catalog

/-! Whole-policy publication. Exercise an accepted assignment, a rejected
    replacement, revocation and overflow on the same catalog. Compare the
    complete result *and* all the state, including the private revision. -/
open Aeneas.Bounded authz policy.document
namespace PublicationCheck
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 300000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 4000000

def empty : Policy :=
  ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,
    ⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
def company : name.Name := ⟨t%"companies/A",⟨[t%"companies",t%"A"],by decide⟩⟩
def grant : policy.Grant := ⟨company,.Selectors ⟨[⟨.Exact Suite.widgetType,.Class .Read⟩],by decide⟩,
  .Permit,.Unrestricted,none,false,false⟩
def active : Policy := {empty with bindings := ⟨[⟨.Subject t%"alice",grant⟩],by decide⟩}
def forbidden : Policy := {empty with bindings :=
  ⟨[⟨.Subject t%"alice",{grant with effect := .Forbid}⟩],by decide⟩}
def initial : store.Store := ⟨Suite.expected,empty,⟨0,by decide⟩,.Direct⟩
def published : store.Store := ⟨Suite.expected,active,⟨1,by decide⟩,.Direct⟩
def revoked : store.Store := ⟨Suite.expected,empty,⟨2,by decide⟩,.Direct⟩
def full : store.Store := ⟨Suite.expected,active,⟨18446744073709551615,by decide⟩,.Direct⟩

abbrev Reply := core.result.Result Std.U64 policy.expand.PolicyError
abbrev ResultState := Reply × store.Store
def edits : Result (core.result.Result (store.Store × List ResultState) policy.expand.PolicyError) := do
  match ← store.Store.new Suite.expected (← Policy.new) .Direct with
  | .Err e => return .Err e
  | .Ok start =>
    let proposal ← Policy.assign_subject (← Policy.new) t%"alice" grant
    let (added,s) ← store.Store.replace start proposal
    let (blocked,t) ← store.Store.replace s forbidden
    let (removed,u) ← store.Store.replace t empty
    return .Ok (start,[(added,s),(blocked,t),(removed,u)])
def overflow := store.Store.replace full empty
kernel_reduction history : edits =
  .ok (.Ok (initial,[(.Ok ⟨1,by decide⟩,published),(.Err .NotAdditive,published),
    (.Ok ⟨2,by decide⟩,revoked)]))
kernel_reduction no_wrap : overflow = .ok (.Err .Capacity,full)
#print axioms history
#print axioms no_wrap
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``edits,``overflow])
#reduce (implicits := true) edits
#reduce (implicits := true) overflow
end PublicationCheck
