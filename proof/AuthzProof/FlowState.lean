module
public import AuthzProof.Dispatch
public import AuthzProof.FailedRequests
public import AuthzProof.PlanNames

/-! Representation of a live handler continuation. An item number always
    names its original request slot. The effect vector is provisional,
    not a list of actions the host is yet allowed to perform. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement

structure CheckInput (c : request.Check) : Prop where
  text : Utf8Valid c.supplied.bytes.val
  bytes : c.supplied.bytes.val.length ≤ Storage.userEnd
  key : c.reported.bytes.val.length ≤ Storage.userEnd
  name : ∀ n, c.address = .Concrete n → Canonical n
  wild : ∀ p, c.address = .Wildcard p → PlanNames.Shown p
  absent : ∀ n, c.hidden = some (.Concrete n) → Canonical n
  gone : ∀ ps, c.address = .Missing ps → c.missing = true

def InSlot (n : Nat) (item : Option Std.Usize) :=
  ∀ i, item = some i → i.val < n

structure TaskSlots (n : Nat) (task : server.flow.Task) : Prop where
  needs : ∀ need ∈ task.needs.val, InSlot n need.item
  destination : ∀ p id ps item, task.work = .Destination p id ps item → InSlot n item
  named : ∀ p id ps item, task.work = .Destination p id ps item → Canonical p

/-- What one call can hold in memory: its alerts, and the reads it waits for. -/
def AlertMax := Storage.userEnd + Storage.userEnd
def TaskMax := Storage.userEnd + Storage.userEnd + Storage.userEnd

theorem call_room : TaskMax + AlertMax + 1 < UScalarTy.Usize.size := by decide

/-- Every parent chosen so far is a real name. -/
def KnownParents (ps : Option (alloc.vec.Vec name.Name)) : Prop := ∀ names, ps = some names → ∀ n ∈ names.val, Canonical n

structure Aligned (p : Pending) : Prop where
  order : p.verdicts.val.length = p.statuses.val.length
  effects : p.statuses.val = [] ∨ p.effects.val.length = p.statuses.val.length
  tasks : ∀ task ∈ p.tasks.val, TaskSlots p.statuses.val.length task

theorem CheckInput.denial {c} (input : CheckInput c) (domain : Str) :
    Gives Eq (server.check_denial domain c) (Denial.ForCheck domain c) :=
  Denial.for_check _ _ input.text input.key input.bytes

end AuthzProof.Enforcement
