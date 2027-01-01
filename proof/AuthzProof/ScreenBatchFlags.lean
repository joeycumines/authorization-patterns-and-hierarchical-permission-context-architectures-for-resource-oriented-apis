module
public import AuthzProof.PolicyGeometry

@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Grants

def IsBatch (m : descriptor.Method) (plan : request.Plan) : Prop :=
  plan.items.val ≠ [] ∨ m.batch ≠ none

theorem is_batch (m : descriptor.Method) (plan : request.Plan) :
    Tests (server.is_batch m plan) (IsBatch m plan) := by
  by_cases items : plan.items.val = []
  · have none : alloc.vec.Vec.is_empty plan.items = .ok true :=
      alloc.vec.Vec.is_empty_eq_ok_true_iff.mpr (by simpa using items)
    cases batch : m.batch <;>
      simp [Tests, server.is_batch, IsBatch, none, items, batch, core.option.Option.is_some]
  · have someItems : alloc.vec.Vec.is_empty plan.items = .ok false :=
      alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr (by simpa using List.length_pos_iff.mpr items)
    exact ⟨true, by simp [server.is_batch, someItems], by simp [IsBatch, items]⟩

def IsPartial (m : descriptor.Method) (plan : request.Plan) : Prop :=
  plan.partial = true ∧ ∃ b, m.batch = some b ∧ b.partial ≠ .Never

theorem is_partial (m : descriptor.Method) (plan : request.Plan) :
    Tests (server.is_partial m plan) (IsPartial m plan) := by
  cases wanted : plan.partial <;> cases batch : m.batch <;>
    simp [Tests, server.is_partial, IsPartial, wanted, batch]
  rename_i b
  cases mode : b.partial <;> simp [mode]

def IsMalformed (plan : request.Plan) : Prop :=
  plan.invalid = true ∨ plan.target = some .Unbound

theorem is_malformed (plan : request.Plan) :
    Tests (server.is_malformed plan) (IsMalformed plan) := by
  cases invalid : plan.invalid <;> cases target : plan.target <;>
    simp [Tests, server.is_malformed, IsMalformed, invalid, target]
  rename_i a
  cases a <;> simp

/-- A supplied name led nowhere. Its parent can still be known. -/
def HasMissing (cs : List request.Check) : Prop :=
  ∃ c ∈ cs, c.missing = true

theorem has_missing (cs : Slice request.Check) :
    Tests (server.has_missing cs) (HasMissing cs.val) := by
  unfold server.has_missing server.has_missing_loop HasMissing
  rw [into_iter_eq_ok, bind_ok]
  refine Scan.any server.has_missing_loop.body (fun c => c.missing = true) rfl ?_ cs.val
  intro c rest
  cases missing : c.missing <;> simp [server.has_missing_loop.body, missing]

/-- A row that the call or the item names is missing. A name that leads somewhere the caller may not see is not. -/
def NamesNothing (target : Option request.Address) (cs : List request.Check) : Prop :=
  (∃ ranges, target = some (.Missing ranges)) ∨ HasMissing cs

theorem names_nothing (target : Option request.Address) (cs : Slice request.Check) :
    Tests (server.flow.names_nothing target cs) (NamesNothing target cs.val) := by
  obtain ⟨b, run, means⟩ := has_missing cs
  unfold server.flow.names_nothing NamesNothing
  cases target with
  | none => exact ⟨b, run, by simp [means]⟩
  | some a => cases a <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨b, run, by simp [means]⟩

def CheckUnbound (c : request.Check) : Prop := c.address = .Unbound

def ItemUnbound (item : request.Item) : Prop :=
  item.address = some .Unbound ∨ ∃ c ∈ item.checks.val, CheckUnbound c

theorem item_unbound (item : request.Item) :
    Tests (server.item_unbound item) (ItemUnbound item) := by
  have scan := Scan.any server.item_unbound_loop.body CheckUnbound rfl
    (by
      intro c rest
      cases addr : c.address <;> simp [server.item_unbound_loop.body, CheckUnbound, addr]) item.checks.val
  have unnamed : Tests (request.Item.is_unnamed item) (item.address = some .Unbound) := by
    cases addr : item.address with
    | none => exact ⟨false, by simp [request.Item.is_unnamed, addr], by simp⟩
    | some a => cases a <;> simp [request.Item.is_unnamed, addr, Tests]
  obtain ⟨b, run, spec⟩ := unnamed
  cases b
  · simp only [server.item_unbound, server.item_unbound_loop, run, bind_ok, Bool.false_eq_true, ite_false,
      alloc.vec.Vec.deref_eq, iter_eq_ok]
    exact Tests.same scan (by simp [ItemUnbound, ← spec])
  · exact ⟨true, by simp [server.item_unbound, run], by simp [ItemUnbound, ← spec]⟩

#print axioms is_batch
#print axioms is_partial
#print axioms is_malformed
#print axioms names_nothing
end AuthzProof.Enforcement
