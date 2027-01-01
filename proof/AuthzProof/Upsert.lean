module
public import AuthzProof.FlowState
public import AuthzProof.Action

/-! §4.2, §4.3. A call, or an item of a batch, that names a resource which it creates if there is none. That resource need not exist. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants Gives

def ItemUpserts (plan : request.Plan) (i : Std.Usize) : Prop :=
  Pick (∃ it, plan.items.val[i.val]? = some it ∧ it.address = none)
    (fun _ => ∃ it, plan.items.val[i.val]? = some it ∧ DeclaresUpsert it.checks)
    (fun _ => ∃ write, plan.writes.val[i.val]? = some write ∧ write.upsert = true) ()

/-- To a delete, `allow_missing` means another thing. -/
def Upserts (p : Pending) : Option Std.Usize → Prop
  | none => p.allow_missing = true ∧ p.kind ≠ .Delete
  | some i => ∃ plan, p.plan = some plan ∧ ItemUpserts plan i

private theorem not_delete (k : server.ReadKind) :
    core.cmp.PartialEq.ne.trait_default server.ReadKind.Insts.CoreCmpPartialEqReadKind k .Delete =
      .ok (match k with | .Delete => false | _ => true) := by cases k <;> rfl

theorem item_upserts (plan : request.Plan) (i : Std.Usize) : Tests (server.flow.item_upserts plan i) (ItemUpserts plan i) := by
  have write : Tests (do
      let writes ← request.Plan.impl.writes plan
      let n := Slice.len writes
      if i < n then do
        let ws ← Slice.index_usize writes i
        request.WriteSelection.impl.upsert ws
      else Result.ok false) (∃ write, plan.writes.val[i.val]? = some write ∧ write.upsert = true) := by
    by_cases lt : i.val < plan.writes.val.length
    · have more : i < Slice.len plan.writes := by change i.val < (Slice.len plan.writes).val; simpa
      simp [Tests, request.Plan.impl.writes, Vec.deref_eq, request.WriteSelection.impl.upsert,
        more, Slice.index_usize_of_lt plan.writes i lt, List.getElem?_eq_getElem lt]
    · have stop : ¬ i < Slice.len plan.writes := by
        change ¬ i.val < (Slice.len plan.writes).val
        simpa only [Slice.len_val] using lt
      simp [Tests, request.Plan.impl.writes, Vec.deref_eq, stop,
        List.getElem?_eq_none (Nat.le_of_not_gt lt)]
  unfold server.flow.item_upserts ItemUpserts
  by_cases here : i.val < plan.items.val.length
  · have more : i < Vec.len plan.items := by change i.val < (Vec.len plan.items).val; simpa
    simp only [more, ite_true, Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt plan.items i here, bind_ok]
    cases address : plan.items.val[i.val].address with
    | none =>
      obtain ⟨b, run, means⟩ := declares_upsert plan.items.val[i.val].checks
      exact ⟨b, by simpa [address, core.option.Option.is_none] using run, by
        simp [means, Pick, List.getElem?_eq_getElem here, address]⟩
    | some a =>
      obtain ⟨b, run, means⟩ := write
      exact ⟨b, by simpa [address, core.option.Option.is_none] using run, by
        simp [means, Pick, List.getElem?_eq_getElem here, address]⟩
  · have stop : ¬ i < Vec.len plan.items := by
      change ¬ i.val < (Vec.len plan.items).val; simpa using here
    obtain ⟨b, run, means⟩ := write
    refine ⟨b, by simpa [stop] using run, ?_⟩
    simp [means, Pick, List.getElem?_eq_none (Nat.le_of_not_gt here)]

theorem upserts (p : Pending) (item : Option Std.Usize) :
    Tests (Pending.upsert p item) (Upserts p item) := by
  unfold Pending.upsert Upserts
  cases item with
  | none =>
    dsimp only
    rw [not_delete]
    cases p.allow_missing <;> cases p.kind <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩
  | some i =>
    cases selected : p.plan with
    | none => exact ⟨false, rfl, by simp⟩
    | some plan =>
      obtain ⟨b, run, means⟩ := item_upserts plan i
      exact ⟨b, run, by simp [means]⟩

#print axioms upserts
end AuthzProof.Enforcement
