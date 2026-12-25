module
public import AuthzProof.WriterShape
public import AuthzProof.GuardList
public import AuthzProof.SchemaExtent

/-! §4.5. Whether a write to a resource can need a guard checked: some writable path of it reaches one. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def HasGuard (s : Schema) (r : Resource) : Ans Bool → Prop :=
  Then (WriterShape s r) fun sh => Ok !(AllGuards sh.messages.val).isEmpty

theorem guard_room {s : Schema} {r sh} (valid : ShapeInput s r) (fields : SchemaTotalBound.schemaFields s ≤ 16777216)
    (built : WriterShape s r (.Ok sh)) : (AllGuards sh.messages.val).length ≤ 16777216 := by
  have := valid.linked.indexed
  exact Nat.le_trans (guard_count _) (Nat.le_trans (ShapeBound.shape_members (((shape_gives valid).iff _).mpr built)) fields)

theorem guarded_gives {s : Schema} {r} (valid : ShapeInput s r) (fields : SchemaTotalBound.schemaFields s ≤ 16777216) :
    Gives Eq (descriptor.field_guards.guarded s r) (HasGuard s r) := by
  unfold descriptor.field_guards.guarded HasGuard
  refine tries (shape_gives valid) (fun sh built => ?_) (by passes)
  obtain ⟨v,got,eq⟩ := guard_list sh (Nat.lt_of_le_of_lt (guard_room valid fields built) (by decide))
  refine known got ?_
  rw [← eq]
  refine known (show alloc.vec.Vec.is_empty v = .ok v.val.isEmpty from ?_) (ret rfl)
  cases h : v.val <;> simp [alloc.vec.Vec.is_empty,h]

theorem HasGuard.no {s r} (h : HasGuard s r (.Ok false)) : ∃ sh, WriterShape s r (.Ok sh) ∧ AllGuards sh.messages.val = [] := by
  obtain ⟨sh,built,eq⟩ := Then.ok h
  exact ⟨sh,built,by simpa [Ok] using eq⟩

#print axioms guarded_gives
end AuthzProof.SchemaRules
