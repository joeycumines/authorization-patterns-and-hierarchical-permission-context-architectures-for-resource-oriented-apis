module
public import AuthzProof.SchemaRules

/-! The outer protobuf metamodel tolerates unknown fields. Inside a
    declaration a future field could add a check. Reject exactly the tags
    outside the reference message, including wrong wire types (§4.2). -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def Recognized (kind : descriptor.record.Annotation) (field : wire.Field) : Prop :=
  let n := field.number
  match kind, field.value with
  | .Service, .Bytes _ => n = tag 1 ∨ n = tag 3
  | .Service, .Varint _ => n = tag 2
  | .ImportedMethod, .Bytes _ => n = tag 1 ∨ n = tag 2
  | .ImportedMethod, .Varint _ => n = tag 3 ∨ n = tag 4
  | .Method, .Bytes _ => tag 1 ≤ n ∧ n ≤ tag 4
  | .Method, .Varint _ => n = tag 5
  | .Standard, .Bytes _ => n = tag 1
  | .Requirement, .Bytes _ => (tag 2 ≤ n ∧ n ≤ tag 6) ∨ n = tag 8
  | .Requirement, .Varint _ => n = tag 1 ∨ n = tag 7 ∨ n = tag 9
  | .Guard, .Bytes _ => n = tag 2
  | .Guard, .Varint _ => n = tag 1 ∨ n = tag 3
  | _, _ => False

def ClosedFields (kind : descriptor.record.Annotation) (r : Record) : Ans Unit → Prop :=
  Pick (∀ f ∈ r.fields.val, Recognized kind f) (Ok ()) (Refuse .InvalidExtension)

open scoped Classical in
theorem recognizes (kind : descriptor.record.Annotation) (f : wire.Field) :
    descriptor.record.Annotation.recognizes kind f = .ok (decide (Recognized kind f)) := by
  obtain ⟨n,v⟩ := f
  cases kind <;> cases v <;>
    simp only [descriptor.record.Annotation.recognizes,Recognized,tag] <;>
    (repeat' split) <;> apply congrArg Result.ok <;> apply Bool.eq_iff_iff.mpr <;>
    (try simp only [decide_eq_true_eq]) <;> grind

private theorem fields (kind : descriptor.record.Annotation) (fs : List wire.Field) :
    Gives Eq (descriptor.record.Annotation.check_loop ⟨fs⟩ kind)
      (Pick (∀ f ∈ fs, Recognized kind f) (Ok ()) (Refuse .InvalidExtension)) := by
  classical
  induction fs with
  | nil => rw [pick_true (by simp)]; exact ret rfl
  | cons f fs ih =>
    change Gives Eq (iterate (descriptor.record.Annotation.check_loop.body kind)
      (fs.length+1+1) ⟨f::fs⟩) _
    rw [iterate]
    simp only [descriptor.record.Annotation.check_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
      bind_ok,recognizes]
    by_cases good : Recognized kind f
    · rw [ite_eq_left (decide_eq_true good)]
      simp only [List.forall_mem_cons,good,true_and]
      exact ih
    · rw [ite_eq_right (mt of_decide_eq_true good),pick_false (fun h => good (h f List.mem_cons_self))]
      exact ret rfl

theorem fields_give (kind : descriptor.record.Annotation) (r : Record) :
    Gives Eq (descriptor.record.Annotation.check kind r) (ClosedFields kind r) :=
  fields kind r.fields.val

#print axioms fields_give
end AuthzProof.SchemaRules
