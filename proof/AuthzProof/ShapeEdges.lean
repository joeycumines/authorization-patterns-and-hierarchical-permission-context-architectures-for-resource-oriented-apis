module
public import AuthzProof.WriterShape

/-! §4.5. A successful shape has no dangling child references. A field
    may point forward, sideways, or back to a recursive message, but
    every such index is below the final number of message rows. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def EdgesIn (row : WriteRow) (bound : Nat) :=
  ∀ field ∈ row.val, ∀ i, field.child = some i → i.val < bound

def ClosedShape (sh : descriptor.Shape) := ∀ row ∈ sh.messages.val, EdgesIn row sh.messages.val.length

private theorem interned_index {v name i w} (step : Interned v name i w) :
    v.val.length ≤ w.val.length ∧ i.val < w.val.length := by
  obtain ⟨index,⟨mem,same⟩ | ⟨miss,_,append,same⟩⟩ := step
  · cases same;rw [index];exact ⟨Nat.le_refl _,List.idxOf_lt_length_of_mem mem⟩
  cases same;simp [append,index,List.idxOf_eq_length miss]

private theorem child_index {s v c output guard w field}
    (step : MemberChild s v c output guard (.Ok (w,field))) :
    v.val.length ≤ w.val.length ∧ ∀ i, field.child = some i → i.val < w.val.length := by
  obtain ⟨child,_,step⟩ := Then.ok step
  cases child with
  | none => cases step;simp
  | some name =>
    rcases step with ⟨_,eq⟩ | ⟨_,_,_,intern,eq⟩
    · cases eq;simp
    cases eq
    obtain ⟨grow,lt⟩ := interned_index intern
    exact ⟨grow,fun _ h => Option.some.inj h ▸ lt⟩

private theorem member_index {s r m v c w field}
    (step : WriteMember s r m v c (.Ok (w,field))) :
    v.val.length ≤ w.val.length ∧ ∀ i, field.child = some i → i.val < w.val.length := by
  obtain ⟨_,_,step⟩ := step
  obtain ⟨_,_,step⟩ := Then.ok step
  obtain ⟨guard,_,step⟩ := Then.ok step
  cases guard with
  | none => exact child_index step
  | some _ =>
    rcases step with ⟨_,bad⟩ | ⟨_,step⟩
    · cases bad
    obtain ⟨_,_,step⟩ := Then.ok step
    exact child_index step

private theorem row_indices {s r m v w row} (read : ShapeRow s r m v (.Ok (w,row))) :
    v.val.length ≤ w.val.length ∧ EdgesIn row w.val.length := by
  refine Goes.keeps (fun _ st => v.val.length ≤ st.1.val.length ∧ EdgesIn st.2 st.1.val.length)
    (fun c _ st next prior step => ?_) ⟨Nat.le_refl _,by simp [EdgesIn]⟩ read
  obtain ⟨⟨_,_⟩,write,_,add,same⟩ := Then.ok step
  cases same
  obtain ⟨more,valid⟩ := member_index write
  refine ⟨Nat.le_trans prior.1 more,?_⟩
  intro field mem i child
  simp only [add,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact Nat.lt_of_lt_of_le (prior.2 _ old i child) more
  exact valid i child

private def QueueEdges (st : ShapeState) (i : Nat) :=
  st.1.val.length = i ∧ ∀ row ∈ st.1.val, EdgesIn row st.2.val.length

private theorem node_indices {s r v id t i} (inv : QueueEdges v i) (h : Node s r v id (.Ok t)) :
    QueueEdges t (i+1) := by
  obtain ⟨_ | m,_,step⟩ := h
  · cases step
  obtain ⟨⟨_,_⟩,row,_,eq,same⟩ := Then.ok step
  cases same
  obtain ⟨more,valid⟩ := row_indices row
  refine ⟨by simp [eq,inv.1],?_⟩
  intro r mem
  simp only [eq,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact fun f hf i h => Nat.lt_of_lt_of_le (inv.2 _ old f hf i h) more
  exact valid

theorem closed_shape {s r sh} (built : WriterShape s r (.Ok sh)) : ClosedShape sh := by
  suffices aux : ∀ v i, ShapeWalk s r v i (.Ok sh) → QueueEdges v i → ClosedShape sh from
    aux _ _ built ⟨rfl,by simp⟩
  intro v i walk
  generalize eq : (core.result.Result.Ok sh : Ans descriptor.Shape) = answer at walk
  induction walk with
  | err => cases eq
  | done le =>
    cases eq
    intro inv row h f hf j e
    exact Nat.lt_of_lt_of_le (inv.2 row h f hf j e) (Nat.le_trans le (Nat.le_of_eq inv.1.symm))
  | next _ step _ ih => exact fun inv => ih eq (node_indices inv step)

#print axioms closed_shape
end AuthzProof.SchemaRules
