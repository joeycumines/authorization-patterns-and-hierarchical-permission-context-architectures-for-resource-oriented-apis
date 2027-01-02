module
public import AuthzProof.ResumeNeed

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

def AbsentRow (r : server.Observation) : Bool :=
  match r.row with | .Member _ => false | _ => true

def ObservesRow (t : Task) (row : server.Observation) : Pending → Pending → Prop :=
  Through (fun _ => ObservesNeed row (AbsentRow row)) 0 t.needs.val

theorem ObservesRow.frame {t row p q} (h : ObservesRow t row p q) : ResumeFrame p q :=
  h.rel ResumeFrame.refl .trans ObservesNeed.frame

private abbrev observeBody (row : server.Observation) (count : Std.Usize) (x : Pending × Std.Usize) :=
  Pending.observe_loop.body row.name row.revision row.row (AbsentRow row) count x.1 x.2

private theorem observe_walk {p : Pending} (state : Resumable p) {t : Task}
    (atTask : p.tasks.val[p.cursor.val]? = some t) (row : server.Observation) :
    Gives Eq (Pending.observe_loop p row.name row.revision row.row (AbsentRow row) (Vec.len t.needs) FirstSlot)
      (Through (fun _ => ObservesNeed row (AbsentRow row)) 0 t.needs.val p) := by
  refine through t.needs (observeBody row (Vec.len t.needs)) _
    (fun q => Resumable q ∧ q.tasks.val[q.cursor.val]? = some t) ?_ ?_ p ⟨state,atTask⟩
  · intro q i finish _
    have stop : ¬ i < Vec.len t.needs := by change ¬ i.val < (Vec.len t.needs).val; simp [finish]
    simp only [observeBody, Pending.observe_loop.body, stop, ite_false]
  · intro q i j n read step start
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp read
    have more : i < Vec.len t.needs := by change i.val < (Vec.len t.needs).val; simpa
    have inc : (i + (⟨1,by decide⟩ : Std.Usize)) = Result.ok j := by
      have fit := Nat.lt_of_le_of_lt lt t.needs.bound
      exact (UScalar.add_of_lt i ⟨1,by decide⟩ fit).trans (congrArg Result.ok (UScalar.val_inj step.symm))
    refine ⟨?_, fun q' h => ⟨start.1.move h.frame, by rw [h.frame.tasks, h.frame.cursor]; exact start.2⟩⟩
    obtain ⟨out, _, call, rfl, spec⟩ := observe_requirement_exact start.1 start.2 row (AbsentRow row) i read
    exact ⟨_, out, by
      simp only [observeBody, Pending.observe_loop.body, more, ite_true, call, bind_ok, inc], rfl, spec⟩

theorem observe_exact {p : Pending} (state : Resumable p) {t : Task}
    (atTask : p.tasks.val[p.cursor.val]? = some t) (row : server.Observation) :
    Gives Eq (Pending.observe p row) (fun out => ∃ q, ObservesRow t row p q ∧ out = (.Ok (),q)) := by
  have walk := observe_walk state atTask row
  have call : Pending.observe p row = (do
      let q ← Pending.observe_loop p row.name row.revision row.row (AbsentRow row) (Vec.len t.needs) FirstSlot
      Result.ok (.Ok (),q)) := by
    unfold Pending.observe
    cases r : row.row <;>
      simp only [AbsentRow, r, bind_ok, SchemaRules.index_known atTask, Bool.not_false, Bool.not_true] <;> rfl
  rw [call]
  exact SchemaRules.bind_fact walk fun _ _ => ret rfl

#print axioms observe_exact
end AuthzProof.Enforcement
