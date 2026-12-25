module
public import AuthzProof.ResumeNeed

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives

def AbsentRow (r : server.Observation) : Bool :=
  match r.row with | .Member _ => false | _ => true

/-- A row that no requirement waits for is read only to learn whether the resource exists. -/
def ObservesRow (t : Task) (row : server.Observation) (p q : Pending) : Prop :=
  ∃ seen, Through (fun _ => ObservesNeed row (AbsentRow row)) 0 t.needs.val p seen ∧
    Pick (AbsentRow row = true ∧ t.needs.val = [] ∧ ¬ Upserts seen none) (Lacks seen none true) (· = seen) q

theorem ObservesRow.frame {t row p q} (h : ObservesRow t row p q) : ResumeFrame p q := by
  obtain ⟨seen, walk, last⟩ := h
  have first : ResumeFrame p seen := walk.rel ResumeFrame.refl .trans ObservesNeed.frame
  rcases last with ⟨_, h⟩ | ⟨_, rfl⟩
  · exact first.trans h.frame
  · exact first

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
  obtain ⟨seen, _, walk, rfl, spec⟩ := observe_walk state atTask row
  have frame : ResumeFrame p seen := ((spec _).mpr rfl).rel ResumeFrame.refl .trans ObservesNeed.frame
  have safe := state.move frame
  obtain ⟨u, upsert, upserting⟩ := upserts seen none
  obtain ⟨lost, _, lacks, rfl, losing⟩ := lack (p := seen) (item := none) ⟨nofun, nofun⟩ true
  have none_waits : (Vec.len t.needs = FirstSlot) ↔ t.needs.val = [] := by
    constructor
    · intro h; exact List.length_eq_zero_iff.mp (by simpa using congrArg UScalar.val h)
    · intro h; exact UScalar.val_inj (by simp [h])
  have only (q : Pending) : ObservesRow t row p q ↔
      Pick (AbsentRow row = true ∧ t.needs.val = [] ∧ u = false) (· = lost) (· = seen) q := by
    simp only [ObservesRow, spec, exists_eq_left, ← upserting, Bool.not_eq_true]
    simp only [Pick, losing]
  have call : Pending.observe p row = (do
      if AbsentRow row then
        if Vec.len t.needs = FirstSlot then do
          let b1 ← Pending.upsert seen none
          if b1 then Result.ok (.Ok (),seen) else do
            let q ← Pending.lack seen none true
            Result.ok (.Ok (),q)
        else Result.ok (.Ok (),seen)
      else Result.ok (.Ok (),seen)) := by
    unfold Pending.observe
    cases r : row.row <;>
      simp only [AbsentRow, r, bind_ok, SchemaRules.index_known atTask, Bool.not_false, Bool.not_true] at walk ⊢ <;>
      rw [walk, bind_ok]
  rw [call, upsert, lacks]
  by_cases w : t.needs.val = [] <;> cases a : AbsentRow row <;> cases u <;>
    simp only [none_waits, w, ite_true, ite_false, Bool.false_eq_true, bind_ok] <;>
    exact (ret rfl).same fun out => by simp [only, Pick, w, a]

#print axioms observe_exact
end AuthzProof.Enforcement
