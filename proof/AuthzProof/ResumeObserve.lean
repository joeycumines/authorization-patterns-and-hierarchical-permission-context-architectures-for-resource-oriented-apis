module
public import AuthzProof.ResumeNeed

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

def AbsentRow (r : server.Observation) : Bool :=
  match r.row with | .Member _ => false | _ => true

/-- Only the operation itself can report that this row is absent: it needs the row, and none of its requirements waits for
    that. Such a requirement would report the absence, or keep it. A witness does neither. -/
def LacksOperation (t : Task) : Prop := t.required = true ∧ ∀ n ∈ t.needs.val, n.item = none → n.role = .Witness

def ObservesRow (t : Task) (row : server.Observation) (p q : Pending) : Prop :=
  ∃ seen, Through (fun _ => ObservesNeed row (AbsentRow row)) 0 t.needs.val p seen ∧
    Pick (AbsentRow row = true ∧ LacksOperation t) (Lacks seen none true) (· = seen) q

theorem lacks_operation (t : Task) : Tests (server.flow.lacks_operation t) (LacksOperation t) := by
  have walk (b : Bool) : ∀ xs : List Need, ∃ r, loop (server.flow.lacks_operation_loop.body b) ⟨xs⟩ = .ok r ∧
      (r = true ↔ b = true ∧ ∀ n ∈ xs, n.item = none → n.role = .Witness) := by
    suffices all : ∀ xs : List Need, ∃ r, iterate (server.flow.lacks_operation_loop.body b) (xs.length + 1) ⟨xs⟩ = .ok r ∧
        (r = true ↔ b = true ∧ ∀ n ∈ xs, n.item = none → n.role = .Witness) from all
    intro xs
    induction xs with
    | nil => exact ⟨b, SchemaRules.iterate_done rfl, by simp⟩
    | cons n xs ih =>
      have role : core.cmp.PartialEq.ne.trait_default Role.Insts.CoreCmpPartialEqRole n.role .Witness =
          .ok (match n.role with | .Witness => false | _ => true) := by cases n.role <;> rfl
      by_cases keeps : n.item = none ∧ n.role ≠ .Witness
      · refine ⟨false, SchemaRules.iterate_done ?_, by simp, fun h => absurd (h.2 n List.mem_cons_self keeps.1) keeps.2⟩
        unfold server.flow.lacks_operation_loop.body
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, keeps.1, core.option.Option.is_none, Option.isNone_none, ite_true, role]
        cases w : n.role <;> first | exact absurd w keeps.2 | rfl
      · obtain ⟨r, run, law⟩ := ih
        refine ⟨r, (SchemaRules.iterate_step (x' := ⟨xs⟩) ?_).trans run, ?_⟩
        · unfold server.flow.lacks_operation_loop.body
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, role]
          cases o : n.item with
          | some _ => rfl
          | none => rw [show n.role = .Witness from Classical.byContradiction fun ne => keeps ⟨o, ne⟩]; rfl
        · rw [law]
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨fun h => ⟨h.1, fun o => Classical.byContradiction fun ne => keeps ⟨o, ne⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  unfold server.flow.lacks_operation LacksOperation
  exact walk t.required t.needs.val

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
  obtain ⟨u, own, alone⟩ := lacks_operation t
  obtain ⟨lost, _, lacks, rfl, losing⟩ := lack (p := seen) (item := none) ⟨nofun, nofun, nofun⟩ true
  have atSeen : seen.tasks.val[seen.cursor.val]? = some t := by rw [frame.tasks, frame.cursor]; exact atTask
  have only (q : Pending) : ObservesRow t row p q ↔
      Pick (AbsentRow row = true ∧ u = true) (· = lost) (· = seen) q := by
    simp only [ObservesRow, spec, exists_eq_left, ← alone]
    simp only [Pick, losing]
  have call : Pending.observe p row = (do
      if AbsentRow row then do
        let b1 ← server.flow.lacks_operation t
        if b1 then do
          let q ← Pending.lack seen none true
          Result.ok (.Ok (),q)
        else Result.ok (.Ok (),seen)
      else Result.ok (.Ok (),seen)) := by
    unfold Pending.observe
    cases r : row.row <;>
      simp only [AbsentRow, r, bind_ok, SchemaRules.index_known atTask, Bool.not_false, Bool.not_true] at walk ⊢ <;>
      rw [walk, bind_ok] <;> simp only [SchemaRules.index_known atSeen, bind_ok]
  rw [call, own, lacks]
  cases a : AbsentRow row <;> cases u <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, bind_ok] <;>
    exact (ret rfl).same fun out => by simp [only, Pick, a]

#print axioms observe_exact
end AuthzProof.Enforcement
