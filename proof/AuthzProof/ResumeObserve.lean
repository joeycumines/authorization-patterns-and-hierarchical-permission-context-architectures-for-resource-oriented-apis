module
public import AuthzProof.ResumeNeed
public import AuthzProof.HandlerScan

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives

def AbsentRow (r : server.Observation) : Bool :=
  match r.row with | .Member _ => false | _ => true

def NoNeedObservation (p : Pending) (row : server.Observation) : ApplyResult → Prop :=
  Pick (AbsentRow row = false ∨ p.allow_missing = true ∧ p.kind = .Write) (· = (.Ok (),p))
    (Pick (p.allow_missing = true ∧ p.kind = .Delete)
      (· = (.Ok (),WithEffect p FirstSlot .NoChange)) (· = (.Ok (),{p with missing := true})))

def ObservesRow (t : Task) (row : server.Observation) (p : Pending) (out : ApplyResult) : Prop :=
  Pick (t.needs.val = []) (NoNeedObservation p row)
    (Walk (fun _ => ObservesNeed t row (AbsentRow row)) 0 t.needs.val p) out

private theorem walk_frame {t row i ns p out}
    (h : Walk (fun _ => ObservesNeed t row (AbsentRow row)) i ns p out) : ResumeFrame p out.2 := by
  induction h with
  | nil => exact .refl _
  | more _ step _ ih => exact (ObservesNeed.frame step).trans ih
  | stop _ step => exact ObservesNeed.frame step

theorem ObservesRow.frame {t row p out} (h : ObservesRow t row p out) : ResumeFrame p out.2 := by
  rcases h with ⟨_, ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_,rfl⟩⟩⟩ | ⟨_, h⟩
  · exact .refl _
  · exact effect_frame ..
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact walk_frame h

private abbrev observeBody (row : server.Observation) (count : Std.Usize) (x : Pending × Std.Usize) :=
  Pending.observe_loop.body row.name row.revision row.row (AbsentRow row) count x.1 x.2

private theorem count_zero (t : Task) (nil : t.needs.val = []) : Vec.len t.needs = FirstSlot :=
  UScalar.val_inj (by simp [nil])

set_option linter.unusedSimpArgs false in
private theorem no_need_observation {p : Pending} (state : Resumable p)
    {t : Task} (taskAt : p.tasks.val[p.cursor.val]? = some t) {demand}
    (work : t.work = .Read demand) (nil : t.needs.val = []) (row : server.Observation) :
    Gives Eq (loop (observeBody row (Vec.len t.needs)) (p,FirstSlot)) (NoNeedObservation p row) := by
  have finish : ∃ out, observeBody row (Vec.len t.needs) (p,FirstSlot) = .ok (.done out) ∧
      ∀ other, NoNeedObservation p row other ↔ other = out := by
    rw [count_zero t nil]
    have endAt : ¬ FirstSlot < FirstSlot := by decide
    have fuel (kind : p.kind = .Delete) (allow : p.allow_missing = true) :
        FirstSlot.val < p.effects.val.length :=
      state.emptyDelete t (List.mem_of_getElem? taskAt) demand work nil kind allow
    have write : server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq p.kind .Write =
        .ok (match p.kind with | .Write => true | _ => false) := by cases p.kind <;> rfl
    have delete : server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq p.kind .Delete =
        .ok (match p.kind with | .Delete => true | _ => false) := by cases p.kind <;> rfl
    by_cases a : AbsentRow row = false
    · exact ⟨(.Ok (),p), by simp [observeBody, Pending.observe_loop.body, endAt, a],
        fun other => by simp [NoNeedObservation, Pick, a]⟩
    have absent : AbsentRow row = true := Bool.eq_true_of_ne_false a
    by_cases writeAllowed : p.allow_missing = true ∧ p.kind = .Write
    · have recognizes : server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq .Write .Write = .ok true := rfl
      exact ⟨(.Ok (),p), by
        simp [observeBody, Pending.observe_loop.body, endAt, absent, recognizes, writeAllowed.1, writeAllowed.2],
        fun other => by simp [NoNeedObservation, Pick, a, writeAllowed]⟩
    by_cases deleteAllowed : p.allow_missing = true ∧ p.kind = .Delete
    · have read := Slice.index_mut_usize_of_lt p.effects FirstSlot (fuel deleteAllowed.2 deleteAllowed.1)
      have notWrite : server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq .Delete .Write = .ok false := rfl
      have recognizes : server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq .Delete .Delete = .ok true := rfl
      refine ⟨(.Ok (),WithEffect p FirstSlot .NoChange), ?_, fun other => ?_⟩
      · simp [observeBody, Pending.observe_loop.body, endAt, absent, deleteAllowed.1, deleteAllowed.2,
          notWrite, recognizes, Vec.index_mut_usize_eq, Vec.deref_eq, read, WithEffect]
      · simp [NoNeedObservation, Pick, a, writeAllowed, deleteAllowed]
    refine ⟨(.Ok (),{p with missing := true}), ?_, fun other => by
      simp [NoNeedObservation, Pick, a, writeAllowed, deleteAllowed]⟩
    cases k : p.kind <;> cases m : p.allow_missing <;>
      simp_all [observeBody, Pending.observe_loop.body]
  obtain ⟨out, call, spec⟩ := finish
  have fit : 1 ≤ LoopBound.steps (p, FirstSlot) := by
    change 1 ≤ UScalarTy.Usize.size - 0
    decide
  exact ⟨out,out,(Runs.done call).iterate_eq fit,rfl,spec⟩

set_option linter.unusedSimpArgs false in
private theorem observe_walk {p : Pending} (state : Resumable p) {t : Task}
    (atTask : p.tasks.val[p.cursor.val]? = some t) (nonempty : t.needs.val ≠ [])
    (row : server.Observation) :
    Gives Eq (loop (observeBody row (Vec.len t.needs)) (p,FirstSlot))
      (Walk (fun _ => ObservesNeed t row (AbsentRow row)) 0 t.needs.val p) := by
  let inv (_ : Nat) (q : Pending) : Prop := Resumable q ∧ q.tasks.val[q.cursor.val]? = some t
  refine walk t.needs (observeBody row (Vec.len t.needs)) _ inv ?_ ?_ p ⟨state,atTask⟩
  · intro q i finish _
    have stop : ¬ i < Vec.len t.needs := by change ¬ i.val < (Vec.len t.needs).val; simp [finish]
    have count : Vec.len t.needs ≠ FirstSlot := by
      intro h
      exact nonempty (List.length_eq_zero_iff.mp (by simpa using congrArg UScalar.val h))
    simp [observeBody, Pending.observe_loop.body, stop, count]
  · intro q i j n read step start
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp read
    have more : i < Vec.len t.needs := by change i.val < (Vec.len t.needs).val; simpa
    have inc : (i + (⟨1,by decide⟩ : Std.Usize)) = Result.ok j := by
      have fit := Nat.lt_of_le_of_lt lt t.needs.bound
      exact (UScalar.add_of_lt i ⟨1,by decide⟩ fit).trans (congrArg Result.ok (UScalar.val_inj step.symm))
    have keep {out} (h : ObservesNeed t row (AbsentRow row) n q out) : inv j.val out.2 := by
      have frame := h.frame
      refine ⟨start.1.move frame, ?_⟩
      rw [frame.tasks, frame.cursor]; exact start.2
    refine ⟨?_, fun _ h => keep h⟩
    obtain ⟨out, _, call, rfl, spec⟩ := observe_requirement_exact start.1 start.2 row (AbsentRow row) i read
    have eqRow : ({ name := row.name, revision := row.revision, row := row.row } : server.Observation) = row :=
      by cases row; rfl
    rcases out with ⟨result, next⟩
    simp only [observeBody, Pending.observe_loop.body, more, ite_true, eqRow, call, bind_ok]
    cases result with
    | Ok u => cases u; exact ⟨_,_,by rw [inc];rfl,.more,spec⟩
    | Err s => exact ⟨_,_,rfl,.stop,spec⟩

private theorem presence_bind {α : Type} (presence : server.Presence) (task : Result Task)
    (tail : server.Presence → Bool → Task → Result α) :
    (do
      let (p,b) ← match presence with
        | .Absent => Result.ok (server.Presence.Absent,false)
        | .NonMember => Result.ok (server.Presence.NonMember,false)
        | .Member _ => Result.ok (presence,true)
      let t ← task
      tail p (!b) t) =
    (task >>= tail presence (match presence with | .Member _ => false | _ => true)) := by
  cases presence <;> rfl

private theorem observe_entry {p : Pending} {t : Task}
    (atTask : p.tasks.val[p.cursor.val]? = some t) (row : server.Observation) {out : ApplyResult}
    (called : Pending.observe_loop p row.name row.revision row.row (AbsentRow row)
      (Vec.len t.needs) FirstSlot = .ok out) : Pending.observe p row = .ok out := by
  let taskCall := Vec.index (core.slice.index.SliceIndexUsizeSlice Task) p.tasks p.cursor
  let tail := fun pres absent (task : Task) =>
    Pending.observe_loop p row.name row.revision pres absent (Vec.len task.needs) FirstSlot
  have callTask : taskCall = .ok t := SchemaRules.index_known atTask
  have pack : Pending.observe p row = (taskCall >>= tail row.row (AbsentRow row)) :=
    presence_bind row.row taskCall tail
  exact pack.trans ((congrArg (fun x => x >>= tail row.row (AbsentRow row)) callTask).trans called)

theorem observe_exact {p : Pending} (state : Resumable p) {t : Task}
    (atTask : p.tasks.val[p.cursor.val]? = some t) {demand} (work : t.work = .Read demand)
    (row : server.Observation) :
    Gives Eq (Pending.observe p row) (ObservesRow t row p) := by
  have law :
      Gives Eq (loop (observeBody row (Vec.len t.needs)) (p,FirstSlot)) (ObservesRow t row p) := by
    by_cases nil : t.needs.val = []
    · exact (no_need_observation state atTask work nil row).same (fun out => by simp [ObservesRow, Pick, nil])
    · exact (observe_walk state atTask nil row).same (fun out => by simp [ObservesRow, Pick, nil])
  obtain ⟨out,_,run,rfl,spec⟩ := law
  have called : Pending.observe_loop p row.name row.revision row.row (AbsentRow row)
      (Vec.len t.needs) FirstSlot = .ok out := run
  exact ⟨out,out,observe_entry atTask row called,rfl,spec⟩

end AuthzProof.Enforcement
