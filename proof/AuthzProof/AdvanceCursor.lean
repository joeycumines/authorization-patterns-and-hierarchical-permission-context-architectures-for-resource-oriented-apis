module
public import AuthzProof.Explain

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants server.verdict

/-- A search through the addressed field finds more than its own failure: a requirement on another field may name the
    same row. -/
def Betters (v : Verdict) (t : Task) (need : Need) : Prop :=
  Gives.Pick (need.addressed = true ∧ ∃ key range, t.work = .Resolve key range)
    (fun _ => Yields v INDEPENDENT FirstSlot) (fun _ => Yields v need.group need.order) ()

theorem explains_better (v : Verdict) (t : Task) (need : Need) :
    Tests (server.flow.explains_better v t need) (Betters v t need) := by
  unfold server.flow.explains_better Betters
  have own := yields_to v need.group need.order
  have first := yields_to v INDEPENDENT FirstSlot
  cases need.addressed with
  | false => exact own.same (by simp [Gives.Pick])
  | true =>
    cases work : t.work <;>
      first | exact own.same (by simp [Gives.Pick]) | exact first.same (by simp [Gives.Pick])

/-- A later requirement cannot change what a refused item says. An operation's own need is never settled this way. -/
def SettledNeed (p : Pending) (t : Task) (need : Need) : Prop :=
  ∃ i, need.item = some i ∧ DeniedSlot (p.statuses.val[i.val]?.join) ∧
    ¬ Betters (VerdictOf p (some i)) t need

/-- A refused operation still looks for the cause it has to name. -/
def Improves (v : server.verdict.Verdict) (t : Task) : Prop :=
  ∃ need ∈ t.needs.val, need.item = none ∧ Betters v t need

/-- A read is omitted if nothing it finds can affect the result (§4.3). -/
def Skippable (p : Pending) (task : Task) : Prop :=
  if p.verdict.refused then ¬ Improves p.verdict task
  else match task.work with
    | .Destination _ _ _ (some i) => ∃ s, p.statuses.val[i.val]? = some (some s)
    | _ => task.needs.val ≠ [] ∧ ∀ need ∈ task.needs.val, SettledNeed p task need

theorem is_settled {p : Pending} (order : p.verdicts.val.length = p.statuses.val.length) (t : Task) (need : Need)
    (slot : InSlot p.statuses.val.length need.item) : Tests (Pending.is_settled p t need) (SettledNeed p t need) := by
  unfold Pending.is_settled SettledNeed
  cases item : need.item with
  | none => exact ⟨false, rfl, by simp⟩
  | some i =>
    have lt := slot i item
    have lt' : i.val < p.verdicts.val.length := by rwa [order]
    obtain ⟨b, test, means⟩ := denied_slot p.statuses.val[i.val]
    obtain ⟨c, yields, yielding⟩ := explains_better p.verdicts.val[i.val] t need
    simp only [Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt p.statuses i lt, bind_ok, test,
      Slice.index_usize_of_lt p.verdicts i lt', yields, Option.some.injEq, exists_eq_left', VerdictOf,
      List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt', Option.join_some, Option.getD_some, ← means, ← yielding]
    cases b
    · exact ⟨false, rfl, by simp⟩
    · exact ⟨!c, rfl, by simp⟩

theorem improves (v : server.verdict.Verdict) (t : Task) : Tests (server.flow.improves v t) (Improves v t) := by
  unfold server.flow.improves Improves
  simp only [Vec.deref_eq, core.slice.Slice.iter, bind_ok]
  refine Scan.any (fun it => improves_loop.body v t.work t.denial t.needs t.release t.reads it) (fun n : Need => n.item = none ∧ Betters v t n) rfl
    (fun n xs => ?_) t.needs.val
  obtain ⟨b, yields, means⟩ := explains_better v t n
  cases h : n.item <;> cases b <;> simp [improves_loop.body, core.slice.iter.IteratorSliceIter.next_cons, h,
    core.option.Option.is_none, yields, ← means]

private theorem settles_task {p : Pending} (aligned : Aligned p) (t : Task)
    (slots : ∀ need ∈ t.needs.val, InSlot p.statuses.val.length need.item) :
    Tests (Pending.settles p t) (t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, SettledNeed p t need) := by
  unfold Pending.settles
  rw [empty, bind_ok]
  by_cases nil : t.needs.val = []
  · exact ⟨false, by simp [nil], by simp [nil]⟩
  simp only [nil, decide_false, Bool.false_eq_true, ite_false, Vec.deref_eq, core.slice.Slice.iter, bind_ok, ne_eq,
    not_false_eq_true, true_and]
  change Tests (iterate (fun it => Pending.settles_loop.body p t.work t.denial t.needs t.release t.reads it) (t.needs.val.length + 1) ⟨t.needs.val⟩) _
  generalize t.needs.val = xs at slots
  induction xs with
  | nil => exact ⟨true, rfl, by simp⟩
  | cons need xs ih =>
    obtain ⟨b, run, means⟩ := is_settled aligned.order t need (slots need List.mem_cons_self)
    cases b with
    | false =>
      rw [List.length_cons, SchemaRules.iterate_done (y := false) (by
        simp [Pending.settles_loop.body, core.slice.iter.IteratorSliceIter.next_cons, run])]
      exact ⟨false, rfl, by simp [← means]⟩
    | true =>
      rw [List.length_cons, SchemaRules.iterate_step (x' := ⟨xs⟩) (by
        simp [Pending.settles_loop.body, core.slice.iter.IteratorSliceIter.next_cons, run])]
      exact (ih fun n mem => slots n (.tail _ mem)).same (by simp [means.mp rfl])

theorem skip {p : Pending} (aligned : Aligned p) (t : Task) (mem : t ∈ p.tasks.val) :
    Tests (Pending.skip p t) (Skippable p t) := by
  have slots := aligned.tasks t mem
  have needs := settles_task aligned t slots.needs
  unfold Pending.skip Skippable
  simp only [verdict_is_refused, bind_ok]
  cases p.verdict.refused with
  | true =>
    obtain ⟨b, run, means⟩ := improves p.verdict t
    exact ⟨!b, by simp [run], by simp [← means]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases work : t.work with
    | Destination parent id patterns item =>
      cases item with
      | none => simpa [created_item, work] using needs
      | some i =>
        have lt := slots.destination parent id patterns (some i) work i rfl
        simp only [created_item, work, bind_ok, Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt p.statuses i lt,
          List.getElem?_eq_getElem lt]
        cases p.statuses.val[i.val] <;> exact ⟨_, rfl, by simp [core.option.Option.is_some]⟩
    | _ => simpa [created_item, work] using needs

/-- The first surviving task, or exhaustion. The skipped interval retains
the cause for each original task; a cursor already past the end stays put. -/
structure NextCursor (p : Pending) (start i : Nat) : Prop where
  forward : start ≤ i
  skipped : ∀ j, start ≤ j → j < i → ∀ t, p.tasks.val[j]? = some t → Skippable p t
  stop : (∃ t, p.tasks.val[i]? = some t ∧ ¬ Skippable p t) ∨ i = max start p.tasks.val.length

theorem NextCursor.unique {p start i j} (left : NextCursor p start i)
    (right : NextCursor p start j) : i = j := by
  have not_lt {a b} (h : NextCursor p start a) (k : NextCursor p start b) : ¬ a < b := by
    intro lt
    rcases h.stop with ⟨t, atTask, live⟩ | endAt
    · exact live (k.skipped a h.forward lt t atTask)
    · rcases k.stop with ⟨t, atTask, _⟩ | endAt'
      · obtain ⟨inRange, _⟩ := List.getElem?_eq_some_iff.mp atTask
        omega
      · omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (not_lt right left)) (Nat.le_of_not_gt (not_lt left right))

theorem NextCursor.exhausted {p start i} (h : NextCursor p start i)
    (outside : p.tasks.val.length ≤ i) : i = max start p.tasks.val.length := by
  rcases h.stop with ⟨_, atTask, _⟩ | endAt
  · rw [List.getElem?_eq_none outside] at atTask
    contradiction
  · exact endAt

theorem NextCursor.live {p start i} (h : NextCursor p start i) (inside : i < p.tasks.val.length) :
    ∃ t, p.tasks.val[i]? = some t ∧ ¬ Skippable p t := by
  rcases h.stop with live | endAt
  · exact live
  · omega

private abbrev nextBody (p : Pending) :=
  Pending.next_task_loop.body p.revision p.subject p.domain p.alerts p.rules p.predicates p.errors p.plan
    p.tasks p.cursor p.effects p.statuses p.verdict p.verdicts p.batch_denial p.outer p.refuse_after
    p.missing p.partial p.unbound p.op_hides_missing p.hides_missing p.all_failed p.invalid p.allow_missing p.kind p.parents p.selected p.«open» p.batch

private theorem next_scan {p : Pending} (aligned : Aligned p) (n : Nat) (start : Std.Usize)
    (left : p.tasks.val.length - start.val = n) :
    ∃ steps i, steps ≤ n + 1 ∧ Runs (nextBody p) start steps (.ok i) ∧ NextCursor p start.val i.val := by
  induction n generalizing start with
  | zero =>
    have endAt : p.tasks.val.length ≤ start.val := by omega
    have stop : ¬ start < Vec.len p.tasks := by change ¬ start.val < _; simpa
    exact ⟨1, start, by decide, .done (by simp [nextBody, Pending.next_task_loop.body, stop]),
      ⟨Nat.le_refl _, fun _ h k => (Nat.not_lt_of_ge h k).elim, .inr (Nat.max_eq_left endAt).symm⟩⟩
  | succ n ih =>
    have lt : start.val < p.tasks.val.length := by omega
    have more : start < Vec.len p.tasks := by change start.val < _; simpa using lt
    let t := p.tasks.val[start.val]
    have mem : t ∈ p.tasks.val := List.getElem_mem _
    have readTask := Slice.index_usize_of_lt p.tasks start lt
    have cursorTask : p.tasks.val[start.val]? = some t := List.getElem?_eq_getElem lt
    obtain ⟨b, test, correct⟩ := skip aligned t mem
    cases b with
    | false =>
      refine ⟨1, start, by omega, .done ?_, ⟨Nat.le_refl _, ?_, .inl ⟨t, cursorTask, ?_⟩⟩⟩
      · simp only [nextBody, Pending.next_task_loop.body, more, ite_true,
          Vec.index_usize_eq, Vec.deref, readTask, bind_ok]
        change (p.skip t >>= _) = _
        rw [test]
        rfl
      · intro _ h k
        exact (Nat.not_lt_of_ge h k).elim
      · simpa using correct.mpr
    | true =>
      have room : start.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt lt p.tasks.bound
      let next : Std.Usize := ⟨start.val + 1, room⟩
      have inc : (start + (⟨1,by decide⟩ : Std.Usize)) = Result.ok next := UScalar.add_of_lt _ _ room
      obtain ⟨steps, i, bound, run, spec⟩ := ih next (by change _ - (start.val + 1) = _; omega)
      have forward : start.val + 1 ≤ i.val := spec.forward
      refine ⟨steps + 1, i, by omega, .cont ?_ run, ⟨by omega, ?_, ?_⟩⟩
      · simp only [nextBody, Pending.next_task_loop.body, more, ite_true,
          Vec.index_usize_eq, Vec.deref, readTask, bind_ok]
        change (p.skip t >>= _) = _
        simp [test, inc]
      · intro j first before task atTask
        by_cases here : j = start.val
        · have same : task = t := Option.some.inj ((here ▸ atTask).symm.trans cursorTask)
          exact same.symm ▸ correct.mp rfl
        · exact spec.skipped j (show next.val ≤ j from by change start.val + 1 ≤ j; omega) before task atTask
      · rcases spec.stop with live | endAt
        · exact .inl live
        · exact .inr (endAt.trans ((Nat.max_eq_right lt).trans (Nat.max_eq_right (Nat.le_of_lt lt)).symm))

theorem next_task {p : Pending} (aligned : Aligned p) :
    Gives Eq (Pending.next_task p) (fun i => NextCursor p p.cursor.val i.val) := by
  obtain ⟨steps, i, bound, run, spec⟩ := next_scan aligned _ p.cursor rfl
  have fit : steps ≤ UScalarTy.Usize.size - p.cursor.val := by
    have len := p.tasks.bound
    have start := p.cursor.bound
    omega
  apply Gives.of_total ⟨i, run.iterate_eq fit, spec⟩
  exact fun _ _ a b => UScalar.val_inj (a.unique b)

end AuthzProof.Enforcement
