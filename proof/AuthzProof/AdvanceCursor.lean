module
public import AuthzProof.FlowState

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants

def DeniedSlot (s : Option server.Status) : Prop :=
  ∃ status message key resource, s = some status ∧
    status.failure = .Single (.Denied message key resource)

/-- A later check can be omitted after a denial at the same or an earlier
declaration position. An operation-level need is never omitted. -/
def CoveredNeed (p : Pending) (need : Need) : Prop :=
  ∃ i atOrder, need.item = some i ∧
    DeniedSlot (p.statuses.val[i.val]?.join) ∧
    p.failed_at.val[i.val]? = some atOrder ∧ atOrder.val ≤ need.order.val

def Skippable (p : Pending) (task : Task) : Prop :=
  match task.work with
  | .Destination _ _ _ (some i) => ∃ s, p.statuses.val[i.val]? = some (some s)
  | _ => task.needs.val ≠ [] ∧ ∀ need ∈ task.needs.val, CoveredNeed p need

private theorem denial_test (s : Option server.Status) : Tests (is_denial s) (DeniedSlot s) := by
  cases s with
  | none => exact ⟨false, rfl, by simp [DeniedSlot]⟩
  | some s =>
    cases s with
    | mk failure domain alerts =>
      cases failure with
      | AllFailed _ _ => exact ⟨false, rfl, by simp [DeniedSlot]⟩
      | Single refusal =>
        cases refusal <;> first
          | exact ⟨true, rfl, by simp [DeniedSlot]⟩
          | exact ⟨false, rfl, by simp [DeniedSlot]⟩

private theorem skip_needs (p : Pending) (order : p.failed_at.val.length = p.statuses.val.length)
    (xs : List Need) (slots : ∀ need ∈ xs, InSlot p.statuses.val.length need.item) :
    Tests (loop (Pending.skip_loop0.body p) ⟨xs⟩) (∀ need ∈ xs, CoveredNeed p need) := by
  let body := Pending.skip_loop0.body p
  change Tests (iterate body (xs.length + 1) ⟨xs⟩) _
  induction xs with
  | nil => exact ⟨true, rfl, by simp⟩
  | cons need xs ih =>
    have tail (h : CoveredNeed p need) := (ih (fun n mem => slots n (.tail _ mem))).same
      (show (∀ n ∈ xs, CoveredNeed p n) ↔ (∀ n ∈ need :: xs, CoveredNeed p n) by
        simp [h])
    have stop (h : ¬ CoveredNeed p need) (step : body ⟨need::xs⟩ = .ok (.done false)) :
        Tests (iterate body ((need::xs).length + 1) ⟨need::xs⟩)
          (∀ n ∈ need :: xs, CoveredNeed p n) := by
      rw [List.length_cons, SchemaRules.iterate_done step]
      exact ⟨false, rfl, by simp [h]⟩
    cases item : need.item with
    | none =>
      exact stop (by simp [CoveredNeed, item]) (by
        simp [body, Pending.skip_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, item])
    | some i =>
      have lt := slots need (by simp) i item
      have lt' : i.val < p.failed_at.val.length := by rwa [order]
      have readStatus := Slice.index_usize_of_lt p.statuses i lt
      have readOrder := Slice.index_usize_of_lt p.failed_at i lt'
      have covered : CoveredNeed p need ↔
          DeniedSlot p.statuses.val[i.val] ∧ p.failed_at.val[i.val].val ≤ need.order.val := by
        simp [CoveredNeed, item, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt']
      have go (h : CoveredNeed p need) (step : body ⟨need::xs⟩ = .ok (.cont ⟨xs⟩)) :
          Tests (iterate body ((need::xs).length + 1) ⟨need::xs⟩)
            (∀ n ∈ need :: xs, CoveredNeed p n) := by
        rw [List.length_cons, SchemaRules.iterate_step step]
        exact tail h
      by_cases denied : DeniedSlot p.statuses.val[i.val]
      · have test := (denial_test _).pass denied
        by_cases earlier : need.order < p.failed_at.val[i.val]
        · apply stop (fun h => Nat.not_lt_of_ge (covered.mp h).2 earlier)
          simp [body, Pending.skip_loop0.body, core.slice.iter.IteratorSliceIter.next_cons,
            item, Vec.index_usize_eq, readStatus, test, readOrder, earlier]
        · apply go (covered.mpr ⟨denied, Nat.le_of_not_gt earlier⟩)
          simp [body, Pending.skip_loop0.body, core.slice.iter.IteratorSliceIter.next_cons,
            item, Vec.index_usize_eq, readStatus, test, readOrder, earlier]
      · have test := (denial_test _).reject denied
        apply stop (fun h => denied (covered.mp h).1)
        simp [body, Pending.skip_loop0.body, core.slice.iter.IteratorSliceIter.next_cons,
          item, Vec.index_usize_eq, readStatus, test]

theorem skip {p : Pending} (aligned : Aligned p) (t : Task) (mem : t ∈ p.tasks.val) :
    Tests (Pending.skip p t) (Skippable p t) := by
  have slots := aligned.tasks t mem
  have needs : Tests (do
      let b ← Vec.is_empty t.needs
      if b then .ok false else loop (Pending.skip_loop0.body p) ⟨t.needs.val⟩)
      (t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, CoveredNeed p need) := by
    rw [empty, bind_ok]
    by_cases nil : t.needs.val = []
    · simp only [nil, decide_true, ite_true]
      exact ⟨false, rfl, by simp⟩
    · simp [nil]
      exact skip_needs p aligned.order _ slots.needs
  unfold Pending.skip Skippable
  cases work : t.work with
  | Destination parent id patterns item =>
    cases item with
    | none => exact needs
    | some i =>
      have lt := slots.destination parent id patterns (some i) work i rfl
      simp only [Vec.index_usize_eq, Vec.deref, Slice.index_usize_of_lt p.statuses i lt,
        bind_ok, List.getElem?_eq_getElem lt]
      cases p.statuses.val[i.val] <;> exact ⟨_, rfl, by simp⟩
  | _ => exact needs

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
    p.tasks p.cursor p.effects p.statuses p.failed_at p.batch_denial p.outer p.refuse_after
    p.missing p.partial p.all_failed p.invalid p.allow_missing p.kind p.parents p.selected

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
