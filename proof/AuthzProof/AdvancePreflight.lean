module
public import AuthzProof.Explain
public import AuthzProof.ScreenBatchFlags

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

abbrev PreflightReply := core.result.Result Unit server.Status

def PolicyWorkKind : server.Obligation → Prop
  | .Destination .. | .PartialBatch => False
  | _ => True

def AwaitingPolicy (p : Pending) : Prop :=
  ∃ t, p.tasks.val[p.cursor.val]? = some t ∧ PolicyWorkKind t.work

theorem awaiting_policy (p : Pending) : Tests (Pending.awaiting_policy p) (AwaitingPolicy p) := by
  by_cases lt : p.cursor.val < p.tasks.val.length
  · have more : ¬ Vec.len p.tasks ≤ p.cursor := by
      change ¬ (Vec.len p.tasks).val ≤ p.cursor.val
      simp [Nat.not_le.mpr lt]
    have readTask := Slice.index_usize_of_lt p.tasks p.cursor lt
    simp only [Pending.awaiting_policy, more, ite_false, Vec.index_usize_eq, Vec.deref, readTask, bind_ok,
      AwaitingPolicy, List.getElem?_eq_getElem lt, Option.some.injEq, exists_eq_left']
    cases p.tasks.val[p.cursor.val].work <;> exact ⟨_, rfl, by simp [PolicyWorkKind]⟩
  · have endAt : p.tasks.val.length ≤ p.cursor.val := Nat.le_of_not_gt lt
    have stop : Vec.len p.tasks ≤ p.cursor := by change (Vec.len p.tasks).val ≤ p.cursor.val; simpa
    exact ⟨false, by simp [Pending.awaiting_policy, stop],
      by simp [AwaitingPolicy, List.getElem?_eq_none endAt]⟩

def EveryItemFailed (xs : List (Option server.Status)) : Prop :=
  xs ≠ [] ∧ ∀ s ∈ xs, s ≠ none

theorem every_item_failed_exact (statuses : Slice (Option server.Status)) :
    Tests (server.flow.every_item_failed statuses) (EveryItemFailed statuses.val) := by
  let body := server.flow.every_item_failed_loop.body statuses
  have check (xs : List (Option server.Status)) :
      Tests (iterate body (xs.length + 1) ⟨xs⟩)
        (statuses.val ≠ [] ∧ ∀ s ∈ xs, s ≠ none) := by
    induction xs with
    | nil =>
      have final : body ⟨[]⟩ = .ok (.done (Bool.not (decide (statuses.val = [])))) := by
        simp only [body, server.flow.every_item_failed_loop.body,
          core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
        simp only [core.slice.Slice.is_empty, bind_ok]
        cases statuses.val <;> rfl
      rw [SchemaRules.iterate_done final]
      exact ⟨_, rfl, by simp⟩
    | cons s xs ih =>
      cases s with
      | none =>
        have stop : body ⟨none::xs⟩ = .ok (.done false) := rfl
        rw [List.length_cons, SchemaRules.iterate_done stop]
        exact ⟨_, rfl, by simp⟩
      | some s =>
        have step : body ⟨some s::xs⟩ = .ok (.cont ⟨xs⟩) := rfl
        rw [List.length_cons, SchemaRules.iterate_step step]
        simpa using ih
  exact check statuses.val

def FirstItemRefusal (xs : List (Option server.Status)) : PreflightReply → Prop
  | .Ok _ => ∀ s ∈ xs, s = none
  | .Err s => Scan.First (· ≠ none) xs (some s)

private theorem first_scan (v : Slice (Option server.Status)) (xs : List (Option server.Status))
    (i : Std.Usize) (tail : v.val.drop i.val = xs) (fit : i.val + xs.length = v.val.length) :
    ∃ steps r, steps ≤ xs.length + 1 ∧
      Runs (first_failure_loop.body v) i steps (.ok r) ∧
      ∀ r', FirstItemRefusal xs r' ↔ r' = r := by
  induction xs generalizing i with
  | nil =>
    have stop : ¬ i < Slice.len v := by change ¬ i.val < (Slice.len v).val; simp at fit ⊢; omega
    refine ⟨1, .Ok (), by decide, .done (by simp [first_failure_loop.body, stop]), ?_⟩
    intro r
    cases r with
    | Ok u => cases u; simp [FirstItemRefusal]
    | Err s => simp [FirstItemRefusal, Scan.First]
  | cons s xs ih =>
    have lt : i.val < v.val.length := by simp at fit; omega
    have more : i < Slice.len v := by change i.val < (Slice.len v).val; simpa
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at tail
    have readStatus := Slice.index_usize_of_lt v i lt
    cases s with
    | some s =>
      refine ⟨1, .Err s, by simp, .done ?_, ?_⟩
      · simp [first_failure_loop.body, more, readStatus, tail.1, Handler.statusClone]
      · intro r
        cases r <;> simp [FirstItemRefusal, Scan.First.cons]
    | none =>
      have room : i.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt lt v.bound
      let next : Std.Usize := ⟨i.val + 1, room⟩
      have inc : (i + (⟨1,by decide⟩ : Std.Usize)) = Result.ok next := UScalar.add_of_lt _ _ room
      obtain ⟨steps, r, bound, run, spec⟩ := ih next tail.2 (by
        change i.val + 1 + xs.length = _
        simp at fit
        omega)
      refine ⟨steps + 1, r, by simp; omega, .cont ?_ run, ?_⟩
      · simp [first_failure_loop.body, more, readStatus, tail.1, inc]
      · intro r'
        cases r' with
        | Ok u => simpa [FirstItemRefusal] using spec (.Ok u)
        | Err s => simpa [FirstItemRefusal, Scan.First.cons] using spec (.Err s)

private theorem first_status (v : Slice (Option server.Status)) :
    Gives Eq (first_failure v) (FirstItemRefusal v.val) := by
  obtain ⟨_, r, bound, run, spec⟩ := first_scan v v.val ⟨0,by decide⟩ rfl (Nat.zero_add _)
  exact ⟨r, r, run.iterate_eq (Nat.le_trans bound v.bound), rfl, spec⟩

/-- With no work left, a refused operation names its first cause. -/
def FinalRefusal (p : Pending) (s : server.Status) : Prop :=
  p.tasks.val.length ≤ p.cursor.val ∧ p.verdict.said = some s

/-- **What an atomic batch is refused with** for the sake of its items. If an outer check is on a name whose target the caller may not see, the batch
    is refused as if that name led nowhere, with the cause that such a check has by then. -/
def BatchRefusal (p : Pending) (s : server.Status) : Prop :=
  Pick (p.verdict.concealed = true ∧ p.verdict.reason ≠ none) (fun o => p.verdict.reason = o) (fun o => p.batch_denial = o) (some s)

/-- An atomic batch refuses once the operation's own checks are done. -/
def DeferredRefusal (p : Pending) (s : server.Status) : Prop :=
  ∃ outer, p.refuse_after = some outer ∧ outer.val ≤ p.cursor.val ∧ BatchRefusal p s

theorem BatchRefusal.some {p : Pending} (batch : p.batch_denial ≠ none) : ∃ s, BatchRefusal p s := by
  by_cases h : p.verdict.concealed = true ∧ p.verdict.reason ≠ none
  · obtain ⟨s, at_⟩ := Option.ne_none_iff_exists'.mp h.2
    exact ⟨s, .inl ⟨h, at_⟩⟩
  · obtain ⟨s, at_⟩ := Option.ne_none_iff_exists'.mp batch
    exact ⟨s, .inr ⟨h, at_⟩⟩

private theorem batch_refusal (p : Pending) : ∃ o, Pending.batch_refusal p = .ok o ∧ ∀ s, o = some s ↔ BatchRefusal p s := by
  unfold Pending.batch_refusal BatchRefusal
  by_cases h : p.verdict.concealed = true ∧ p.verdict.reason ≠ none
  · refine ⟨p.verdict.reason, ?_, by simp only [pick_true h]; simp⟩
    obtain ⟨s, at_⟩ := Option.ne_none_iff_exists'.mp h.2
    simp [verdict_is_concealed, h.1, verdict_cause, at_]
  · refine ⟨p.batch_denial, ?_, by simp only [pick_false h]; simp⟩
    cases veiled : p.verdict.concealed
    · simp [verdict_is_concealed, veiled, core.option.Option.as_ref]
    · have none_ : p.verdict.reason = none := Classical.byContradiction fun ne => h ⟨veiled, ne⟩
      simp [verdict_is_concealed, veiled, verdict_cause, none_, core.option.Option.as_ref]

def AllFailedStatus (p : Pending) (s : server.Status) : Prop :=
  ∃ entries, s = ⟨.AllFailed p.all_failed entries, p.domain, Vec.new _⟩ ∧
    Handler.Indexed 0 p.statuses.val entries.val

private theorem all_failed_exact (p : Pending) :
    Gives Eq (server.Status.all_failed p.domain p.all_failed p.statuses) (AllFailedStatus p) := by
  obtain ⟨entries, call, filed⟩ := Handler.all_failed p.domain p.all_failed p.statuses
  rw [call]
  refine (ret (V := Eq) rfl).same ?_
  intro s
  constructor
  · rintro ⟨other, rfl, h⟩
    rw [Slice.val_inj (h.unique filed)]
  · rintro rfl
    exact ⟨entries, rfl, filed⟩

/-- Some item lacks its row. -/
def LacksItem (xs : List (Option server.Status)) : Prop :=
  ∃ o ∈ xs, ∃ s, o = some s ∧ Handler.reason s.failure = .NotFound

theorem lacks_item (statuses : Slice (Option server.Status)) :
    Tests (server.flow.lacks_item statuses) (LacksItem statuses.val) := by
  unfold server.flow.lacks_item LacksItem
  refine Scan.any server.flow.lacks_item_loop.body
    (fun o : Option server.Status => ∃ s, o = some s ∧ Handler.reason s.failure = .NotFound) rfl (fun o rest => ?_) statuses.val
  cases o with
  | none => simp [server.flow.lacks_item_loop.body, core.slice.iter.IteratorSliceIter.next_cons]
  | some s =>
    cases code : Handler.reason s.failure <;>
      simp [server.flow.lacks_item_loop.body, core.slice.iter.IteratorSliceIter.next_cons, server.Status.code,
        Handler.status_reason, code, server.Code.Insts.CoreCmpPartialEqCode.eq, server.Code.read_discriminant]

/-- A row that the caller may know to be missing. An atomic batch has one answer for all its items. -/
def Missed (p : Pending) : Prop := p.missing = true ∨ p.partial = false ∧ LacksItem p.statuses.val

theorem lacks_resource (p : Pending) : Tests (Pending.lacks_resource p) (Missed p) := by
  unfold Pending.lacks_resource Missed
  cases p.missing with
  | true => exact ⟨true, rfl, by simp⟩
  | false =>
    cases p.partial with
    | true => exact ⟨false, rfl, by simp⟩
    | false =>
      obtain ⟨b, run, means⟩ := lacks_item (Vec.deref p.statuses)
      exact ⟨b, run, by simpa using means⟩

/-- An atomic batch has one answer for all its requests. Where one lacks its row or is unbindable and another uses a
    name whose target the caller may not see, that answer must not be about the missing row or invalid argument: a name
    that leads nowhere would have refused the batch. -/
def Conceals (p : Pending) : Prop :=
  p.partial = false ∧ (Missed p ∨ p.unbound = true) ∧ (p.verdict.concealed = true ∨ ∃ v ∈ p.verdicts.val, v.concealed = true)

private theorem conceals_absence (p : Pending) : Tests (Pending.conceals_absence p) (Conceals p) := by
  have scan {step : server.verdict.Verdict → core.slice.iter.Iter server.verdict.Verdict →
        Result (ControlFlow (core.slice.iter.Iter server.verdict.Verdict) Bool)}
      (hbody : ∀ it, step p.verdict it = do
        let (o, it1) ← core.slice.iter.IteratorSliceIter.next it
        match o with
        | none => let b ← server.verdict.Verdict.is_concealed p.verdict; Result.ok (ControlFlow.done b)
        | some v => let b ← server.verdict.Verdict.is_concealed v; if b then Result.ok (ControlFlow.done true) else Result.ok (ControlFlow.cont it1))
      (vs : List server.verdict.Verdict) :
      Tests (iterate (fun it => step p.verdict it) (vs.length + 1) ⟨vs⟩)
        (p.verdict.concealed = true ∨ ∃ v ∈ vs, v.concealed = true) := by
    induction vs with
    | nil => exact ⟨p.verdict.concealed, SchemaRules.iterate_done (by simp [hbody, verdict_is_concealed]), by simp⟩
    | cons v vs ih =>
      cases veiled : v.concealed with
      | true =>
        exact ⟨true, SchemaRules.iterate_done (by simp [hbody,
          core.slice.iter.IteratorSliceIter.next_cons, verdict_is_concealed, veiled]), by simp [veiled]⟩
      | false =>
        rw [List.length_cons, SchemaRules.iterate_step (x' := ⟨vs⟩) (by simp [hbody,
          core.slice.iter.IteratorSliceIter.next_cons, verdict_is_concealed, veiled])]
        exact ih.same (by simp [veiled])
  unfold Pending.conceals_absence Conceals
  cases whole : p.partial with
  | true => exact ⟨false, by simp, by simp⟩
  | false =>
    obtain ⟨b, run, means⟩ := lacks_resource p
    cases b with
    | true =>
      obtain ⟨c, found, says⟩ := scan (step := Pending.conceals_absence_loop0.body) (fun _ => rfl) p.verdicts.val
      have found : Pending.conceals_absence_loop0 ⟨p.verdicts.val⟩ p.verdict = .ok c := found
      exact ⟨c, by simp [run, found, core.slice.Slice.iter], by simp [← means, says]⟩
    | false =>
      cases p.unbound with
      | false => exact ⟨false, by simp [run], by simp [← means]⟩
      | true =>
        obtain ⟨c, found, says⟩ := scan (step := Pending.conceals_absence_loop1.body) (fun _ => rfl) p.verdicts.val
        have found : Pending.conceals_absence_loop1 ⟨p.verdicts.val⟩ p.verdict = .ok c := found
        exact ⟨c, by simp [run, found, core.slice.Slice.iter], by simp [← means, says]⟩

/-- §4.3. Validation is reported once nothing is left to authorize. A missing resource is reported before anything that
    is wrong with the request, and an atomic batch with an unbindable item beside a hidden name also reports NOT_FOUND. -/
def Validates (p : Pending) : PreflightReply → Prop :=
  Pick (Missed p ∨ p.partial = false ∧ p.unbound = true ∧ p.hides_missing = true) (· = .Err (Handler.absent p.domain))
    (Pick (p.partial = true)
      (Pick (EveryItemFailed p.statuses.val)
        (Pick (p.cursor.val < p.tasks.val.length ∧ (OperationFallback p).isSome)
          (fun r => ∃ fallback, OperationFallback p = some fallback ∧ r = .Err fallback)
          (fun r => ∃ s, AllFailedStatus p s ∧ r = .Err s))
        (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩) (· = .Ok ())))
      (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩)
        (FirstItemRefusal p.statuses.val)))

/-- Remaining policy work withholds validation diagnostics, even for a dry run. -/
def Preflights (p : Pending) : PreflightReply → Prop :=
  Pick (∃ s, FinalRefusal p s) (fun r => ∃ s, FinalRefusal p s ∧ r = .Err s)
    (Pick (∃ s, DeferredRefusal p s) (fun r => ∃ s, DeferredRefusal p s ∧ r = .Err s)
      (Pick (AwaitingPolicy p) (· = .Ok ())
        (Pick (Conceals p ∧ ∃ s, BatchRefusal p s) (fun r => ∃ s, BatchRefusal p s ∧ r = .Err s) (Validates p))))

private theorem final_refusal (p : Pending) :
    ∃ o, Pending.final_refusal p = .ok o ∧ ∀ s, o = some s ↔ FinalRefusal p s := by
  unfold Pending.final_refusal FinalRefusal
  by_cases lt : p.cursor.val < p.tasks.val.length
  · have more : p.cursor < Vec.len p.tasks := by change p.cursor.val < _; simpa
    exact ⟨none, by simp [more], by simp; omega⟩
  · have stop : ¬ p.cursor < Vec.len p.tasks := by change ¬ p.cursor.val < _; simpa using lt
    exact ⟨p.verdict.said, by simp [stop, verdict_refusal], by simp [Nat.le_of_not_gt lt]⟩

private theorem deferred_refusal (p : Pending) :
    ∃ o, Pending.deferred_refusal p = .ok o ∧ ∀ s, o = some s ↔ DeferredRefusal p s := by
  unfold Pending.deferred_refusal DeferredRefusal
  cases p.refuse_after with
  | none => exact ⟨none, rfl, by simp⟩
  | some outer =>
    by_cases lt : p.cursor < outer
    · exact ⟨none, by simp [lt], by simpa using fun s h => absurd (show p.cursor.val < outer.val from lt) (Nat.not_lt.mpr h)⟩
    · have there : outer.val ≤ p.cursor.val := Nat.le_of_not_gt lt
      obtain ⟨o, run, means⟩ := batch_refusal p
      exact ⟨o, by simp [lt, run], by simpa [there] using means⟩

private theorem validate (p : Pending) : Gives Eq (Pending.validate p) (Validates p) := by
  have invalid := (Handler.constructors p.domain).1
  have told : Gives Eq (do
      let s ← alloc.string.String.deref p.domain
      let s1 ← server.Status.not_found s
      Result.ok (core.result.Result.Err s1 : PreflightReply)) (· = .Err (Handler.absent p.domain)) := by
    simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, Handler.missing]; exact ret rfl
  have allFailed : Gives Eq (do
      let s1 ← alloc.string.String.deref p.domain
      let s2 ← alloc.string.String.deref p.all_failed
      let s3 := Vec.deref p.statuses
      let s4 ← server.Status.all_failed s1 s2 s3
      Result.ok (core.result.Result.Err s4 : PreflightReply)) (fun r => ∃ s, AllFailedStatus p s ∧ r = .Err s) :=
    known rfl (known rfl (SchemaRules.bind_fact (all_failed_exact p) (fun _ _ => ret rfl)))
  have items : Gives Eq (Pending.validate_items p)
      (Pick (EveryItemFailed p.statuses.val)
        (Pick (p.cursor.val < p.tasks.val.length ∧ (OperationFallback p).isSome)
          (fun r => ∃ fallback, OperationFallback p = some fallback ∧ r = .Err fallback)
          (fun r => ∃ s, AllFailedStatus p s ∧ r = .Err s))
        (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩) (· = .Ok ()))) := by
    unfold Pending.validate_items
    obtain ⟨b, run, means⟩ := every_item_failed_exact p.statuses
    simp only [Vec.deref_eq, run, bind_ok]
    refine pick_iff means (fun _ => ?_) (fun _ => pick (fun _ => known rfl (known invalid (ret rfl))) (fun _ => ret rfl))
    by_cases lt : p.cursor.val < p.tasks.val.length
    · have more : p.cursor < Vec.len p.tasks := by change p.cursor.val < _; simpa
      simp only [more, ite_true, operation_fallback, bind_ok]
      cases OperationFallback p with
      | none => exact allFailed.same fun r => by simp [Pick]
      | some fb => exact (ret rfl).same fun r => by simp [Pick, lt]
    · have stop : ¬ p.cursor < Vec.len p.tasks := by change ¬ p.cursor.val < _; simpa using lt
      simp only [stop, ite_false]
      exact allFailed.same fun r => by simp [Pick, lt]
  have rest : Gives Eq (if p.partial then Pending.validate_items p else if p.invalid then (do
        let s ← alloc.string.String.deref p.domain
        let s1 ← server.Status.invalid_argument s
        Result.ok (core.result.Result.Err s1 : PreflightReply)) else server.flow.first_failure (Vec.deref p.statuses))
      (Pick (p.partial = true)
        (Pick (EveryItemFailed p.statuses.val)
          (Pick (p.cursor.val < p.tasks.val.length ∧ (OperationFallback p).isSome)
            (fun r => ∃ fallback, OperationFallback p = some fallback ∧ r = .Err fallback)
            (fun r => ∃ s, AllFailedStatus p s ∧ r = .Err s))
          (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩) (· = .Ok ())))
        (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩)
          (FirstItemRefusal p.statuses.val))) :=
    pick (fun _ => items) (fun _ => pick (fun _ => known rfl (known invalid (ret rfl))) (fun _ => first_status _))
  unfold Pending.validate Validates
  obtain ⟨b, run, means⟩ := lacks_resource p
  simp only [run, bind_ok]
  cases b with
  | true =>
    simp only [ite_true]
    rw [pick_true (.inl (means.mp rfl))]
    exact told
  | false =>
    have noMiss : ¬ Missed p := fun h => Bool.false_ne_true (means.mpr h)
    simp only [Bool.false_eq_true, ite_false, noMiss, false_or]
    cases part : p.partial with
    | true =>
      simp only [part, ite_true, Bool.true_eq_false, false_and] at rest ⊢
      rw [pick_false not_false]
      exact rest
    | false =>
      simp only [part, Bool.false_eq_true, ite_false, true_and] at rest ⊢
      cases p.unbound with
      | false =>
        simp only [Bool.false_eq_true, ite_false, false_and]
        rw [pick_false not_false]
        exact rest
      | true =>
        simp only [ite_true, true_and]
        cases p.hides_missing with
        | true =>
          simp only [ite_true]
          rw [pick_true trivial]
          exact told
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [pick_false not_false]
          exact rest

theorem preflight (p : Pending) : Gives Eq (Pending.preflight p) (Preflights p) := by
  have choose {o : Option server.Status} {P : server.Status → Prop} (means : ∀ s, o = some s ↔ P s)
      {x : Result PreflightReply} {Q} (rest : o = none → Gives Eq x Q) :
      Gives Eq (match o with
        | none => x
        | some denial => do
          let s ← server.Status.Insts.CoreCloneClone.clone denial
          Result.ok (.Err s)) (Pick (∃ s, P s) (fun r => ∃ s, P s ∧ r = .Err s) Q) := by
    cases o with
    | none =>
      have no : ¬ ∃ s, P s := fun ⟨s, h⟩ => by cases (means s).mpr h
      rw [pick_false no]; exact rest rfl
    | some d =>
      have only : ∀ s, P s ↔ s = d := fun s => (means s).symm.trans (by simp [eq_comm])
      simp only [only, exists_eq, pick_true, exists_eq_left, Handler.statusClone, bind_ok]
      exact ret rfl
  obtain ⟨o, first, isFirst⟩ := final_refusal p
  obtain ⟨o', next, isNext⟩ := deferred_refusal p
  obtain ⟨b, await, awaiting⟩ := awaiting_policy p
  obtain ⟨c, conceals, veiled⟩ := conceals_absence p
  obtain ⟨o'', last, isLast⟩ := batch_refusal p
  unfold Pending.preflight Preflights
  simp only [first, next, await, conceals, last, bind_ok]
  refine choose isFirst (fun _ => choose isNext (fun _ => pick_iff awaiting (fun _ => ret rfl) (fun _ => ?_)))
  cases c with
  | false =>
    have no : ¬ (Conceals p ∧ ∃ s, BatchRefusal p s) := fun h => Bool.noConfusion (veiled.mpr h.1)
    rw [pick_false no]; exact validate p
  | true =>
    simp only [veiled.mp rfl, true_and]
    exact choose isLast fun _ => validate p

end AuthzProof.Enforcement
