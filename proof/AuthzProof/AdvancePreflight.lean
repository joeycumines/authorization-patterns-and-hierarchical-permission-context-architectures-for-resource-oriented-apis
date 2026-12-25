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

/-- One of the operation's own names leads to what the caller may not see. -/
def Hides (p : Pending) : Prop := ∃ plan, p.plan = some plan ∧ HasHidden plan.operation.val

/-- **What an atomic batch is refused with** for the sake of its items. Where a name leads to what the caller may not see, it is refused as if that
    name led nowhere. The cause of that refusal is known by then. -/
def BatchRefusal (p : Pending) (s : server.Status) : Prop :=
  Pick (Hides p ∧ p.verdict.reason ≠ none) (fun o => p.verdict.reason = o) (fun o => p.batch_denial = o) (some s)

/-- An atomic batch refuses once the operation's own checks are done. -/
def DeferredRefusal (p : Pending) (s : server.Status) : Prop :=
  ∃ outer, p.refuse_after = some outer ∧ outer.val ≤ p.cursor.val ∧ BatchRefusal p s

theorem BatchRefusal.some {p : Pending} (batch : p.batch_denial ≠ none) : ∃ s, BatchRefusal p s := by
  by_cases h : Hides p ∧ p.verdict.reason ≠ none
  · obtain ⟨s, at_⟩ := Option.ne_none_iff_exists'.mp h.2
    exact ⟨s, .inl ⟨h, at_⟩⟩
  · obtain ⟨s, at_⟩ := Option.ne_none_iff_exists'.mp batch
    exact ⟨s, .inr ⟨h, at_⟩⟩

private theorem hides_target (p : Pending) : Tests (Pending.hides_target p) (Hides p) := by
  unfold Pending.hides_target Hides
  cases p.plan with
  | none => exact ⟨false, rfl, by simp⟩
  | some plan => simpa using has_hidden plan.operation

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

/-- §4.3. Validation is reported once nothing is left to authorize. An absence comes first. -/
def Validates (p : Pending) : PreflightReply → Prop :=
  Pick (p.missing = true) (· = .Err (Handler.absent p.domain))
    (Pick (p.partial = true)
      (Pick (EveryItemFailed p.statuses.val) (fun r => ∃ s, AllFailedStatus p s ∧ r = .Err s)
        (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩) (· = .Ok ())))
      (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩)
        (FirstItemRefusal p.statuses.val)))

/-- Remaining policy work withholds validation diagnostics, even for a dry run. -/
def Preflights (p : Pending) : PreflightReply → Prop :=
  Pick (∃ s, FinalRefusal p s) (fun r => ∃ s, FinalRefusal p s ∧ r = .Err s)
    (Pick (∃ s, DeferredRefusal p s) (fun r => ∃ s, DeferredRefusal p s ∧ r = .Err s)
      (Pick (AwaitingPolicy p) (· = .Ok ()) (Validates p)))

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
      obtain ⟨b, hides, means⟩ := hides_target p
      unfold BatchRefusal
      by_cases h : Hides p ∧ p.verdict.reason ≠ none
      · refine ⟨p.verdict.reason, ?_, by simp only [pick_true h]; simp [there]⟩
        obtain ⟨s, at_⟩ := Option.ne_none_iff_exists'.mp h.2
        simp [lt, hides, means.mpr h.1, verdict_cause, at_]
      · refine ⟨p.batch_denial, ?_, by simp only [pick_false h]; simp [there]⟩
        cases b
        · simp [lt, hides, core.option.Option.as_ref]
        · have none_ : p.verdict.reason = none := Classical.byContradiction fun ne => h ⟨means.mp rfl, ne⟩
          simp [lt, hides, verdict_cause, none_, core.option.Option.as_ref]

private theorem validate (p : Pending) : Gives Eq (Pending.validate p) (Validates p) := by
  have invalid := (Handler.constructors p.domain).1
  unfold Pending.validate Validates
  refine pick (fun _ => ?_) (fun _ => pick (fun _ => ?_) (fun _ => pick (fun _ => ?_) (fun _ => first_status _)))
  · simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, Handler.missing]; exact ret rfl
  · unfold Pending.validate_items
    obtain ⟨b, run, means⟩ := every_item_failed_exact p.statuses
    simp only [Vec.deref_eq, run, bind_ok]
    refine pick_iff means (fun _ => ?_) (fun _ => pick (fun _ => ?_) (fun _ => ret rfl))
    · exact known rfl (known rfl (SchemaRules.bind_fact (all_failed_exact p) (fun _ _ => ret rfl)))
    · exact known rfl (known invalid (ret rfl))
  · exact known rfl (known invalid (ret rfl))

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
  unfold Pending.preflight Preflights
  simp only [first, next, await, bind_ok]
  exact choose isFirst (fun _ => choose isNext (fun _ => pick_iff awaiting (fun _ => ret rfl) (fun _ => validate p)))

end AuthzProof.Enforcement
