module
public import AuthzProof.FlowState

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

private theorem first_scan (v : Vec (Option server.Status)) (xs : List (Option server.Status))
    (i : Std.Usize) (tail : v.val.drop i.val = xs) (fit : i.val + xs.length = v.val.length) :
    ∃ steps r, steps ≤ xs.length + 1 ∧
      Runs (Pending.preflight_loop0.body v) i steps (.ok r) ∧
      ∀ r', FirstItemRefusal xs r' ↔ r' = r := by
  induction xs generalizing i with
  | nil =>
    have stop : ¬ i < Vec.len v := by change ¬ i.val < (Vec.len v).val; simp at fit ⊢; omega
    refine ⟨1, .Ok (), by decide, .done (by simp [Pending.preflight_loop0.body, stop]), ?_⟩
    intro r
    cases r with
    | Ok u => cases u; simp [FirstItemRefusal]
    | Err s => simp [FirstItemRefusal, Scan.First]
  | cons s xs ih =>
    have lt : i.val < v.val.length := by simp at fit; omega
    have more : i < Vec.len v := by change i.val < (Vec.len v).val; simpa
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at tail
    have readStatus := Slice.index_usize_of_lt v i lt
    cases s with
    | some s =>
      refine ⟨1, .Err s, by simp, .done ?_, ?_⟩
      · simp [Pending.preflight_loop0.body, more, Vec.index_usize_eq, readStatus, tail.1, Handler.statusClone]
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
      · simp [Pending.preflight_loop0.body, more, Vec.index_usize_eq, readStatus, tail.1, inc]
      · intro r'
        cases r' with
        | Ok u => simpa [FirstItemRefusal] using spec (.Ok u)
        | Err s => simpa [FirstItemRefusal, Scan.First.cons] using spec (.Err s)

private theorem first_status (v : Vec (Option server.Status)) :
    Gives Eq (Pending.preflight_loop0 v ⟨0,by decide⟩) (FirstItemRefusal v.val) := by
  obtain ⟨_, r, bound, run, spec⟩ := first_scan v v.val ⟨0,by decide⟩ rfl (Nat.zero_add _)
  exact ⟨r, r, run.iterate_eq (Nat.le_trans bound v.bound), rfl, spec⟩

def AtomicRefusal (p : Pending) (s : server.Status) : Prop :=
  ∃ outer, p.refuse_after = some outer ∧ outer.val ≤ p.cursor.val ∧ p.batch_denial = some s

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

/-- A known atomic refusal is gated by the outer phase. Remaining policy
work withholds validation diagnostics, even for a dry run. -/
def Preflights (p : Pending) : PreflightReply → Prop :=
  Pick (∃ s, AtomicRefusal p s) (fun r => ∃ s, AtomicRefusal p s ∧ r = .Err s)
    (Pick (AwaitingPolicy p) (· = .Ok ())
      (Pick (p.missing = true) (· = .Err (Handler.absent p.domain))
        (Pick (p.partial = true ∧ EveryItemFailed p.statuses.val)
          (fun r => ∃ s, AllFailedStatus p s ∧ r = .Err s)
          (Pick (p.invalid = true) (· = .Err ⟨.Single .InvalidArgument, p.domain, Vec.new _⟩)
            (Pick (p.partial = true) (· = .Ok ()) (FirstItemRefusal p.statuses.val))))))

private theorem pick_true (a b : α → Prop) : Pick True a b = a :=
  funext fun x => by simp [Pick]

private theorem pick_false (a b : α → Prop) : Pick False a b = b :=
  funext fun x => by simp [Pick]

theorem preflight (p : Pending) : Gives Eq (Pending.preflight p) (Preflights p) := by
  obtain ⟨b, await, awaitIff⟩ := awaiting_policy p
  obtain ⟨c, failed, failedIff⟩ := every_item_failed_exact p.statuses
  obtain ⟨s, _, allRun, rfl, allSpec⟩ := all_failed_exact p
  obtain ⟨r, _, scan, rfl, scanSpec⟩ := first_status p.statuses
  have scan1 : Pending.preflight_loop1 p.statuses ⟨0,by decide⟩ = .ok r := scan
  have scan3 : Pending.preflight_loop3 p.statuses ⟨0,by decide⟩ = .ok r := scan
  have scan5 : Pending.preflight_loop5 p.statuses ⟨0,by decide⟩ = .ok r := scan
  have invalid := (Handler.constructors p.domain).1
  unfold Pending.preflight Preflights
  by_cases atomic : ∃ s, AtomicRefusal p s
  · obtain ⟨refusal, outer, after, ordering, denial⟩ := atomic
    have reached : outer ≤ p.cursor := ordering
    simp [after, reached, denial, Handler.statusClone, pick_true, AtomicRefusal, ordering]
    exact ret rfl
  simp [atomic, pick_false]
  cases after : p.refuse_after
  case' some outer =>
    by_cases reached : outer ≤ p.cursor
    all_goals simp only [reached, ite_true, ite_false]
    case' pos =>
      have noDenial : p.batch_denial = none := by
        cases denial : p.batch_denial with
        | none => rfl
        | some refusal => exact (atomic ⟨refusal, outer, after, reached, denial⟩).elim
      simp only [noDenial]
  all_goals
    cases b <;>
      simp [await, ← awaitIff, pick_true, pick_false]
  all_goals first | exact ret rfl | skip
  all_goals
    cases p.missing <;>
      simp [pick_true, pick_false, alloc.string.String.deref, alloc.string.String.as_str, Handler.missing]
  all_goals first | exact ret rfl | skip
  all_goals
    cases p.partial <;> cases c <;>
      simp [pick_true, pick_false, failed, ← failedIff, allRun, allSpec]
  all_goals first | exact ret rfl | skip
  all_goals
    cases p.invalid <;> simp [pick_true, pick_false, invalid, scan1, scan3, scan5]
  all_goals first | exact ret rfl | exact (ret rfl).same scanSpec

end AuthzProof.Enforcement
