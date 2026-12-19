module
public import AuthzProof.Laws

/-! Agreement at one snapshot (§1.2), using the originating grant as the
    identity of an evaluation (§3.3). Missing and contradictory observations
    establish neither success nor reported failure. -/
@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter (Iter)

namespace AuthzProof.Evidence

private theorem agrees_unique {xs : List (α × β)} {key : α} {a b : β}
    (ha : Agrees xs key a) (hb : Agrees xs key b) : a = b :=
  hb.2 a ha.1

theorem no_agreement_iff (xs : List (α × β)) (key : α) :
    (∀ value, ¬ Agrees xs key value) ↔
      (∀ value, (key, value) ∉ xs) ∨
        ∃ a b, (key, a) ∈ xs ∧ (key, b) ∈ xs ∧ a ≠ b := by
  classical
  constructor
  · intro unknown
    by_cases unseen : ∀ value, (key, value) ∉ xs
    · exact .inl unseen
    · have present : ∃ a, (key, a) ∈ xs :=
        Classical.byContradiction fun absent => unseen (fun a ha => absent ⟨a, ha⟩)
      obtain ⟨a, ha⟩ := present
      have conflict : ∃ b, (key, b) ∈ xs ∧ b ≠ a :=
        Classical.byContradiction fun consistent =>
          unknown a ⟨ha, fun b hb => Classical.byContradiction
          (fun different => consistent ⟨b, hb, different⟩)⟩
      obtain ⟨b, hb, different⟩ := conflict
      exact .inr ⟨a, b, ha, hb, Ne.symm different⟩
  · rintro (unseen | ⟨a, b, ha, hb, different⟩) v h
    · exact unseen v h.1
    · exact different ((h.2 a ha).trans (h.2 b hb).symm)

/-- The accumulator accounts for an agreed observation in the consumed prefix.
    Only an observation of the queried key can contribute to agreement. -/
private def Lookup (xs : List (α × β)) (key : α) (seen answer : Option β) : Prop :=
  ∀ v, answer = some v ↔
    (seen = some v ∨ (key, v) ∈ xs) ∧
      (∀ prior, seen = some prior → prior = v) ∧
      (∀ other, (key, other) ∈ xs → other = v)

private theorem lookup_runs {key : α}
    {body : Iter (α × β) × Option β →
      Result (ControlFlow (Iter (α × β) × Option β) (Option β))}
    (empty : ∀ seen, body (⟨[]⟩, seen) = .ok (.done seen))
    (skip : ∀ k v xs seen, k ≠ key →
      body (⟨(k, v) :: xs⟩, seen) = .ok (.cont (⟨xs⟩, seen)))
    (first : ∀ v xs,
      body (⟨(key, v) :: xs⟩, none) = .ok (.cont (⟨xs⟩, some v)))
    (consistent : ∀ v xs,
      body (⟨(key, v) :: xs⟩, some v) = .ok (.cont (⟨xs⟩, some v)))
    (conflict : ∀ v prior xs, prior ≠ v →
      body (⟨(key, v) :: xs⟩, some prior) = .ok (.done none))
    (xs : List (α × β)) (seen : Option β) :
    ∃ n answer, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, seen) n (.ok answer) ∧
      Lookup xs key seen answer := by
  induction xs generalizing seen with
  | nil =>
    refine ⟨1, seen, Nat.le_refl _, .done (empty seen), ?_⟩
    intro v
    simp only [List.not_mem_nil, or_false, false_implies, implies_true, and_true]
    exact ⟨fun h => ⟨h, fun _ hp => Option.some.inj (hp.symm.trans h)⟩, And.left⟩
  | cons head xs ih =>
    obtain ⟨k, v⟩ := head
    by_cases same : k = key
    · subst k
      cases seen with
      | none =>
        obtain ⟨n, answer, bound, run, law⟩ := ih (some v)
        refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont (first v xs) run, ?_⟩
        intro value
        rw [law value]
        simp only [List.mem_cons, Prod.mk.injEq, true_and, Option.some.injEq,
          reduceCtorEq, false_or, false_implies]
        grind
      | some prior =>
        by_cases same : prior = v
        · subst prior
          obtain ⟨n, answer, bound, run, law⟩ := ih (some v)
          refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont (consistent v xs) run, ?_⟩
          intro value
          rw [law value]
          simp only [List.mem_cons, Prod.mk.injEq, true_and, Option.some.injEq]
          grind
        · refine ⟨1, none, Nat.succ_le_succ (Nat.zero_le _),
            .done (conflict v prior xs same), ?_⟩
          intro value
          simp only [reduceCtorEq, false_iff, Option.some.injEq]
          rintro ⟨_, priorAgrees, allAgree⟩
          exact same ((priorAgrees prior rfl).trans (allAgree v List.mem_cons_self).symm)
    · obtain ⟨n, answer, bound, run, law⟩ := ih seen
      refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont (skip k v xs seen same) run, ?_⟩
      intro value
      simpa only [List.mem_cons, Prod.mk.injEq, Ne.symm same, false_and, false_or] using law value

theorem predicate (eq : TextEquality) (f : policy.Facts) (key : name.Text) :
    ∃ answer, policy.Facts.predicate f key = .ok answer ∧
      ∀ value, answer = some value ↔ Agrees f.predicates.val key value := by
  unfold TextEquality at eq
  let body := fun (it, seen) => policy.Facts.predicate_loop.body key it seen
  have step := @lookup_runs name.Text Bool key body
    (fun _ => rfl)
    (by intros; simp [body, policy.Facts.predicate_loop.body, *])
    (by intros; simp [body, policy.Facts.predicate_loop.body, eq])
    (by intros; simp [body, policy.Facts.predicate_loop.body, eq])
    (by intro v prior xs h; cases prior <;> cases v <;> simp_all
          [body, policy.Facts.predicate_loop.body])
  obtain ⟨n, answer, bound, run, law⟩ := step f.predicates.val none
  refine ⟨answer, run.iterate_eq bound, ?_⟩
  intro value
  simpa [Agrees] using law value

theorem predicate_some_iff (eq : TextEquality) (f : policy.Facts) (key : name.Text)
    (value : Bool) :
    policy.Facts.predicate f key = .ok (some value) ↔ Agrees f.predicates.val key value := by
  obtain ⟨answer, computation, law⟩ := predicate eq f key
  rw [computation, Result.ok.injEq, law]

theorem predicate_none_iff (eq : TextEquality) (f : policy.Facts) (key : name.Text) :
    policy.Facts.predicate f key = .ok none ↔ ∀ value, ¬ Agrees f.predicates.val key value := by
  obtain ⟨answer, computation, law⟩ := predicate eq f key
  rw [computation, Result.ok.injEq]
  cases answer <;> simp [← law]

theorem evaluation (f : policy.Facts) (source : Std.Usize) :
    ∃ answer, policy.Facts.evaluation f source = .ok answer ∧
      ∀ value, answer = some value ↔ Agrees f.evaluations.val source value := by
  let body := fun (it, seen) => policy.Facts.evaluation_loop.body source it seen
  have step := @lookup_runs Std.Usize policy.Fault source body
    (fun _ => rfl)
    (by intros; simp [body, policy.Facts.evaluation_loop.body, *])
    (by intros; simp [body, policy.Facts.evaluation_loop.body])
    (by intro v xs; cases v <;> simp [body, policy.Facts.evaluation_loop.body] <;> rfl)
    (by intro v prior xs h; cases prior <;> cases v <;> simp_all
          [body, policy.Facts.evaluation_loop.body] <;> rfl)
  obtain ⟨n, answer, bound, run, law⟩ := step f.evaluations.val none
  refine ⟨answer, run.iterate_eq bound, ?_⟩
  intro value
  simpa [Agrees] using law value

theorem evaluation_some_iff (f : policy.Facts) (source : Std.Usize) (value : policy.Fault) :
    policy.Facts.evaluation f source = .ok (some value) ↔ Agrees f.evaluations.val source value := by
  obtain ⟨answer, computation, law⟩ := evaluation f source
  rw [computation, Result.ok.injEq, law]

theorem evaluation_none_iff (f : policy.Facts) (source : Std.Usize) :
    policy.Facts.evaluation f source = .ok none ↔
      ∀ value, ¬ Agrees f.evaluations.val source value := by
  obtain ⟨answer, computation, law⟩ := evaluation f source
  rw [computation, Result.ok.injEq]
  cases answer <;> simp [← law]

private theorem selects_runs (eq : TextEquality) (key : name.Text) (xs : List name.Text) :
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (policy.Rule.selects_loop.body key) ⟨xs⟩ n (.ok (decide (key ∈ xs))) := by
  unfold TextEquality at eq
  induction xs with
  | nil => exact ⟨1, Nat.le_refl _, .done rfl⟩
  | cons candidate xs ih =>
    by_cases same : candidate = key
    · subst candidate
      simp only [List.mem_cons_self, decide_true]
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le _),
        .done (by simp [policy.Rule.selects_loop.body, eq])⟩
    · obtain ⟨n, bound, run⟩ := ih
      simp only [List.mem_cons, Ne.symm same, false_or]
      exact ⟨n + 1, Nat.succ_le_succ bound,
        .cont (by simp [policy.Rule.selects_loop.body, eq, same]) run⟩

theorem selects (eq : TextEquality) (r : policy.Rule) (key : name.Text) :
    policy.Rule.selects r key = .ok (decide (key ∈ r.keys.val)) := by
  obtain ⟨_, bound, run⟩ := selects_runs eq key r.keys.val
  exact run.iterate_eq bound

theorem unknown :
    policy.Facts.unknown = .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩ := rfl

private theorem text_from_str (key : Str) :
    name.Text.Insts.CoreConvertFromShared0Str.from key = .ok key.bytes := by
  unfold name.Text.Insts.CoreConvertFromShared0Str.from
  have copy : alloc.slice.Slice.to_vec core.clone.CloneU8 key.bytes = .ok key.bytes :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr (by intros; rfl)
  simp only [core.str.Str.as_bytes, copy, bind_ok]

/-- An append either preserves all existing pairs and adds exactly the new
    report, or reaches the model's element-count bound. -/
theorem predicate_result (f : policy.Facts) (key : Str) (value : Bool) :
    (∃ out, policy.Facts.predicate_result f key value = .ok out ∧
      out.predicates.val = f.predicates.val ++ [(key.bytes, value)] ∧
      out.evaluations = f.evaluations) ∨
    (policy.Facts.predicate_result f key value = .fail .maximumSizeExceeded ∧
      UScalarTy.Usize.size ≤ f.predicates.val.length + 1) := by
  unfold policy.Facts.predicate_result
  simp only [text_from_str, bind_ok]
  by_cases fits : f.predicates.val.length + 1 < UScalarTy.Usize.size
  · rw [alloc.vec.Vec.push_of_lt _ _ fits, bind_ok]
    exact .inl ⟨_, rfl, rfl, rfl⟩
  · rw [alloc.vec.Vec.push_eq_fail_iff.mpr ⟨Nat.le_of_not_gt fits, rfl⟩, bind_fail]
    exact .inr ⟨rfl, Nat.le_of_not_gt fits⟩

theorem evaluation_result (f : policy.Facts) (grant : policy.Evaluation) (value : policy.Fault) :
    (∃ out, policy.Facts.evaluation_result f grant value = .ok out ∧
      out.predicates = f.predicates ∧
      out.evaluations.val = f.evaluations.val ++ [(grant.source, value)]) ∨
    (policy.Facts.evaluation_result f grant value = .fail .maximumSizeExceeded ∧
      UScalarTy.Usize.size ≤ f.evaluations.val.length + 1) := by
  unfold policy.Facts.evaluation_result
  by_cases fits : f.evaluations.val.length + 1 < UScalarTy.Usize.size
  · rw [alloc.vec.Vec.push_of_lt _ _ fits, bind_ok]
    exact .inl ⟨_, rfl, rfl, rfl⟩
  · rw [alloc.vec.Vec.push_eq_fail_iff.mpr ⟨Nat.le_of_not_gt fits, rfl⟩, bind_fail]
    exact .inr ⟨rfl, Nat.le_of_not_gt fits⟩

private theorem facts_eq {a b : policy.Facts} (p : a.predicates = b.predicates)
    (e : a.evaluations = b.evaluations) : a = b := by
  cases a
  cases b
  cases p
  cases e
  rfl

private theorem append_fits {old out : alloc.vec.Vec α} {x : α}
    (append : out.val = old.val ++ [x]) : old.val.length + 1 < UScalarTy.Usize.size := by
  simpa only [append, List.length_append, List.length_cons, List.length_nil] using out.bound

theorem predicate_result_ok_iff (f : policy.Facts) (key : Str) (value : Bool)
    (out : policy.Facts) :
    policy.Facts.predicate_result f key value = .ok out ↔
      out.predicates.val = f.predicates.val ++ [(key.bytes, value)] ∧
      out.evaluations = f.evaluations := by
  rcases predicate_result f key value with ⟨actual, computation, old, unchanged⟩ | ⟨failed, full⟩
  · rw [computation, Result.ok.injEq]
    exact ⟨fun same => same ▸ ⟨old, unchanged⟩,
      fun ⟨new, other⟩ => facts_eq (Slice.val_inj (old.trans new.symm))
        (unchanged.trans other.symm)⟩
  · rw [failed]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨append, _⟩ => Nat.not_lt_of_ge full (append_fits append)

theorem predicate_result_fail_iff (f : policy.Facts) (key : Str) (value : Bool) (error : Error) :
    policy.Facts.predicate_result f key value = .fail error ↔
      UScalarTy.Usize.size ≤ f.predicates.val.length + 1 ∧ error = .maximumSizeExceeded := by
  rcases predicate_result f key value with ⟨_, computation, append, _⟩ | ⟨failed, full⟩
  · simp [computation, Nat.not_le_of_lt (append_fits append)]
  · simp [failed, full, eq_comm]

theorem evaluation_result_ok_iff (f : policy.Facts) (grant : policy.Evaluation)
    (value : policy.Fault) (out : policy.Facts) :
    policy.Facts.evaluation_result f grant value = .ok out ↔
      out.predicates = f.predicates ∧
      out.evaluations.val = f.evaluations.val ++ [(grant.source, value)] := by
  rcases evaluation_result f grant value with ⟨actual, computation, unchanged, old⟩ | ⟨failed, full⟩
  · rw [computation, Result.ok.injEq]
    exact ⟨fun same => same ▸ ⟨unchanged, old⟩,
      fun ⟨other, new⟩ => facts_eq (unchanged.trans other.symm)
        (Slice.val_inj (old.trans new.symm))⟩
  · rw [failed]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨_, append⟩ => Nat.not_lt_of_ge full (append_fits append)

theorem evaluation_result_fail_iff (f : policy.Facts) (grant : policy.Evaluation)
    (value : policy.Fault) (error : Error) :
    policy.Facts.evaluation_result f grant value = .fail error ↔
      UScalarTy.Usize.size ≤ f.evaluations.val.length + 1 ∧ error = .maximumSizeExceeded := by
  rcases evaluation_result f grant value with ⟨_, computation, _, append⟩ | ⟨failed, full⟩
  · simp [computation, Nat.not_le_of_lt (append_fits append)]
  · simp [failed, full, eq_comm]

def EvaluationProven (r : policy.Rule) (f : policy.Facts) : Prop :=
  r.may_error = false ∨ Agrees f.evaluations.val r.source .Succeeded

def EvaluationFailed (r : policy.Rule) (f : policy.Facts) : Prop :=
  r.may_error = true ∧ Agrees f.evaluations.val r.source .Failed

def EvaluationUnknown (r : policy.Rule) (f : policy.Facts) : Prop :=
  r.may_error = true ∧ ∀ fault, ¬ Agrees f.evaluations.val r.source fault

def PredicateProven (r : policy.Rule) (f : policy.Facts) (value : Bool) : Prop :=
  (r.predicate = none ∧ value = true) ∨
    ∃ key, r.predicate = some key ∧ Agrees f.predicates.val key value

/-- Evidence from the original grant and its predicate. A reported failure
    suffices for `Error` even if the predicate is known false. -/
def Observed (r : policy.Rule) (f : policy.Facts) : policy.Evidence → Prop
  | .Satisfied => EvaluationProven r f ∧ PredicateProven r f true
  | .Unsatisfied => EvaluationProven r f ∧ PredicateProven r f false
  | .Unresolved =>
      EvaluationUnknown r f ∨ EvaluationProven r f ∧ ∀ value, ¬ PredicateProven r f value
  | .Error => EvaluationFailed r f

private theorem proven_not_failed {r : policy.Rule} {f : policy.Facts}
    (ready : EvaluationProven r f) (failed : EvaluationFailed r f) : False := by
  rcases ready with noRisk | passed
  · simp_all [EvaluationFailed]
  · cases agrees_unique passed failed.2

private theorem proven_not_unknown {r : policy.Rule} {f : policy.Facts}
    (ready : EvaluationProven r f) (unknown : EvaluationUnknown r f) : False := by
  rcases ready with noRisk | passed
  · simp_all [EvaluationUnknown]
  · exact unknown.2 _ passed

private theorem predicate_unique {r : policy.Rule} {f : policy.Facts} {v w : Bool}
    (first : PredicateProven r f v) (second : PredicateProven r f w) : v = w := by
  rcases first with ⟨noneHere, rfl⟩ | ⟨p, pHere, hp⟩ <;>
    rcases second with ⟨noneThere, rfl⟩ | ⟨q, qHere, hq⟩
  · rfl
  · rw [noneHere] at qHere
    contradiction
  · rw [noneThere] at pHere
    contradiction
  · have same := Option.some.inj (pHere.symm.trans qHere)
    exact agrees_unique hp (same ▸ hq)

theorem Observed.unique {r : policy.Rule} {f : policy.Facts} {a b : policy.Evidence}
    (first : Observed r f a) (second : Observed r f b) : a = b := by
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [Observed] at first second
    grind [proven_not_failed, proven_not_unknown, EvaluationUnknown, EvaluationFailed,
      predicate_unique]

theorem observation (eq : TextEquality) (r : policy.Rule) (f : policy.Facts) :
    ∃ answer, policy.Rule.observe r f = .ok answer ∧ Observed r f answer := by
  unfold policy.Rule.observe
  by_cases risk : r.may_error = true
  case' pos =>
    rw [ite_eq_left risk]
    obtain ⟨fault, computation, law⟩ := evaluation f r.source
    rw [computation, bind_ok]
    cases fault
    case none =>
      refine ⟨.Unresolved, rfl, .inl ⟨risk, fun v h => ?_⟩⟩
      cases (law v).mpr h
    case' some fault =>
      cases fault
      case Failed => exact ⟨.Error, rfl, ⟨risk, (law _).mp rfl⟩⟩
      case' Succeeded =>
        have ready : EvaluationProven r f := .inr ((law _).mp rfl)
  case' neg =>
    rw [ite_eq_right risk]
    have ready : EvaluationProven r f := .inl (by
      cases h : r.may_error
      · rfl
      · exact (risk h).elim)
  all_goals
    cases pred : r.predicate with
    | none => exact ⟨.Satisfied, rfl, ⟨ready, .inl ⟨pred, rfl⟩⟩⟩
    | some key =>
      obtain ⟨value, computation, law⟩ := predicate eq f key
      simp only [computation, bind_ok]
      cases value with
      | none =>
        refine ⟨.Unresolved, rfl, .inr ⟨ready, ?_⟩⟩
        intro v h
        rcases h with ⟨absent, _⟩ | ⟨key', present, agrees⟩
        · rw [pred] at absent
          contradiction
        · have same := Option.some.inj (pred.symm.trans present)
          cases (law v).mpr (same ▸ agrees)
      | some value =>
        cases value with
        | false => exact ⟨.Unsatisfied, rfl, ⟨ready, .inr ⟨key, pred, (law _).mp rfl⟩⟩⟩
        | true => exact ⟨.Satisfied, rfl, ⟨ready, .inr ⟨key, pred, (law _).mp rfl⟩⟩⟩

theorem observation_iff (eq : TextEquality) (r : policy.Rule) (f : policy.Facts)
    (answer : policy.Evidence) :
    policy.Rule.observe r f = .ok answer ↔ Observed r f answer := by
  obtain ⟨actual, computation, meaning⟩ := observation eq r f
  rw [computation, Result.ok.injEq]
  exact ⟨fun same => same ▸ meaning, meaning.unique⟩

section

private def emptyFacts : policy.Facts := ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩
private def root : name.Name := ⟨⟨[], by decide⟩⟩
private def owner : name.Text :=
  ⟨[⟨111, by decide⟩, ⟨119, by decide⟩, ⟨110, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩],
    by decide⟩
private def other : name.Text :=
  ⟨[⟨111, by decide⟩, ⟨116, by decide⟩, ⟨104, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩],
    by decide⟩
private def malformed : name.Text := ⟨[⟨255, by decide⟩], by decide⟩
private def source : Std.Usize := ⟨7, by decide⟩
private def maxSource : Std.Usize := ⟨18446744073709551615, by decide⟩

private def checkRule : policy.Rule :=
  ⟨root, ⟨[other, owner, owner], by decide⟩, .Forbid, some owner, true, false,
    ⟨[], by decide⟩, source⟩

private def report : policy.Evaluation := ⟨source, root, some owner, .Forbid⟩
private def ownerFalse : policy.Facts := ⟨⟨[(owner, false)], by decide⟩, ⟨[], by decide⟩⟩
private def faultReported : policy.Facts := { ownerFalse with
  evaluations := ⟨[(source, .Failed)], by decide⟩ }

private theorem append_predicate_check :
    (do
      let f ← policy.Facts.unknown
      policy.Facts.predicate_result f (Str.ofBytes [111, 119, 110, 101, 114]) false) =
      .ok ownerFalse := rfl

private theorem append_evaluation_check :
    policy.Facts.evaluation_result ownerFalse report .Failed = .ok faultReported := rfl

example :
    (do
      let f ← policy.Facts.unknown
      let f ← policy.Facts.predicate_result f (Str.ofBytes [111, 119, 110, 101, 114]) true
      policy.Facts.predicate_result f (Str.ofBytes [111, 119, 110, 101, 114]) false) =
      .ok ⟨⟨[(owner, true), (owner, false)], by decide⟩, ⟨[], by decide⟩⟩ := rfl

example :
    policy.Facts.evaluation_result faultReported report .Succeeded =
      .ok ⟨⟨[(owner, false)], by decide⟩,
        ⟨[(source, .Failed), (source, .Succeeded)], by decide⟩⟩ := rfl

example : policy.Facts.predicate emptyFacts owner = .ok none := rfl
example : policy.Facts.predicate ownerFalse owner = .ok (some false) := rfl
example : policy.Facts.predicate ownerFalse other = .ok none := rfl

-- Malformed UTF-8 has no safe Rust `Text` constructor; these are raw model
-- inputs to the lookup, which makes no validity assumption.
example :
    policy.Facts.predicate
      ⟨⟨[(malformed, false), (owner, true), (malformed, true), (owner, true)], by decide⟩,
        ⟨[], by decide⟩⟩ owner = .ok (some true) := rfl

example :
    policy.Facts.predicate
      ⟨⟨[(malformed, false), (owner, true), (malformed, true), (malformed, false)], by decide⟩,
        ⟨[], by decide⟩⟩ malformed = .ok none := rfl

example : policy.Facts.evaluation emptyFacts source = .ok none := rfl
example : policy.Facts.evaluation faultReported source = .ok (some .Failed) := rfl
example : policy.Facts.evaluation faultReported maxSource = .ok none := rfl

example :
    policy.Facts.evaluation
      ⟨⟨[], by decide⟩, ⟨[(maxSource, .Succeeded), (source, .Failed),
        (maxSource, .Succeeded)], by decide⟩⟩ maxSource = .ok (some .Succeeded) := rfl

example :
    policy.Facts.evaluation
      ⟨⟨[], by decide⟩, ⟨[(source, .Failed), (maxSource, .Failed),
        (source, .Succeeded), (source, .Failed)], by decide⟩⟩ source = .ok none := rfl

example : policy.Rule.selects { checkRule with keys := ⟨[], by decide⟩ } owner =
    .ok false := rfl
example : policy.Rule.selects checkRule owner = .ok true := rfl
example : policy.Rule.selects checkRule malformed = .ok false := rfl

example : policy.Rule.observe { checkRule with predicate := none, may_error := false }
    faultReported = .ok .Satisfied := rfl
example : policy.Rule.observe { checkRule with may_error := false } faultReported =
    .ok .Unsatisfied := rfl
example : policy.Rule.observe checkRule ownerFalse = .ok .Unresolved := rfl
example : policy.Rule.observe checkRule faultReported = .ok .Error := rfl

example :
    policy.Rule.observe checkRule
      { ownerFalse with evaluations := ⟨[(source, .Failed), (source, .Succeeded)], by decide⟩ } =
      .ok .Unresolved := rfl

example :
    policy.Rule.observe checkRule
      { emptyFacts with evaluations := ⟨[(source, .Succeeded)], by decide⟩ } =
      .ok .Unresolved := rfl

example :
    policy.Rule.observe checkRule
      ⟨⟨[(owner, true), (owner, false)], by decide⟩, ⟨[(source, .Succeeded)], by decide⟩⟩ =
      .ok .Unresolved := rfl

example :
    policy.Rule.observe checkRule
      { ownerFalse with evaluations := ⟨[(source, .Succeeded)], by decide⟩ } =
      .ok .Unsatisfied := rfl

private theorem observed_check :
    (do
      let f ← policy.Facts.unknown
      let f ← policy.Facts.predicate_result f (Str.ofBytes [111, 119, 110, 101, 114]) true
      let f ← policy.Facts.evaluation_result f report .Succeeded
      policy.Rule.observe checkRule f) = .ok .Satisfied := rfl

#reduce policy.Rule.observe checkRule faultReported
#reduce policy.Facts.evaluation_result faultReported report .Succeeded

#print axioms no_agreement_iff
#print axioms predicate
#print axioms predicate_some_iff
#print axioms predicate_none_iff
#print axioms evaluation
#print axioms evaluation_some_iff
#print axioms evaluation_none_iff
#print axioms selects
#print axioms unknown
#print axioms predicate_result
#print axioms predicate_result_ok_iff
#print axioms predicate_result_fail_iff
#print axioms evaluation_result
#print axioms evaluation_result_ok_iff
#print axioms evaluation_result_fail_iff
#print axioms Observed.unique
#print axioms observation
#print axioms observation_iff
#print axioms append_predicate_check
#print axioms append_evaluation_check
#print axioms observed_check

end
end AuthzProof.Evidence
