module
public import AuthzProof.Cover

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

private theorem lookup_runs {key : γ} (label : α → γ)
    {body : Iter (α × β) × Option β →
      Result (ControlFlow (Iter (α × β) × Option β) (Option β))}
    (empty : ∀ seen, body (⟨[]⟩, seen) = .ok (.done seen))
    (skip : ∀ k v xs seen, label k ≠ key →
      body (⟨(k, v) :: xs⟩, seen) = .ok (.cont (⟨xs⟩, seen)))
    (first : ∀ k v xs, label k = key →
      body (⟨(k, v) :: xs⟩, none) = .ok (.cont (⟨xs⟩, some v)))
    (consistent : ∀ k v xs, label k = key →
      body (⟨(k, v) :: xs⟩, some v) = .ok (.cont (⟨xs⟩, some v)))
    (conflict : ∀ k v prior xs, label k = key → prior ≠ v →
      body (⟨(k, v) :: xs⟩, some prior) = .ok (.done none))
    (xs : List (α × β)) (seen : Option β) :
    ∃ n answer, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, seen) n (.ok answer) ∧
      Lookup (xs.map fun p => (label p.1, p.2)) key seen answer := by
  induction xs generalizing seen with
  | nil =>
    refine ⟨1, seen, Nat.le_refl _, .done (empty seen), ?_⟩
    intro v
    simp only [List.map_nil,List.not_mem_nil, or_false, false_implies, implies_true, and_true]
    exact ⟨fun h => ⟨h, fun _ hp => Option.some.inj (hp.symm.trans h)⟩, And.left⟩
  | cons head xs ih =>
    obtain ⟨k, v⟩ := head
    by_cases hit : label k = key
    · cases seen with
      | none =>
        obtain ⟨n, answer, bound, run, law⟩ := ih (some v)
        refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont (first k v xs hit) run, ?_⟩
        intro value
        rw [law value]
        simp only [List.map_cons,hit,List.mem_cons, Prod.mk.injEq, true_and, Option.some.injEq,
          reduceCtorEq, false_or, false_implies, implies_true]
        constructor
        · rintro ⟨head,earlier,all⟩
          exact ⟨head.imp Eq.symm id,fun w h => h.elim
            (fun eq => earlier w eq.symm) (all w)⟩
        · rintro ⟨head,all⟩
          exact ⟨head.imp Eq.symm id,fun w h => all w (.inl h.symm),
            fun w h => all w (.inr h)⟩
      | some prior =>
        by_cases same : prior = v
        · subst prior
          obtain ⟨n, answer, bound, run, law⟩ := ih (some v)
          refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont (consistent k v xs hit) run, ?_⟩
          intro value
          rw [law value]
          simp only [List.map_cons,hit,List.mem_cons, Prod.mk.injEq, true_and, Option.some.injEq]
          grind
        · refine ⟨1, none, Nat.succ_le_succ (Nat.zero_le _),
            .done (conflict k v prior xs hit same), ?_⟩
          intro value
          simp only [List.map_cons,hit,reduceCtorEq, false_iff, Option.some.injEq]
          rintro ⟨_, priorAgrees, allAgree⟩
          exact same ((priorAgrees prior rfl).trans (allAgree v List.mem_cons_self).symm)
    · obtain ⟨n, answer, bound, run, law⟩ := ih seen
      refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont (skip k v xs seen hit) run, ?_⟩
      intro value
      simpa only [List.map_cons,List.mem_cons, Prod.mk.injEq, Ne.symm hit, false_and, false_or] using law value

theorem predicate (eq : TextEquality) (f : policy.Facts) (key : Str) :
    ∃ answer, policy.Facts.predicate f key = .ok answer ∧
      ∀ value, answer = some value ↔ Agrees f.predicates.val key value := by
  unfold TextEquality at eq
  let body := fun (it, seen) => policy.Facts.predicate_loop.body key it seen
  have step := lookup_runs (key := key) (body := body) id
    (fun _ => rfl)
    (by intro k v xs seen h; change k ≠ key at h; simp [body, policy.Facts.predicate_loop.body, eq, h])
    (by intro k v xs h; change k = key at h; simp [body, policy.Facts.predicate_loop.body, eq,h])
    (by intro k v xs h; change k = key at h; simp [body, policy.Facts.predicate_loop.body, eq,h])
    (by intro k v prior xs hit h; cases prior <;> cases v <;> simp_all
          [body, policy.Facts.predicate_loop.body])
  obtain ⟨n, answer, bound, run, law⟩ := step f.predicates.val none
  refine ⟨answer, run.iterate_eq bound, ?_⟩
  intro value
  simpa [Agrees] using law value

theorem predicate_some_iff (eq : TextEquality) (f : policy.Facts) (key : Str)
    (value : Bool) :
    policy.Facts.predicate f key = .ok (some value) ↔ Agrees f.predicates.val key value := by
  obtain ⟨answer, computation, law⟩ := predicate eq f key
  rw [computation, Result.ok.injEq, law]

theorem predicate_none_iff (eq : TextEquality) (f : policy.Facts) (key : Str) :
    policy.Facts.predicate f key = .ok none ↔ ∀ value, ¬ Agrees f.predicates.val key value := by
  obtain ⟨answer, computation, law⟩ := predicate eq f key
  rw [computation, Result.ok.injEq]
  cases answer <;> simp [← law]

private theorem selects_runs (eq : TextEquality) (key : Str) (xs : List Str) :
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (policy.Rule.selects_loop.body key) ⟨xs⟩ n (.ok (decide (key ∈ xs))) := by
  unfold TextEquality at eq
  have sameKey (a b : Str) : alloc.string.String.eq_slice a b = .ok (decide (a = b)) := eq a b
  induction xs with
  | nil => exact ⟨1, Nat.le_refl _, .done rfl⟩
  | cons candidate xs ih =>
    by_cases same : candidate = key
    · subst candidate
      simp only [List.mem_cons_self, decide_true]
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le _),
        .done (by simp [policy.Rule.selects_loop.body, sameKey])⟩
    · obtain ⟨n, bound, run⟩ := ih
      simp only [List.mem_cons, Ne.symm same, false_or]
      exact ⟨n + 1, Nat.succ_le_succ bound,
        .cont (by simp [policy.Rule.selects_loop.body, sameKey, same]) run⟩

theorem selects (eq : TextEquality) (r : policy.Rule) (key : Str) :
    policy.Rule.selects r key = .ok (decide (key ∈ r.keys.val)) := by
  obtain ⟨_, bound, run⟩ := selects_runs eq key r.keys.val
  exact run.iterate_eq bound

/-- Which grant reports can be evidence at one point. The grant slot is
only meaningful within the pinned session and revision. Names are compared
by spelling; no equality of arbitrary model segment arrays is assumed. -/
structure Point where
  key : Str
  target : name.Name
  subject : Str
  revision : Str

def Identifies (q : Point) (slot : Std.Usize) (scope : name.Name) (effect : policy.Effect)
    (g : policy.Evaluation) : Prop :=
  g.rule.source = slot ∧ g.subject = q.subject ∧ g.revision = q.revision ∧
  g.target.path = q.target.path ∧ g.rule.scope.path = scope.path ∧
  g.rule.effect = effect ∧ q.key ∈ g.rule.keys.val

def Reported (q : Point) (slot : Std.Usize) (scope : name.Name) (effect : policy.Effect)
    (f : policy.Facts) (result : policy.Fault) : Prop :=
  Agrees (f.evaluations.val.map fun p => (Identifies q slot scope effect p.1, p.2)) True result

theorem reported_iff (q : Point) (slot : Std.Usize) (scope : name.Name) (effect : policy.Effect)
    (f : policy.Facts) (result : policy.Fault) :
    Reported q slot scope effect f result ↔
      (∃ g, (g,result) ∈ f.evaluations.val ∧ Identifies q slot scope effect g) ∧
      ∀ g v, (g,v) ∈ f.evaluations.val → Identifies q slot scope effect g → v = result := by
  simp [Reported, Agrees, List.mem_map]
  grind

private theorem effect_eq (a b : policy.Effect) :
    ∃ c, policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b = .ok c ∧ (c = true ↔ a = b) := by
  cases a <;> cases b <;>
    first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

open scoped Classical in
private theorem evaluation_step (q : Point) (r : policy.Rule) (g : policy.Evaluation)
    (v : policy.Fault) xs seen :
    policy.Facts.evaluation_loop.body r q.key q.target q.subject q.revision
      ⟨(g,v) :: xs⟩ seen =
      (if _ : Identifies q r.source r.scope r.effect g then
        match seen with
        | none => .ok (.cont (⟨xs⟩, some v))
        | some prior => if prior = v then .ok (.cont (⟨xs⟩, some v)) else .ok (.done none)
       else .ok (.cont (⟨xs⟩,seen))) := by
  obtain ⟨b,test,effect⟩ := effect_eq g.rule.effect r.effect
  have same (a b : Str) : alloc.string.String.eq_str a b = .ok (decide (a = b)) := textEquality a b
  have diff (p v : policy.Fault) :
      core.cmp.PartialEq.ne.trait_default policy.Fault.Insts.CoreCmpPartialEqFault p v =
        .ok (if p = v then false else true) := by
    cases p <;> cases v <;> simp <;> rfl
  simp only [policy.Facts.evaluation_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
    bind_ok, nameEquality, same, test, selects textEquality, Identifies, ← effect, decide_eq_true_eq, diff]
  cases seen <;> grind

theorem evaluation (q : Point) (r : policy.Rule) (f : policy.Facts) :
    ∃ answer, policy.Facts.evaluation f r q.key q.target q.subject q.revision = .ok answer ∧
      ∀ value, answer = some value ↔ Reported q r.source r.scope r.effect f value := by
  let body := fun (it, seen) => policy.Facts.evaluation_loop.body r q.key q.target q.subject q.revision it seen
  have step := lookup_runs (key := True) (body := body) (Identifies q r.source r.scope r.effect)
    (fun _ => rfl)
    (by intro k v xs seen h; simp [body,evaluation_step, show ¬ Identifies q r.source r.scope r.effect k from fun p => h (eq_true p)])
    (by intro k v xs h; simp [body,evaluation_step,h])
    (by intro k v xs h; simp [body,evaluation_step,h])
    (by intro k v prior xs h diff; simp [body,evaluation_step,h,diff])
  obtain ⟨n, answer, bound, run, law⟩ := step f.evaluations.val none
  refine ⟨answer, run.iterate_eq bound, ?_⟩
  intro value
  simpa [Reported,Agrees] using law value

theorem evaluation_some_iff (q : Point) (r : policy.Rule) (f : policy.Facts) (value : policy.Fault) :
    policy.Facts.evaluation f r q.key q.target q.subject q.revision = .ok (some value) ↔
      Reported q r.source r.scope r.effect f value := by
  obtain ⟨answer, computation, law⟩ := evaluation q r f
  rw [computation, Result.ok.injEq, law]

theorem evaluation_none_iff (q : Point) (r : policy.Rule) (f : policy.Facts) :
    policy.Facts.evaluation f r q.key q.target q.subject q.revision = .ok none ↔
      ∀ value, ¬ Reported q r.source r.scope r.effect f value := by
  obtain ⟨answer, computation, law⟩ := evaluation q r f
  rw [computation, Result.ok.injEq]
  cases answer <;> simp [← law]

theorem rule_clone (r : policy.Rule) : policy.Rule.Insts.CoreCloneClone.clone r = .ok r := by
  have keys (v : Slice Str) : alloc.vec.CloneVec.clone alloc.string.CloneString v = .ok v :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun _ _ => rfl
  have opt (v : Option Str) : core.option.Option.clone alloc.string.CloneString v = .ok v := by
    cases v <;> rfl
  simp only [policy.Rule.Insts.CoreCloneClone.clone, nameClone, keys, opt, bind_ok,
    policy.Effect.Insts.CoreCloneClone.clone]
  rfl

theorem evaluation_clone (g : policy.Evaluation) : policy.Evaluation.Insts.CoreCloneClone.clone g = .ok g := by
  simp only [policy.Evaluation.Insts.CoreCloneClone.clone, nameClone, rule_clone, textClone, bind_ok]


theorem unknown :
    policy.Facts.unknown = .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩ := rfl

/-- An append either preserves all existing pairs and adds exactly the new
    report, or reaches the model's element-count bound. -/
theorem predicate_result (f : policy.Facts) (key : Str) (value : Bool) :
    (∃ out, policy.Facts.predicate_result f key value = .ok out ∧
      out.predicates.val = f.predicates.val ++ [(key, value)] ∧
      out.evaluations = f.evaluations) ∨
    (policy.Facts.predicate_result f key value = .fail .maximumSizeExceeded ∧
      UScalarTy.Usize.size ≤ f.predicates.val.length + 1) := by
  unfold policy.Facts.predicate_result
  simp only [alloc.string.String.from_str, bind_ok]
  by_cases fits : f.predicates.val.length + 1 < UScalarTy.Usize.size
  · rw [alloc.vec.Vec.push_of_lt _ _ fits, bind_ok]
    exact .inl ⟨_, rfl, rfl, rfl⟩
  · rw [alloc.vec.Vec.push_eq_fail_iff.mpr ⟨Nat.le_of_not_gt fits, rfl⟩, bind_fail]
    exact .inr ⟨rfl, Nat.le_of_not_gt fits⟩

theorem evaluation_result (f : policy.Facts) (grant : policy.Evaluation) (value : policy.Fault) :
    (∃ out, policy.Facts.evaluation_result f grant value = .ok out ∧
      out.predicates = f.predicates ∧
      out.evaluations.val = f.evaluations.val ++ [(grant, value)]) ∨
    (policy.Facts.evaluation_result f grant value = .fail .maximumSizeExceeded ∧
      UScalarTy.Usize.size ≤ f.evaluations.val.length + 1) := by
  unfold policy.Facts.evaluation_result
  rw [evaluation_clone,bind_ok]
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
      out.predicates.val = f.predicates.val ++ [(key, value)] ∧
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
      out.evaluations.val = f.evaluations.val ++ [(grant, value)] := by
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

def EvaluationProven (q : Point) (r : policy.Rule) (f : policy.Facts) : Prop :=
  r.may_error = false ∨ Reported q r.source r.scope r.effect f .Succeeded

def EvaluationFailed (q : Point) (r : policy.Rule) (f : policy.Facts) : Prop :=
  r.may_error = true ∧ Reported q r.source r.scope r.effect f .Failed

def EvaluationUnknown (q : Point) (r : policy.Rule) (f : policy.Facts) : Prop :=
  r.may_error = true ∧ ∀ fault, ¬ Reported q r.source r.scope r.effect f fault

def PredicateProven (r : policy.Rule) (f : policy.Facts) (value : Bool) : Prop :=
  (r.predicate = none ∧ value = true) ∨
    ∃ key, r.predicate = some key ∧ Agrees f.predicates.val key value

/-- Evidence from the original grant and its predicate. A reported failure
    suffices for `Error` even if the predicate is known false. -/
def Observed (q : Point) (r : policy.Rule) (f : policy.Facts) : policy.Evidence → Prop
  | .Satisfied => EvaluationProven q r f ∧ PredicateProven r f true
  | .Unsatisfied => EvaluationProven q r f ∧ PredicateProven r f false
  | .Unresolved =>
      EvaluationUnknown q r f ∨ EvaluationProven q r f ∧ ∀ value, ¬ PredicateProven r f value
  | .Error => EvaluationFailed q r f

private theorem proven_not_failed {q : Point} {r : policy.Rule} {f : policy.Facts}
    (ready : EvaluationProven q r f) (failed : EvaluationFailed q r f) : False := by
  rcases ready with noRisk | passed
  · simp_all [EvaluationFailed]
  · unfold Reported at passed; cases agrees_unique passed failed.2

private theorem proven_not_unknown {q : Point} {r : policy.Rule} {f : policy.Facts}
    (ready : EvaluationProven q r f) (unknown : EvaluationUnknown q r f) : False := by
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

theorem Observed.unique {q : Point} {r : policy.Rule} {f : policy.Facts} {a b : policy.Evidence}
    (first : Observed q r f a) (second : Observed q r f b) : a = b := by
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [Observed] at first second
    grind [proven_not_failed, proven_not_unknown, EvaluationUnknown, EvaluationFailed,
      predicate_unique]

theorem observation (eq : TextEquality) (q : Point) (r : policy.Rule) (f : policy.Facts) :
    ∃ answer, policy.Rule.observe r f q.key q.target q.subject q.revision = .ok answer ∧ Observed q r f answer := by
  unfold policy.Rule.observe
  by_cases risk : r.may_error = true
  case' pos =>
    rw [ite_eq_left risk]
    obtain ⟨fault, computation, law⟩ := evaluation q r f
    rw [computation, bind_ok]
    cases fault
    case none =>
      refine ⟨.Unresolved, rfl, .inl ⟨risk, fun v h => ?_⟩⟩
      cases (law v).mpr h
    case' some fault =>
      cases fault
      case Failed => exact ⟨.Error, rfl, ⟨risk, (law _).mp rfl⟩⟩
      case' Succeeded =>
        have ready : EvaluationProven q r f := .inr ((law _).mp rfl)
  case' neg =>
    rw [ite_eq_right risk]
    have ready : EvaluationProven q r f := .inl (by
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

theorem observation_iff (eq : TextEquality) (q : Point) (r : policy.Rule) (f : policy.Facts)
    (answer : policy.Evidence) :
    policy.Rule.observe r f q.key q.target q.subject q.revision = .ok answer ↔ Observed q r f answer := by
  obtain ⟨actual, computation, meaning⟩ := observation eq q r f
  rw [computation, Result.ok.injEq]
  exact ⟨fun same => same ▸ meaning, meaning.unique⟩

section

private def emptyFacts : policy.Facts := ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩
private def root : name.Name := ⟨Str.ofBytes [], ⟨[], by decide⟩⟩
private def owner : Str := Str.ofBytes [111, 119, 110, 101, 114]
private def other : Str := Str.ofBytes [111, 116, 104, 101, 114]
private def malformed : Str := Str.ofBytes [255]
private def source : Std.Usize := ⟨7, by decide⟩
private def maxSource : Std.Usize := ⟨18446744073709551615, by decide⟩

private def checkRule : policy.Rule :=
  ⟨root, ⟨[other, owner, owner], by decide⟩, .Forbid, some owner, true, false,
    ⟨[], by decide⟩, source⟩

private def report : policy.Evaluation := ⟨owner,other,root,checkRule⟩
private def lastReport : policy.Evaluation := { report with rule := { checkRule with source := maxSource } }
private def ownerFalse : policy.Facts := ⟨⟨[(owner, false)], by decide⟩, ⟨[], by decide⟩⟩
private def faultReported : policy.Facts := { ownerFalse with
  evaluations := ⟨[(report, .Failed)], by decide⟩ }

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
        ⟨[(report, .Failed), (report, .Succeeded)], by decide⟩⟩ := rfl

example : policy.Facts.predicate emptyFacts owner = .ok none := rfl
example : policy.Facts.predicate ownerFalse owner = .ok (some false) := rfl
example : policy.Facts.predicate ownerFalse other = .ok none := rfl

-- Malformed UTF-8 has no safe Rust `String` constructor; these are raw model
-- inputs to the lookup, which makes no validity assumption.
example :
    policy.Facts.predicate
      ⟨⟨[(malformed, false), (owner, true), (malformed, true), (owner, true)], by decide⟩,
        ⟨[], by decide⟩⟩ owner = .ok (some true) := rfl

example :
    policy.Facts.predicate
      ⟨⟨[(malformed, false), (owner, true), (malformed, true), (malformed, false)], by decide⟩,
        ⟨[], by decide⟩⟩ malformed = .ok none := rfl

example : policy.Facts.evaluation emptyFacts checkRule owner root owner other = .ok none := rfl
example : policy.Facts.evaluation faultReported checkRule owner root owner other = .ok (some .Failed) := rfl
example : policy.Facts.evaluation faultReported { checkRule with source := maxSource } owner root owner other = .ok none := rfl

example :
    policy.Facts.evaluation
      ⟨⟨[], by decide⟩, ⟨[(lastReport, .Succeeded), (report, .Failed),
        (lastReport, .Succeeded)], by decide⟩⟩ { checkRule with source := maxSource } owner root owner other = .ok (some .Succeeded) := rfl

example :
    policy.Facts.evaluation
      ⟨⟨[], by decide⟩, ⟨[(report, .Failed), (lastReport, .Failed),
        (report, .Succeeded), (report, .Failed)], by decide⟩⟩ checkRule owner root owner other = .ok none := rfl

example : policy.Facts.evaluation faultReported checkRule owner root owner owner = .ok none := rfl

example : policy.Rule.selects { checkRule with keys := ⟨[], by decide⟩ } owner =
    .ok false := rfl
example : policy.Rule.selects checkRule owner = .ok true := rfl
example : policy.Rule.selects checkRule malformed = .ok false := rfl

example : policy.Rule.observe { checkRule with predicate := none, may_error := false }
    faultReported owner root owner other = .ok .Satisfied := rfl
example : policy.Rule.observe { checkRule with may_error := false } faultReported owner root owner other =
    .ok .Unsatisfied := rfl
example : policy.Rule.observe checkRule ownerFalse owner root owner other = .ok .Unresolved := rfl
example : policy.Rule.observe checkRule faultReported owner root owner other = .ok .Error := rfl

example :
    policy.Rule.observe checkRule
      { ownerFalse with evaluations := ⟨[(report, .Failed), (report, .Succeeded)], by decide⟩ } owner root owner other =
      .ok .Unresolved := rfl

example :
    policy.Rule.observe checkRule
      { emptyFacts with evaluations := ⟨[(report, .Succeeded)], by decide⟩ } owner root owner other =
      .ok .Unresolved := rfl

example :
    policy.Rule.observe checkRule
      ⟨⟨[(owner, true), (owner, false)], by decide⟩, ⟨[(report, .Succeeded)], by decide⟩⟩ owner root owner other =
      .ok .Unresolved := rfl

example :
    policy.Rule.observe checkRule
      { ownerFalse with evaluations := ⟨[(report, .Succeeded)], by decide⟩ } owner root owner other =
      .ok .Unsatisfied := rfl

private theorem observed_check :
    (do
      let f ← policy.Facts.unknown
      let f ← policy.Facts.predicate_result f (Str.ofBytes [111, 119, 110, 101, 114]) true
      let f ← policy.Facts.evaluation_result f report .Succeeded
      policy.Rule.observe checkRule f owner root owner other) = .ok .Satisfied := rfl

#reduce policy.Rule.observe checkRule faultReported owner root owner other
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
