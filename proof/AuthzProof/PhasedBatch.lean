module
public import AuthzProof.Authorization
public import AuthzProof.SameList

/-! §4.3. **Two-phase batch authorization (`authorize_in_phases` and `resolve_batch`).**
    Authorizing a batch in phases evaluates its operation checks first, pauses at
    `Obligation::BatchAliases`, and binds the full batch only once the host supplies
    the item aliases at the same pinned revision, authority, policy, and deployment. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.PhasedBatch
open Enforcement Gives SchemaRules Grants Binder Comparison Publication

/-! ## Equality tests for `began_on` and `same_operation` -/

/-- The fields of a compiled rule that `policy::Rule::is_same` compares. -/
def RuleView (r : policy.Rule) : Str × Slice Str × policy.Effect × Option Str × Bool × Bool :=
  (r.scope.path, r.keys, r.effect, r.predicate, r.may_error, r.hidden)

private theorem option_text (a b : Option Str) : Tests (policy.evolution.same_text a b) (a = b) := by
  unfold policy.evolution.same_text
  cases a <;> cases b
  · exact yes (by simp)
  · exact yes (by simp)
  · exact yes (by simp)
  · exact (Comparison.text _ _).same (by simp)

private theorem effect_eq (a b : policy.Effect) :
    Tests (policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b) (a = b) := by
  unfold policy.Effect.Insts.CoreCmpPartialEqEffect.eq
  cases a <;> cases b <;> exact yes (by simp [policy.Effect.read_discriminant])

private theorem bool_and {x : Result Bool} {P : Prop} (a b : Bool) (t : Tests x P) :
    Tests (if (a = b) then x else Result.ok false) (a = b ∧ P) := by
  by_cases h : a = b
  · simp only [h, ite_true]; exact t.same (by simp)
  · simp only [h, ite_false]; exact yes (by simp)

theorem rule_is_same (a b : policy.Rule) : Tests (policy.Rule.is_same a b) (RuleView a = RuleView b) := by
  unfold policy.Rule.is_same RuleView
  have name_eq : Tests (name.Name.Insts.CoreCmpPartialEqName.eq a.scope b.scope) (a.scope.path = b.scope.path) :=
    ⟨_, nameEquality a.scope b.scope, by simp⟩
  have tail : Tests (if a.may_error = b.may_error then Result.ok (decide (a.hidden = b.hidden)) else Result.ok false)
      (a.may_error = b.may_error ∧ a.hidden = b.hidden) :=
    bool_and a.may_error b.may_error (yes (by simp))
  have h1 := both name_eq (both (Comparison.texts a.keys b.keys)
    (both (effect_eq a.effect b.effect) (both (option_text a.predicate b.predicate) tail)))
  refine h1.same ?_
  simp [Prod.mk.injEq]

theorem same_rules (xs ys : Slice policy.Rule) :
    Tests (policy.same_rules xs ys) (xs.val.map RuleView = ys.val.map RuleView) := by
  unfold policy.same_rules
  refine lists RuleView xs ys fun len =>
    entries RuleView xs ys (body := policy.same_rules_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)
  · simp only [policy.same_rules_loop.body, inside, no, ite_false]
  · simp only [policy.same_rules_loop.body, inside, h, ite_true,
      Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok]
    exact turn (rule_is_same _ _) add

theorem same_boundaries (xs ys : Slice policy.document.Boundary) :
    Tests (policy.same_boundaries xs ys) (xs = ys) := by
  unfold policy.same_boundaries
  refine (lists id xs ys fun len =>
    entries id xs ys (body := policy.same_boundaries_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)).same ?_
  · simp only [policy.same_boundaries_loop.body, inside, no, ite_false]
  · simp only [policy.same_boundaries_loop.body, inside, h, ite_true,
      Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok, text_ne]
    generalize xs.val[i.val] = a
    generalize ys.val[i.val]'(len ▸ h) = b
    by_cases hk : a.key = b.key
    · simp only [hk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨b', run, spec⟩ := Comparison.pattern a.level b.level
      refine ⟨b', ?_, by rw [run, bind_ok, add]; cases b' <;> rfl⟩
      cases a; cases b; dsimp only at hk ⊢; simp [hk, spec]
    · simp only [hk, ne_eq, not_false_eq_true, decide_true, ite_true]
      refine ⟨false, ?_, rfl⟩
      simp only [Bool.false_eq_true, false_iff, id]
      intro e; exact hk (congrArg policy.document.Boundary.key e)
  · simp only [List.map_id]; exact ⟨Slice.val_inj, fun h => by rw [h]⟩

/-- The canonical view of a `request.Address` compared by `Address::is_same`. -/
inductive AddrView where
  | unbound
  | concrete (path : Str)
  | wildcard (p : domain.Pattern)
  | missing (ps : Slice domain.Pattern)
  | unknown

def addrView : request.Address → AddrView
  | .Unbound => .unbound
  | .Concrete n => .concrete n.path
  | .Wildcard p => .wildcard p
  | .Missing ps => .missing ps
  | .Unknown => .unknown

theorem address_is_same (a b : request.Address) :
    Tests (request.Address.is_same a b) (addrView a = addrView b) := by
  unfold request.Address.is_same addrView
  cases a <;> cases b
  case Concrete.Concrete => exact ⟨_, nameEquality _ _, by simp⟩
  case Wildcard.Wildcard => exact (Comparison.pattern _ _).same (by simp)
  case Missing.Missing => exact (Comparison.patterns _ _).same (by simp)
  all_goals exact yes (by simp)

theorem same_address (a b : Option request.Address) :
    Tests (request.same_address a b) (a.map addrView = b.map addrView) := by
  unfold request.same_address
  cases a <;> cases b <;> try exact yes (by simp)
  exact (address_is_same _ _).same (by simp)

/-- The lookup-dependent fields of a check compared by `Check::same_lookup`. -/
def CheckView (c : request.Check) : Bool × Bool × AddrView × Option AddrView :=
  (c.indirect, c.missing, addrView c.address, c.hidden.map addrView)

theorem check_same_lookup (a b : request.Check) :
    Tests (request.Check.same_lookup a b) (CheckView a = CheckView b) := by
  unfold request.Check.same_lookup CheckView
  have h := bool_and a.indirect b.indirect
    (bool_and a.missing b.missing (both (address_is_same a.address b.address) (same_address a.hidden b.hidden)))
  refine h.same ?_
  simp [Prod.mk.injEq]

theorem same_lookups (xs ys : Slice request.Check) :
    Tests (request.same_lookups xs ys) (xs.val.map CheckView = ys.val.map CheckView) := by
  unfold request.same_lookups
  refine lists CheckView xs ys fun len =>
    entries CheckView xs ys (body := request.same_lookups_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)
  · simp only [request.same_lookups_loop.body, inside, no, ite_false]
  · simp only [request.same_lookups_loop.body, inside, h, ite_true,
      Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok]
    exact turn (check_same_lookup _ _) add

/-- Two plans agree on every alias lookup affecting the operation phase. -/
def SameOperation (a b : request.Plan) : Prop :=
  a.parent.map CheckView = b.parent.map CheckView ∧
  a.hidden = b.hidden ∧
  a.target.map addrView = b.target.map addrView ∧
  a.operation.val.map CheckView = b.operation.val.map CheckView

theorem same_operation (a b : request.Plan) :
    Tests (request.Plan.same_operation a b) (SameOperation a b) := by
  unfold request.Plan.same_operation SameOperation
  have tail : Tests
      (if a.hidden = b.hidden then do
        let b_1 ← request.same_address a.target b.target
        if b_1 = true then request.same_lookups (alloc.vec.Vec.deref a.operation) (alloc.vec.Vec.deref b.operation)
        else Result.ok false
       else Result.ok false)
      (a.hidden = b.hidden ∧ a.target.map addrView = b.target.map addrView ∧
        a.operation.val.map CheckView = b.operation.val.map CheckView) := by
    refine (bool_and a.hidden b.hidden
      (both (same_address a.target b.target) (same_lookups (alloc.vec.Vec.deref a.operation) (alloc.vec.Vec.deref b.operation)))).same ?_
    simp [alloc.vec.Vec.deref_eq]
  cases hp1 : a.parent with
  | none =>
    cases hp2 : b.parent with
    | none => simpa only [hp1, hp2, bind_ok, ite_true, Option.map_none, true_and] using tail
    | some _ => exact yes (by simp)
  | some left =>
    cases hp2 : b.parent with
    | none => exact yes (by simp)
    | some right =>
      have h := both (check_same_lookup left right) tail
      simpa only [Option.map_some, Option.some.injEq] using h

/-! ## Pin identity (`began_on`) -/

def DeferredBeganOn (d : Deferred) (s : server.Server) (a : server.Authority) : Prop :=
  d.descriptor_etag = s.descriptor_etag ∧
  d.boundaries = Boundaries s ∧
  d.principal = a.principal ∧
  d.session = a.session

theorem deferred_began_on (d : Deferred) (s : server.Server) (a : server.Authority) :
    Tests (Deferred.began_on d s a) (DeferredBeganOn d s a) := by
  unfold Deferred.began_on DeferredBeganOn
  have bnd : Tests (do let s1 ← server.Server.boundaries s; policy.same_boundaries d.boundaries s1)
      (d.boundaries = Boundaries s) := by
    rw [boundaries_for s, bind_ok]
    exact same_boundaries d.boundaries (Boundaries s)
  have h := both (Comparison.text d.descriptor_etag s.descriptor_etag)
    (both bnd (both (Comparison.text d.principal a.principal) (Comparison.text d.session a.session)))
  simpa [bind_assoc] using h

def BeganOn (p : Pending) (s : server.Server) (a : server.Authority) : Prop :=
  ∃ d, p.batch = some d ∧
    p.revision = a.revision ∧
    p.subject = a.subject ∧
    p.errors = s.errors ∧
    p.predicates = s.handlers.predicates ∧
    p.rules.val.map RuleView = a.rules.val.map RuleView ∧
    DeferredBeganOn d s a

private theorem error_policy_eq (x y : policy.ErrorPolicy) :
    Tests (policy.ErrorPolicy.Insts.CoreCmpPartialEqErrorPolicy.eq x y) (x = y) := by
  unfold policy.ErrorPolicy.Insts.CoreCmpPartialEqErrorPolicy.eq
  cases x <;> cases y <;> exact yes (by simp [policy.ErrorPolicy.read_discriminant])

theorem began_on (p : Pending) (s : server.Server) (a : server.Authority) :
    Tests (Pending.began_on p s a) (BeganOn p s a) := by
  unfold Pending.began_on BeganOn
  cases hb : p.batch with
  | none => exact yes (by simp)
  | some d =>
    have h := both (Comparison.text p.revision a.revision)
      (both (Comparison.text p.subject a.subject)
        (both (error_policy_eq p.errors s.errors)
          (both (Comparison.texts p.predicates s.handlers.predicates)
            (both (same_rules p.rules a.rules) (deferred_began_on d s a)))))
    exact h.same (by simp)

/-! ## Phase 1: `Pending::prepare` and `Pin::authorize_in_phases` -/

/-- Aiming a call when batch item aliases are deferred to phase 2. -/
def AimPhased (s : server.Server) (_a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (p : Pending) (out : Update Pending) : Prop :=
  ∃ r, AimFlags m plan p r ∧
    Pick (IsBatch m plan)
      (fun out => ∃ key, Primary m key ∧ ∃ denial, Denial.Issued p.domain key (Denial.BatchName plan) denial ∧
        ∃ tasks, tasks.val = p.tasks.val ++ [TaskFor .BatchAliases denial] ∧ out = (.Ok (), {r with tasks}))
      (fun out => ∃ t, Survey s.store.catalog m plan r t ∧
        Pick (p.verdict.absent = true) (· = (.Ok (), Sole t .NoChange)) (Singular t s.store.catalog m plan) out) out

/-- Unified aim specification for either single-phase (`none`) or phased (`some d`) execution. -/
def AimFor (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (p : Pending) (out : Update Pending) : Prop :=
  match p.batch with
  | none => Aim s a m plan p out
  | some _ => AimPhased s a m plan p out

private abbrev surveyCall (p : Pending) (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) :
    Result Pending :=
  if p.missing then Result.ok p else if p.verdict.absent then
    Pending.request_named_by_operation p cat m plan
  else if p.invalid then Pending.request_named_by_operation p cat m plan
  else if plan.hidden then Pending.request_named_by_operation p cat m plan
  else do
    let b ← server.flow.hides plan.operation
    if b then Pending.request_named_by_operation p cat m plan else Result.ok p

theorem aim_phased {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan}
    {p : Pending} {d : Deferred} (inputs : PreparedInputs a m plan) (base : BeforeEffects a (CheckWork plan) p)
    (populated : ¬ IsBatch m plan → plan.operation.val ≠ []) (deferred_ : p.batch = some d) :
    Gives Eq (Pending.aim p s a m plan) (AimPhased s a m plan p) := by
  obtain ⟨batch, many, isMany⟩ := is_batch m plan
  obtain ⟨sp, run, means⟩ := spares p
  obtain ⟨o, other, others⟩ := Enforcement.misses_another m plan.operation
  obtain ⟨v, veils, veiled⟩ := Enforcement.hides plan.operation
  let missing := p.missing || p.verdict.absent && (!sp || o)
  have found : missing = true ↔ FoundMissing m plan p := by
    simp only [missing, FoundMissing, Unspared, ← means, ← others]
    cases p.missing <;> cases p.verdict.absent <;> cases sp <;> cases o <;> decide
  let r : Pending := {p with missing, op_hides_missing := v || p.op_hides_missing, hides_missing := v || p.hides_missing}
  have told : AimFlags m plan p r := ⟨missing, found, v, veiled, rfl⟩
  have toldOnly : ∀ r', AimFlags m plan p r' ↔ r' = r := fun r' => by
    constructor
    · rintro ⟨m', hm', v', hv', rfl⟩
      cases Bool.eq_iff_iff.mpr (hm'.trans found.symm)
      cases Bool.eq_iff_iff.mpr (hv'.trans veiled.symm)
      rfl
    · rintro rfl; exact told
  have baseR : BeforeEffects a (CheckWork plan) r := told.before base
  have hasBatch : core.option.Option.is_some p.batch = true := by rw [deferred_]; rfl
  have body : Pending.aim p s a m plan = (if batch = true then
      if core.option.Option.is_some p.batch = true then do
        let s1 ← descriptor.Method.primary_key m
        let denial ← server.batch_denial p.domain plan s1
        let t ← server.flow.Task.new server.Obligation.BatchAliases denial
        let v0 ← alloc.vec.Vec.push p.tasks t
        Result.ok (core.result.Result.Ok (), {r with tasks := v0})
      else do
        let self1 ← Pending.schedule_batch r s a m plan
        Result.ok (core.result.Result.Ok (), self1)
    else do
      let self1 ← surveyCall r s.store.catalog m plan
      if p.verdict.absent = true then do
        let v0 ← alloc.vec.Vec.push self1.effects server.Effect.NoChange
        Result.ok (core.result.Result.Ok (), {self1 with effects := v0})
      else Pending.singular self1 s m plan) := by
    unfold Pending.aim surveyCall
    simp only [verdict_is_absent, run, other, many, veils, alloc.vec.Vec.deref_eq, bind_ok, r, missing]
    cases p.verdict.absent <;> cases p.missing <;> cases sp <;> cases o <;> cases v <;> cases batch <;>
      cases p.invalid <;> cases plan.hidden <;> rfl
  unfold AimPhased
  refine (Gives.same (Q := Pick (IsBatch m plan)
      (fun out => ∃ key, Primary m key ∧ ∃ denial, Denial.Issued p.domain key (Denial.BatchName plan) denial ∧
        ∃ tasks, tasks.val = p.tasks.val ++ [TaskFor .BatchAliases denial] ∧ out = (.Ok (), {r with tasks}))
      (fun out => ∃ t, Survey s.store.catalog m plan r t ∧
        Pick (p.verdict.absent = true) (· = (.Ok (), Sole t .NoChange)) (Singular t s.store.catalog m plan) out)) ?_
      fun out => by simp only [toldOnly, exists_eq_left])
  change Gives Eq (Pending.aim p s a m plan) _
  refine via body ?_
  refine pick_iff isMany (fun _ => ?_) (fun no => ?_)
  · simp only [hasBatch, ite_true]
    refine bind_fact (primary m) (fun key hk => ?_)
    refine bind_fact (batch_denial p.domain plan key (inputs.size key hk) inputs.parent) (fun denial hd => ?_)
    have room : p.tasks.val.length + 1 < UScalarTy.Usize.size := by
      have hq := base.queue.size
      have hroom := inputs.room.1
      have hcap := call_room
      unfold CheckWork at hq
      unfold OuterWork CheckWork at hroom
      omega
    have hpush := alloc.vec.Vec.push_of_lt p.tasks (TaskFor .BatchAliases denial) room
    have newT : server.flow.Task.new server.Obligation.BatchAliases denial = .ok (TaskFor .BatchAliases denial) := rfl
    refine known newT (known hpush ((ret rfl).same fun out => ?_))
    constructor
    · rintro ⟨tasks, eq, rfl⟩
      congr 2; exact Slice.val_inj eq
    · rintro rfl
      exact ⟨_, rfl, rfl⟩
  · have room : OuterWork plan < UScalarTy.Usize.size := by have := inputs.room.1; have := call_room; omega
    have asks := request_by_operation s.store.catalog m plan inputs.size inputs.operation baseR.queue baseR.opened room
    have survey : Gives Eq (surveyCall r s.store.catalog m plan) (Survey s.store.catalog m plan r) := by
      have only : ∀ q, Survey s.store.catalog m plan r q ↔
          Pick (r.missing = false ∧ (r.verdict.absent = true ∨ r.invalid = true ∨ plan.hidden = true ∨ v = true))
            (RequestsByOperation s.store.catalog m plan r) (· = r) q := by
        intro q; unfold Survey EndsCall; simp only [veiled]
      refine Gives.same ?_ only
      unfold surveyCall
      cases r.missing with
      | true => exact (ret rfl).same fun q => by simp [Pick]
      | false =>
        simp only [Bool.false_eq_true, ite_false, true_and]
        rw [pick_or]; refine pick (fun _ => asks) (fun _ => ?_)
        rw [pick_or]; refine pick (fun _ => asks) (fun _ => ?_)
        rw [pick_or]; exact pick (fun _ => asks) (fun _ => known veils (pick (fun _ => asks) (fun _ => ret rfl)))
    refine bind_fact survey (fun t surveyed => ?_)
    have before : BeforeEffects a (OuterWork plan) t := surveyed.before baseR
    refine pick (fun _ => known (before.push .NoChange) (ret rfl)) (fun _ => ?_)
    exact singular before s m plan (populated no) inputs.size inputs.operation (by have := inputs.room.1; have := call_room; omega)

def AfterOuterFor (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (d : Option Deferred) (p : Pending) : Reply → Prop :=
  Follow (AimFor s a m plan {p with batch := d}) (fun q => Launch s a {q with plan := some plan})

def ScreenAndRunFor (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (d : Option Deferred) (p : Pending) (out : Reply) : Prop :=
  ∃ refusal, Screening s m plan.operation a (Domain s) false refusal ∧
    match refusal with
    | some e => out = .Err e
    | none => Follow (Scheduled s a m plan.target plan.hidden plan.operation none p)
        (AfterOuterFor s a m plan d) out

def PrepareFor (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (d : Option Deferred) (out : Reply) : Prop :=
  ∃ k, Kind m plan.operation k ∧
  ∃ invalid : Bool, (invalid = true ↔ IsMalformed plan) ∧
  ∃ allow : Bool, (allow = true ↔ Idempotent m plan) ∧
    Pick (¬ IsBatch m plan ∧ plan.operation.val = [])
      (fun r => ∃ key, Primary m key ∧ Refused (Domain s) key r)
      (ScreenAndRunFor s a m plan d (Outer s a k invalid allow)) out

theorem prepare_for_none {s a m plan out} : PrepareFor s a m plan none out ↔ Prepare s a m plan out := by
  unfold PrepareFor Prepare ScreenAndRunFor ScreenAndRun AfterOuterFor AfterOuter
  refine exists_congr fun k => and_congr_right fun _ => exists_congr fun inv => and_congr_right fun _ =>
    exists_congr fun allow => and_congr_right fun _ => ?_
  have eq : ∀ p : Pending, p.batch = none → {p with batch := none} = p := fun p h => by cases p; cases h; rfl
  unfold Pick
  refine or_congr_right (and_congr_right fun _ => exists_congr fun ref => and_congr_right fun _ => ?_)
  cases ref with
  | some _ => exact Iff.rfl
  | none =>
    refine exists_congr fun res => and_congr_right fun sch => ?_
    cases res.1 with
    | Err _ => exact Iff.rfl
    | Ok _ =>
      have whole : res.2.batch = none := sch.whole
      unfold AimFor
      dsimp only
      rw [eq res.2 whole]

theorem prepare_for (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (plan : request.Plan) (d : Option Deferred) (inputs : PreparedInputs a m plan) :
    Gives Eq (Pending.prepare s a m plan d) (PrepareFor s a m plan d) := by
  cases d with
  | none => exact (Enforcement.prepare s a m plan inputs).same fun _ => prepare_for_none
  | some d =>
    unfold Pending.prepare PrepareFor
    refine known (server_domain _) (bind_fact (kind _ _) (fun k _ => ?_))
    refine known (start _ _ _ _) (bind_fact (test_result (is_malformed plan)) (fun invalid _ => ?_))
    refine bind_fact (test_result (allows_missing m plan)) (fun allow _ => ?_)
    obtain ⟨mode, run, meaning⟩ := is_batch m plan
    refine known run ?_
    extract_lets -underBinder +onlyGivenNames named
    have unnamed : (if mode then named false else do
        let none' ← alloc.vec.Vec.is_empty plan.operation
        named none') = named (!mode && decide (plan.operation.val = [])) := by cases mode <;> simp [empty]
    refine via unnamed (pick_iff (by rw [← meaning]; cases mode <;> simp) (fun _ => ?_) (fun some_ => ?_))
    · exact known rfl (bind_fact (primary m) (fun key chosen => known rfl
        (refused _ _ (inputs.size key chosen))))
    have populated : ¬ IsBatch m plan → plan.operation.val ≠ [] := fun no nil => some_ ⟨no, nil⟩
    have room := inputs.room.1
    have cap := call_room
    unfold ScreenAndRunFor
    refine bind_fact (screen s m plan.operation a (Domain s) false inputs.operation) ?_
    rintro (_ | refusal) _
    case some => exact ret rfl
    let p := Outer s a k invalid allow
    have startQueue : Queue a 0 0 p.tasks := Queue.empty a 0 0
    refine follow (schedule_checks s a m plan.target plan.hidden plan.operation none p inputs.operation
      ⟨by simp [InSlot], by simp [InSlot], by simp [InSlot]⟩ startQueue (by simp [InSlot])
      (by unfold OuterWork CheckWork at room; omega) inputs.authority.rules (Nat.zero_le _)) ?_ (fun _ _ => rfl)
    intro q sch
    have base0 : BeforeEffects a (CheckWork plan) q := sch.outer inputs.authority
    have base : BeforeEffects a (CheckWork plan) {q with batch := some d} := { base0 with }
    unfold AfterOuterFor AimFor
    dsimp only
    refine follow (aim_phased inputs base populated rfl) (fun q' aimed => ?_) (fun _ _ => rfl)
    have framed : Framed {q' with plan := some plan} := by
      have small : OuterWork plan ≤ TaskMax := by omega
      obtain ⟨r, told, rest⟩ := aimed
      have baseR : BeforeEffects a (CheckWork plan) r := told.before base
      rcases rest with ⟨isB, key, _, denial, _, tasks, eq, ok⟩ | ⟨noB, t, surveyed, rest⟩
      · cases ok
        obtain ⟨_, _, _, _, rfl⟩ := told
        refine Framed.with_plan ?_ plan
        refine ⟨⟨by rw [baseR.order, baseR.statuses]; rfl, .inl baseR.statuses, ?_⟩, ?_, ?_, baseR.parents⟩
        · intro x mx
          change x ∈ tasks.val at mx
          rw [eq] at mx
          rcases List.mem_append.mp mx with mx | mx
          · have hv := (base.queue.all x mx).valid
            rw [base.statuses]; exact hv
          · cases List.mem_singleton.mp mx
            exact ⟨(fun _ mn => by cases mn), (fun _ _ _ _ w => by cases w), (fun _ _ _ _ w => by cases w)⟩
        · intro _ x mx
          change x ∈ tasks.val at mx
          rw [eq] at mx
          rcases List.mem_append.mp mx with mx | mx
          · exact base.outer x mx
          · cases List.mem_singleton.mp mx
            rintro ⟨_, _, _, _, ⟨⟩⟩
        · change q.alerts.val.length + tasks.val.length < UScalarTy.Usize.size
          rw [eq]
          change q.alerts.val.length + (q.tasks.val ++ [TaskFor .BatchAliases denial]).length < UScalarTy.Usize.size
          rw [List.length_append, List.length_singleton]
          have halerts : q.alerts.val.length ≤ AlertMax := base.alerts
          have hq : q.tasks.val.length ≤ CheckWork plan := base.queue.size
          unfold CheckWork at hq
          unfold OuterWork CheckWork at room
          omega
      · have before := surveyed.before baseR
        rcases rest with ⟨_, ok⟩ | ⟨_, one⟩
        · cases ok
          exact (before.sole small .NoChange).with_plan plan
        · exact (one.framed before inputs.room.1 inputs.operation inputs.target).with_plan plan
    exact launch s a _ framed

/-- Phase-1 interceptor specification for `authorize_in_phases`. -/
def InterceptPhased (valid : AliasesOK) (bind : Binding)
    (s : server.Server) (a : server.Authority) (call : request.Call) (aliases : Mappings) :=
  Enforced a (Dispatch s a call (valid s.store.catalog aliases) fun m k =>
    Body (Domain s) k (bind s.store.catalog m call aliases)
      (fun plan => PrepareFor s a m plan (Deferral true plan s a call aliases)))

theorem authorize_in_phases {s a call aliases} (ready : Serving s)
    (mappings : Tests (alias.Aliases.valid_for_catalog (.Verified aliases) s.store.catalog)
      (ValidMappings s.store.catalog aliases))
    (interpret : ValidMappings s.store.catalog aliases → ∀ m ∈ s.store.catalog.methods.val, m.rpc = call.rpc →
      m.disposition = .Requirements → m.requirements.val ≠ [] →
      Gives Decoded (request.bind_with_aliases s.store.catalog m call (.Verified aliases))
        (FullBody JsonBody s.store.catalog m call aliases))
    (inputs : ValidMappings s.store.catalog aliases → ∀ m ∈ s.store.catalog.methods.val, m.rpc = call.rpc →
      m.disposition = .Requirements → m.requirements.val ≠ [] → ∀ plan,
      FullBody JsonBody s.store.catalog m call aliases (some plan) → PreparedInputs a m plan) :
    Gives Eq (server.point.Pin.authorize_in_phases ⟨s, a⟩ call aliases)
      (InterceptPhased ValidMappings (FullBody JsonBody) s a call aliases) :=
  Enforcement.enforce (dispatch s ready.store.live a call aliases true mappings
    (fun m => FullBody JsonBody s.store.catalog m call aliases)
    (fun m plan => PrepareFor s a m plan (Deferral true plan s a call aliases))
    interpret (fun ok m mm rpc disp ne plan bound =>
      prepare_for s a m plan (Deferral true plan s a call aliases) (inputs ok m mm rpc disp ne plan bound)))

/-! ## Phase 2: `Pending::bind_batch`, `Pending::resolve_batch`, and `Pin::resolve_batch` -/

private theorem bind_batch_loop_exact (xs : List alias.Alias) (acc : alloc.vec.Vec alias.Alias)
    (fit : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ out : alloc.vec.Vec alias.Alias, Pending.bind_batch_loop ⟨xs⟩ acc = .ok out ∧ out.val = acc.val ++ xs := by
  suffices ∀ (xs : List alias.Alias) (acc : alloc.vec.Vec alias.Alias), acc.val.length + xs.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ xs.length + 1 ∧ Runs (fun (it, known) => Pending.bind_batch_loop.body it known) (⟨xs⟩, acc) n (.ok out) ∧
        out.val = acc.val ++ xs by
    obtain ⟨n, out, le, run, eq⟩ := this xs acc fit
    exact ⟨out, run.iterate_eq le, eq⟩
  intro xs
  induction xs with
  | nil =>
    intro acc _
    exact ⟨1, acc, Nat.le_refl _, .done (by simp [Pending.bind_batch_loop.body, core.slice.iter.IteratorSliceIter.next_nil]), by simp⟩
  | cons a xs ih =>
    intro acc hfit
    have lt : acc.val.length + 1 < UScalarTy.Usize.size := by simp at hfit; omega
    let acc1 : alloc.vec.Vec alias.Alias := ⟨acc.val ++ [a], by simpa using lt⟩
    have hpush : acc.push a = .ok acc1 := alloc.vec.Vec.push_of_lt acc a lt
    obtain ⟨n, out, le, rest, eq⟩ := ih acc1 (by change (acc.val ++ [a]).length + xs.length < _; simp at hfit ⊢; omega)
    refine ⟨n + 1, out, by simp; omega, .cont ?_ rest, ?_⟩
    · simp [Pending.bind_batch_loop.body, core.slice.iter.IteratorSliceIter.next_cons, alias_copy, hpush]
    · rw [eq]; change (acc.val ++ [a]) ++ xs = _; rw [List.append_assoc]; rfl

/-- What `Pending::bind_batch` produces: the combined alias list is valid, binds the
    original call, and agrees with the first phase on every operation-level lookup. -/
def BoundBatch (p : Pending) (cat : descriptor.Catalog) (aliases : Mappings) (out : Option request.Plan) : Prop :=
  ∃ m, ((∃ d, p.batch = some d ∧ Scan.Lookup (fun x => x.rpc = d.call.rpc) cat.methods.val m) ∨
       (p.batch = none ∧ m = none)) ∧
  match m, p.batch, p.plan with
  | some method, some d, some first =>
    ∃ all : Mappings, all.val = d.aliases.val ++ aliases.val ∧
      Pick (ValidMappings cat all)
        (fun o => ∃ res, FullBody JsonBody cat method ⟨d.call.rpc, d.call.encoding, d.call.body⟩ all res ∧
          match res with
          | none => o = none
          | some plan => Pick (SameOperation plan first) (· = some plan) (· = none) o)
        (· = none) out
  | _, _, _ => out = none

theorem bind_batch {p : Pending} {cat : descriptor.Catalog} {aliases : Mappings}
    (fit : ∀ d, p.batch = some d → d.aliases.val.length + aliases.val.length < UScalarTy.Usize.size)
    (bound : ∀ d (all : Mappings) m, p.batch = some d → all.val = d.aliases.val ++ aliases.val →
      ValidMappings cat all → m ∈ cat.methods.val → m.rpc = d.call.rpc →
      Gives Decoded (request.bind_with_aliases cat m ⟨d.call.rpc, d.call.encoding, d.call.body⟩ (.Verified all))
        (FullBody JsonBody cat m ⟨d.call.rpc, d.call.encoding, d.call.body⟩ all)) :
    Gives Eq (Pending.bind_batch p cat aliases) (BoundBatch p cat aliases) := by
  unfold Pending.bind_batch Pending.batch_method
  cases hb : p.batch with
  | none =>
    simp only [bind_ok]
    refine (ret rfl).same fun o => ?_
    unfold BoundBatch; rw [hb]
    constructor
    · rintro ⟨m', hm', rest⟩
      rcases hm' with ⟨_, bad, _⟩ | ⟨_, rfl⟩
      · cases bad
      · exact rest
    · rintro rfl; exact ⟨none, .inr ⟨rfl, rfl⟩, rfl⟩
  | some d =>
    obtain ⟨m, hlook, hspec⟩ := Lookup.rpc cat d.call.rpc
    have only (w) : Scan.Lookup (fun x => x.rpc = d.call.rpc) cat.methods.val w ↔ w = m :=
      ⟨fun h => h.unique hspec, fun h => h.symm ▸ hspec⟩
    have hmethod : (do let s ← alloc.string.String.deref d.call.rpc; descriptor.Catalog.method cat s) = .ok m := hlook
    refine known hmethod ?_
    cases m with
    | none =>
      refine (ret rfl).same fun o => ?_
      unfold BoundBatch; rw [hb]
      constructor
      · rintro ⟨m', hm', rest⟩
        rcases hm' with ⟨d', hd', hl⟩ | ⟨bad, _⟩
        · cases hd'; cases (only m').mp hl; exact rest
        · cases bad
      · rintro rfl; exact ⟨none, .inl ⟨d, rfl, hspec⟩, rfl⟩
    | some method =>
      cases hp : p.plan with
      | none =>
        refine (ret rfl).same fun o => ?_
        unfold BoundBatch; rw [hb, hp]
        constructor
        · rintro ⟨m', hm', rest⟩
          rcases hm' with ⟨d', hd', hl⟩ | ⟨bad, _⟩
          · cases hd'; cases (only m').mp hl; exact rest
          · cases bad
        · rintro rfl; exact ⟨some method, .inl ⟨d, rfl, hspec⟩, rfl⟩
      | some first =>
        have hclone : alloc.slice.Slice.to_vec alias.Alias.Insts.CoreCloneClone d.aliases = .ok d.aliases :=
          alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => alias_copy x
        obtain ⟨all, hloop, hval⟩ := bind_batch_loop_exact aliases.val d.aliases (fit d hb)
        have hvalid := Alias.valid_for_catalog_iff cat all
        refine known hclone (known rfl (known hloop ?_))
        have hbase : ∀ o, BoundBatch p cat aliases o ↔
            Pick (ValidMappings cat all)
              (fun o => ∃ res, FullBody JsonBody cat method ⟨d.call.rpc, d.call.encoding, d.call.body⟩ all res ∧
                match res with
                | none => o = none
                | some plan => Pick (SameOperation plan first) (· = some plan) (· = none) o)
              (· = none) o := by
          intro o
          unfold BoundBatch
          rw [hb, hp]
          constructor
          · rintro ⟨m', hm', rest⟩
            have hm_eq : m' = some method := by
              rcases hm' with ⟨d', hd', hl⟩ | ⟨bad, _⟩
              · cases hd'; exact (only m').mp hl
              · cases bad
            subst hm_eq
            obtain ⟨k', hk', rest⟩ := rest
            have hkeq : k' = all := Slice.val_inj (hk'.trans hval.symm)
            subst hkeq; exact rest
          · intro h
            exact ⟨some method, .inl ⟨d, rfl, hspec⟩, all, hval, h⟩
        refine Gives.same ?_ hbase
        obtain ⟨bv, hbv, hspecv⟩ := hvalid
        refine known hbv (pick_iff hspecv (fun ok => ?_) (fun _ => ret rfl))
        have hcall : request.EncodedCall.as_call d.call = .ok ⟨d.call.rpc, d.call.encoding, d.call.body⟩ := rfl
        refine known hcall ?_
        rw [Scan.Lookup] at hspec
        obtain ⟨r, v, hrun, hdec, honly⟩ := bound d all method hb hval ok hspec.mem hspec.1
        refine known hrun ?_
        cases hdec with
        | no =>
          refine (ret rfl).same fun o => ?_
          constructor
          · rintro ⟨res, hres, ho⟩
            cases (honly res).mp hres; exact ho
          · rintro rfl; exact ⟨none, (honly none).mpr rfl, rfl⟩
        | yes =>
          rename_i plan
          obtain ⟨bs, hbs, hspecs⟩ := same_operation plan first
          refine known hbs ?_
          cases bs with
          | true =>
            refine (ret rfl).same fun o => ?_
            constructor
            · rintro ⟨res, hres, ho⟩
              cases (honly res).mp hres
              exact (ho.resolve_right fun h => h.1 (hspecs.mp rfl)).2
            · rintro rfl; exact ⟨some plan, (honly (some plan)).mpr rfl, .inl ⟨hspecs.mp rfl, rfl⟩⟩
          | false =>
            refine (ret rfl).same fun o => ?_
            constructor
            · rintro ⟨res, hres, ho⟩
              cases (honly res).mp hres
              exact (ho.resolve_left fun h => Bool.false_ne_true (hspecs.mpr h.1)).2
            · rintro rfl; exact ⟨some plan, (honly (some plan)).mpr rfl, .inr ⟨mt hspecs.mpr Bool.false_ne_true, rfl⟩⟩

private theorem pending_fault (p : Pending) :
    Pending.fault p = .ok {Handler.unavailable p.domain with alerts := p.alerts} := by
  unfold Pending.fault server.Status.fault server.Status.error Handler.unavailable
  simp [alloc.string.String.deref, alloc.string.String.as_str, alloc.string.String.from_str]

/-- What phase 2 produces once the obligation, revision, and pin match. -/
def ResolvedBatchStep (p : Pending) (s : server.Server) (a : server.Authority) (aliases : Mappings) (out : Reply) : Prop :=
  ∃ bound_, BoundBatch p s.store.catalog aliases bound_ ∧
    match bound_ with
    | none => out = .Err {Handler.unavailable p.domain with alerts := p.alerts}
    | some plan =>
      ∃ d method, p.batch = some d ∧ Scan.Lookup (fun x => x.rpc = d.call.rpc) s.store.catalog.methods.val (some method) ∧
      ∃ next : Std.Usize, next.val = p.cursor.val + 1 ∧
      ∃ invalid : Bool, (invalid = true ↔ IsMalformed plan) ∧
      ∃ q, Batch {p with cursor := next, invalid, «open» := p.tasks.len} s a method plan q ∧
        Advances {q with plan := some plan} out

/-- What `Pending::resolve_batch` produces: it rejects any mismatch with a server fault,
    and otherwise schedules the bound batch and advances. -/
def ResolvesBatch (p : Pending) (s : server.Server) (a : server.Authority) (rev : Str)
    (aliases : Mappings) (out : Reply) : Prop :=
  ∃ t, p.tasks.val[p.cursor.val]? = some t ∧
    Pick (t.work = .BatchAliases ∧ p.revision = rev ∧ BeganOn p s a)
      (ResolvedBatchStep p s a aliases)
      (· = .Err {Handler.unavailable p.domain with alerts := p.alerts}) out

private theorem resolve_batch_bound {p : Pending} {s : server.Server} {a : server.Authority} {aliases : Mappings}
    (hlt : p.cursor.val < p.tasks.val.length) (hbegan : BeganOn p s a)
    (fit : ∀ d, p.batch = some d → d.aliases.val.length + aliases.val.length < UScalarTy.Usize.size)
    (bound : ∀ d (all : Mappings) m, p.batch = some d → all.val = d.aliases.val ++ aliases.val →
      ValidMappings s.store.catalog all → m ∈ s.store.catalog.methods.val → m.rpc = d.call.rpc →
      Gives Decoded (request.bind_with_aliases s.store.catalog m ⟨d.call.rpc, d.call.encoding, d.call.body⟩ (.Verified all))
        (FullBody JsonBody s.store.catalog m ⟨d.call.rpc, d.call.encoding, d.call.body⟩ all))
    (batchReady : ∀ d m plan, p.batch = some d → BeganOn p s a → BoundBatch p s.store.catalog aliases (some plan) →
      Scan.Lookup (fun x => x.rpc = d.call.rpc) s.store.catalog.methods.val (some m) →
      ∀ (next : Std.Usize) (invalid : Bool), next.val = p.cursor.val + 1 → (invalid = true ↔ IsMalformed plan) →
      ∃ cost, BatchInputs {p with cursor := next, invalid, «open» := p.tasks.len} a m plan cost) :
    Gives Eq
      (do
        let catalog ← store.Store.impl.catalog s.store
        let o1 ← Pending.bind_batch p catalog aliases
        match o1 with
        | none => let s1 ← Pending.fault p; Result.ok (core.result.Result.Err s1)
        | some plan =>
          let o2 ← Pending.batch_method p catalog
          match o2 with
          | none => let s1 ← Pending.fault p; Result.ok (core.result.Result.Err s1)
          | some method =>
            let i ← p.cursor + (⟨1, by decide⟩ : Std.Usize)
            let i1 := alloc.vec.Vec.len p.tasks
            let b3 ← server.is_malformed plan
            let self1 ← Pending.schedule_batch {p with cursor := i, invalid := b3, «open» := i1} s a method plan
            Pending.advance {self1 with plan := o1})
      (ResolvedBatchStep p s a aliases) := by
  have hfault := pending_fault p
  have hcat : store.Store.impl.catalog s.store = .ok s.store.catalog := rfl
  unfold ResolvedBatchStep
  refine known hcat (bind_fact (bind_batch fit bound) (fun bres hbres => ?_))
  cases bres with
  | none => exact known hfault (ret rfl)
  | some plan =>
    have ⟨d, hd_batch, _⟩ := hbegan
    have ⟨method, hlook⟩ : ∃ method, Scan.Lookup (fun x => x.rpc = d.call.rpc) s.store.catalog.methods.val (some method) := by
      obtain ⟨m', hm', hrest⟩ := hbres
      rcases hm' with ⟨d', hd', hl⟩ | ⟨bad, _⟩
      · cases hd'.symm.trans hd_batch
        cases m' with
        | none => rw [hd_batch] at hrest; cases hrest
        | some method => exact ⟨method, hl⟩
      · rw [hd_batch] at bad; cases bad
    have hbm : Pending.batch_method p s.store.catalog = .ok (some method) := by
      unfold Pending.batch_method
      rw [hd_batch]
      obtain ⟨m2, hrun2, hspec2⟩ := Lookup.rpc s.store.catalog d.call.rpc
      cases hspec2.unique hlook
      exact hrun2
    refine known hbm ?_
    have hroom : p.cursor.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt hlt p.tasks.bound
    let next : Std.Usize := ⟨p.cursor.val + 1, hroom⟩
    have hinc : p.cursor + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt _ _ hroom
    obtain ⟨inv, hinvRun, hinvSpec⟩ := is_malformed plan
    obtain ⟨cost, hbi⟩ := batchReady d method plan hd_batch hbegan hbres hlook next inv rfl hinvSpec
    obtain ⟨q, _, hqRun, rfl, hqSpec⟩ := Enforcement.batch s hbi
    refine known hinc (known hinvRun (known hqRun ?_))
    have hframed : Framed {q with plan := some plan} := (((hqSpec q).mpr rfl).framed hbi).with_plan plan
    refine (advance hframed.aligned).same fun out => ?_
    constructor
    · rintro ⟨d', method', hd', hlook', next', hnext', invalid', hinv', q', hq', hadv⟩
      cases hd'.symm.trans hd_batch
      cases hlook'.unique hlook
      have hnext_eq : next' = next := UScalar.val_inj hnext'
      subst hnext_eq
      cases Bool.eq_iff_iff.mpr (hinv'.trans hinvSpec.symm)
      cases (hqSpec q').mp hq'
      exact hadv
    · intro hadv
      exact ⟨d, method, hd_batch, hlook, next, rfl, inv, hinvSpec, q, (hqSpec q).mpr rfl, hadv⟩

theorem resolve_batch {p : Pending} {s : server.Server} {a : server.Authority} {rev : Str} {aliases : Mappings}
    (at_ : p.cursor.val < p.tasks.val.length)
    (fit : ∀ d, p.batch = some d → d.aliases.val.length + aliases.val.length < UScalarTy.Usize.size)
    (bound : ∀ d (all : Mappings) m, p.batch = some d → all.val = d.aliases.val ++ aliases.val →
      ValidMappings s.store.catalog all → m ∈ s.store.catalog.methods.val → m.rpc = d.call.rpc →
      Gives Decoded (request.bind_with_aliases s.store.catalog m ⟨d.call.rpc, d.call.encoding, d.call.body⟩ (.Verified all))
        (FullBody JsonBody s.store.catalog m ⟨d.call.rpc, d.call.encoding, d.call.body⟩ all))
    (batchReady : ∀ d m plan, p.batch = some d → BeganOn p s a → BoundBatch p s.store.catalog aliases (some plan) →
      Scan.Lookup (fun x => x.rpc = d.call.rpc) s.store.catalog.methods.val (some m) →
      ∀ (next : Std.Usize) (invalid : Bool), next.val = p.cursor.val + 1 → (invalid = true ↔ IsMalformed plan) →
      ∃ cost, BatchInputs {p with cursor := next, invalid, «open» := p.tasks.len} a m plan cost) :
    Gives Eq (Pending.resolve_batch p s a rev aliases) (ResolvesBatch p s a rev aliases) := by
  have hlt : p.cursor.val < p.tasks.val.length := at_
  have hget : p.tasks.val[p.cursor.val]? = some p.tasks.val[p.cursor.val] := List.getElem?_eq_getElem hlt
  have hfault := pending_fault p
  have hob : Pending.obligation p = .ok p.tasks.val[p.cursor.val].work := by
    simp [Pending.obligation, alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq, Slice.index_usize_of_lt p.tasks p.cursor hlt]
  unfold Pending.resolve_batch ResolvesBatch
  refine Gives.same (Q := Pick (p.tasks.val[p.cursor.val].work = .BatchAliases ∧ p.revision = rev ∧ BeganOn p s a)
      (ResolvedBatchStep p s a aliases)
      (· = .Err {Handler.unavailable p.domain with alerts := p.alerts})) ?_
      (fun out => by simp only [hget, Option.some.injEq, exists_eq_left'])
  refine known hob ?_
  cases hwork : p.tasks.val[p.cursor.val].work with
  | BatchAliases =>
    simp only [bind_ok, ite_true, true_and]
    have hne : core.cmp.impls.PartialEqShared.ne core.str.traits.PartialEqStr p.revision rev = .ok (decide (p.revision ≠ rev)) := by
      simp only [core.cmp.impls.PartialEqShared.ne, core.str.traits.PartialEqStr]
      change (do let r ← alloc.string.String.eq p.revision rev; pure !r) = _
      rw [textEquality, bind_ok]
      by_cases h : p.revision = rev <;> simp [h] <;> rfl
    refine known rfl (known hne ?_)
    by_cases hrev : p.revision = rev
    · have hne_f : decide (p.revision ≠ rev) = false := decide_eq_false (fun h => h hrev)
      simp only [hne_f, Bool.false_eq_true, ite_false]
      obtain ⟨bb, hbb, hspecb⟩ := began_on p s a
      refine Gives.same (Q := Pick (BeganOn p s a) (ResolvedBatchStep p s a aliases)
        (· = .Err {Handler.unavailable p.domain with alerts := p.alerts})) ?_
        (fun out => by simp [Pick, hrev])
      exact known hbb (pick_iff hspecb (fun hbegan => resolve_batch_bound hlt hbegan fit bound batchReady) (fun _ => known hfault (ret rfl)))
    · have hne_t : decide (p.revision ≠ rev) = true := decide_eq_true hrev
      simp only [hne_t, ite_true]
      exact known hfault ((ret rfl).same fun out => by simp [Pick, hrev])
  | Read _ | Resolve _ _ | FilterParents _ _ | FilterItems _ _ | Destination _ _ _ _ | PartialBatch | HandlerPolicy _ | DeploymentPolicy _ =>
    simp only [bind_ok, Bool.false_eq_true, ite_false]
    exact known hfault ((ret rfl).same fun out => by simp [Pick])

#print axioms same_operation
#print axioms began_on
#print axioms aim_phased
#print axioms prepare_for
#print axioms authorize_in_phases
#print axioms bind_batch
#print axioms resolve_batch
end AuthzProof.PhasedBatch
