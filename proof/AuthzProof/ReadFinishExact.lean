module
public import AuthzProof.FlowInvariants

/-! Exact relational characterization of `Read.finish`: an answer is
    produced iff it is the incoherent fault, or the coherent member/absent
    formula for the unique policy decision and first failing extra key. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ReadFinishExact
open AuthzProof
open AuthzProof.ReadFinish
open AuthzProof.ServerHelpers
open AuthzProof.ServerComposition

abbrev FinishReply := core.result.Result server.Outcome server.Status

def MemberWitness (d : server.Read) (_o : server.Observation)
    (facts : policy.Facts) (answer : FinishReply) : Prop :=
  ∃ (decision : policy.Decision) (extra : Option name.Text)
    (withStatus : name.Text → server.Status),
    policy.decide (alloc.vec.Vec.deref d.rules) d.denial.permission d.name
      facts d.errors = .ok decision ∧
    server.failed_extra (alloc.vec.Vec.deref d.rules)
      (alloc.vec.Vec.deref d.extra_keys) d.name facts d.errors = .ok extra ∧
    (∀ key, extra = some key →
      server.Status.with_permission d.denial key = .ok (withStatus key)) ∧
    answer = memberResult d decision extra withStatus

def AbsentWitness (d : server.Read) (_o : server.Observation)
    (answer : FinishReply) : Prop :=
  ∃ (decision : policy.Decision) (extra : Option name.Text)
    (withStatus : name.Text → server.Status),
    policy.decide (alloc.vec.Vec.deref d.rules) d.denial.permission d.name
      emptyFacts d.errors = .ok decision ∧
    server.failed_extra (alloc.vec.Vec.deref d.rules)
      (alloc.vec.Vec.deref d.extra_keys) d.name emptyFacts d.errors = .ok extra ∧
    (∀ key, extra = some key →
      server.Status.with_permission d.denial key = .ok (withStatus key)) ∧
    answer = absentResult d decision extra withStatus

def FinishSpec (d : server.Read) (o : server.Observation)
    (answer : FinishReply) : Prop :=
  (¬ Coherent d o ∧ answer = .Err (AuthzProof.Handler.unavailable d.denial.domain)) ∨
  ((Coherent d o ∧ (o.row = .Absent ∨ o.row = .NonMember) ∧
      AbsentWitness d o answer) ∨
   (∃ facts, Coherent d o ∧ o.row = .Member facts ∧
      MemberWitness d o facts answer))

private theorem finishSpec_of_total
    (d : server.Read) (o : server.Observation) (answer : FinishReply)
    (hroom : ReadRoom d)
    (h : server.Read.finish d o = .ok answer) :
    FinishSpec d o answer := by
  by_cases hc : Coherent d o
  · cases hrow : o.row with
    | Absent =>
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.denial.permission d.name emptyFacts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules)
          (alloc.vec.Vec.deref d.extra_keys) d.name emptyFacts d.errors
      cases opt with
      | none =>
        have heq := finish_absentlike d o decision none (fun _ => d.denial)
          hc (Or.inl hrow) hdec hopt (by intro key hk; cases hk)
        refine Or.inr (Or.inl ⟨hc, Or.inl hrow, ?_⟩)
        refine ⟨decision, none, (fun _ => d.denial), hdec, hopt, ?_, ?_⟩
        · intro key hk; cases hk
        · exact (Result.ok.inj (heq.symm.trans h)).symm
      | some key =>
        have hroomKey := hroom key (hfirst key rfl).mem
        obtain ⟨st, hst⟩ := with_permission_exists_of_room d.denial key hroomKey
        have heq := finish_absentlike d o decision (some key) (fun _ => st)
          hc (Or.inl hrow) hdec hopt
          (by intro k hk; injection hk with hk; subst hk; exact hst)
        refine Or.inr (Or.inl ⟨hc, Or.inl hrow, ?_⟩)
        refine ⟨decision, some key, (fun _ => st), hdec, hopt, ?_, ?_⟩
        · intro k hk; injection hk with hk; subst hk; exact hst
        · exact (Result.ok.inj (heq.symm.trans h)).symm
    | NonMember =>
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.denial.permission d.name emptyFacts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules)
          (alloc.vec.Vec.deref d.extra_keys) d.name emptyFacts d.errors
      cases opt with
      | none =>
        have heq := finish_absentlike d o decision none (fun _ => d.denial)
          hc (Or.inr hrow) hdec hopt (by intro key hk; cases hk)
        refine Or.inr (Or.inl ⟨hc, Or.inr hrow, ?_⟩)
        refine ⟨decision, none, (fun _ => d.denial), hdec, hopt, ?_, ?_⟩
        · intro key hk; cases hk
        · exact (Result.ok.inj (heq.symm.trans h)).symm
      | some key =>
        have hroomKey := hroom key (hfirst key rfl).mem
        obtain ⟨st, hst⟩ := with_permission_exists_of_room d.denial key hroomKey
        have heq := finish_absentlike d o decision (some key) (fun _ => st)
          hc (Or.inr hrow) hdec hopt
          (by intro k hk; injection hk with hk; subst hk; exact hst)
        refine Or.inr (Or.inl ⟨hc, Or.inr hrow, ?_⟩)
        refine ⟨decision, some key, (fun _ => st), hdec, hopt, ?_, ?_⟩
        · intro k hk; injection hk with hk; subst hk; exact hst
        · exact (Result.ok.inj (heq.symm.trans h)).symm
    | Member facts =>
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.denial.permission d.name facts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules)
          (alloc.vec.Vec.deref d.extra_keys) d.name facts d.errors
      cases opt with
      | none =>
        have heq := finish_member d o facts decision none (fun _ => d.denial)
          hc hrow hdec hopt (by intro key hk; cases hk)
        refine Or.inr (Or.inr ⟨facts, hc, hrow, ?_⟩)
        refine ⟨decision, none, (fun _ => d.denial), hdec, hopt, ?_, ?_⟩
        · intro key hk; cases hk
        · exact (Result.ok.inj (heq.symm.trans h)).symm
      | some key =>
        have hroomKey := hroom key (hfirst key rfl).mem
        obtain ⟨st, hst⟩ := with_permission_exists_of_room d.denial key hroomKey
        have heq := finish_member d o facts decision (some key) (fun _ => st)
          hc hrow hdec hopt
          (by intro k hk; injection hk with hk; subst hk; exact hst)
        refine Or.inr (Or.inr ⟨facts, hc, hrow, ?_⟩)
        refine ⟨decision, some key, (fun _ => st), hdec, hopt, ?_, ?_⟩
        · intro k hk; injection hk with hk; subst hk; exact hst
        · exact (Result.ok.inj (heq.symm.trans h)).symm
  · have heq := finish_incoherent d o hc
    refine Or.inl ⟨hc, ?_⟩
    exact (Result.ok.inj (heq.symm.trans h)).symm

private theorem total_of_finishSpec
    (d : server.Read) (o : server.Observation) (answer : FinishReply)
    (hspec : FinishSpec d o answer) :
    server.Read.finish d o = .ok answer := by
  rcases hspec with ⟨hnc, hAns⟩ | ⟨⟨hc, hrow, witness⟩ | ⟨facts, hc, hrow, witness⟩⟩
  · rw [hAns]
    exact finish_incoherent d o hnc
  · rcases witness with ⟨decision, extra, withStatus, hdec, hopt, hwith, hAns⟩
    rw [hAns]
    exact finish_absentlike d o decision extra withStatus hc hrow hdec hopt hwith
  · rcases witness with ⟨decision, extra, withStatus, hdec, hopt, hwith, hAns⟩
    rw [hAns]
    exact finish_member d o facts decision extra withStatus hc hrow hdec hopt hwith

theorem finish_exact (d : server.Read) (o : server.Observation) (answer : FinishReply)
    (hroom : ReadRoom d) :
    server.Read.finish d o = .ok answer ↔ FinishSpec d o answer :=
  ⟨finishSpec_of_total d o answer hroom, total_of_finishSpec d o answer⟩


private theorem oneOutcome_shape (effect : server.Effect) :
    (oneOutcome effect).failed_requests.val = [] ∧
      ∃ e, (oneOutcome effect).effects.val = [e] :=
  ⟨rfl, effect, rfl⟩

private theorem finishAllowResult_ok_shape (d : server.Read)
    (out : server.Outcome) (h : finishAllowResult d = .Ok out) :
    out.failed_requests.val = [] ∧ ∃ e, out.effects.val = [e] := by
  unfold finishAllowResult at h
  by_cases hi : d.invalid
  · simp [hi] at h
  · simp only [hi, Bool.false_eq_true, ite_false] at h
    by_cases hv : d.validate_only
    · simp [hv] at h
      rw [← h]
      exact oneOutcome_shape .NoChange
    · simp [hv] at h
      rw [← h]
      exact oneOutcome_shape (effectForKind d.kind d.name)

private theorem finishAbsentResult_ok_shape (d : server.Read)
    (out : server.Outcome) (h : finishAbsentResult d = .Ok out) :
    out.failed_requests.val = [] ∧ ∃ e, out.effects.val = [e] := by
  unfold finishAbsentResult at h
  by_cases hi : d.invalid
  · simp [hi] at h
  · simp only [hi, Bool.false_eq_true, ite_false] at h
    by_cases hv : d.validate_only
    · simp [hv] at h
      rw [← h]
      exact oneOutcome_shape .NoChange
    · simp [hv] at h
      rw [← h]
      exact oneOutcome_shape (absentEffect d.kind d.name)

private theorem memberResult_ok_shape (d : server.Read)
    (decision : policy.Decision) (extra : Option name.Text)
    (withStatus : name.Text → server.Status) (out : server.Outcome)
    (h : memberResult d decision extra withStatus = .Ok out) :
    out.failed_requests.val = [] ∧ ∃ e, out.effects.val = [e] := by
  unfold memberResult at h
  cases decision with
  | Deny => simp at h
  | Allow =>
    cases extra with
    | none => exact finishAllowResult_ok_shape d out h
    | some key => simp at h

private theorem absentResult_ok_shape (d : server.Read)
    (decision : policy.Decision) (extra : Option name.Text)
    (withStatus : name.Text → server.Status) (out : server.Outcome)
    (h : absentResult d decision extra withStatus = .Ok out) :
    out.failed_requests.val = [] ∧ ∃ e, out.effects.val = [e] := by
  unfold absentResult at h
  dsimp only at h
  split at h <;> try split at h <;> try split at h <;> try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals first
    | exact finishAbsentResult_ok_shape d out h
    | simp_all

theorem finish_success_shape (d : server.Read) (o : server.Observation)
    (out : server.Outcome) (hroom : ReadRoom d)
    (h : server.Read.finish d o = .ok (.Ok out)) :
    out.failed_requests.val = [] ∧ ∃ e, out.effects.val = [e] := by
  have hspec := (finish_exact d o (.Ok out) hroom).mp h
  rcases hspec with ⟨hnc, hErr⟩ | ⟨hc, hrow, witness⟩ |
      ⟨facts, hc, hrow, witness⟩
  · cases hErr
  · rcases witness with ⟨decision, extra, withStatus, hdec, hopt, hwith, hAns⟩
    exact absentResult_ok_shape d decision extra withStatus out hAns.symm
  · rcases witness with ⟨decision, extra, withStatus, hdec, hopt, hwith, hAns⟩
    exact memberResult_ok_shape d decision extra withStatus out hAns.symm

theorem answer_finish_exact
    (answer : core.result.Result server.Proceed server.Status)
    (ansRoom : AnswerHasRoom answer) (o : server.Observation)
    (p : server.Proceed) (hAns : answer = .Ok p)
    (d : server.Read) (hstep : p.next = server.Step.Read d) :
    ∃ fin, server.Read.finish d o = .ok fin ∧ FinishSpec d o fin := by
  cases answer with
  | Err st => cases hAns
  | Ok p' =>
    injection hAns with hp
    subst hp
    have hroom : ReadRoom d := ansRoom d hstep
    obtain ⟨fin, hfin⟩ := finish_total d o hroom
    exact ⟨fin, hfin, (finish_exact d o fin hroom).mp hfin⟩

theorem authorize_finish_exact_of_bounds
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (o : server.Observation)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (hpriv : Assignments.NoPrivacyMark srv.catalog srv.policy caller)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result)
    (hPlanBound : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      ServerCapacity.PlanBound plan key) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin ∧ FinishSpec d o fin := by
  obtain ⟨answer, hAns, hroom⟩ := FlowInvariants.authorize_total_of_bounds
    srv caller call revision bound hpriv stored provided hBindTotal hPlanBound
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_exact answer hroom o p hp d hd


theorem authorize_finish_exact_of_catalog
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (o : server.Observation)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result)
    (hPlanBound : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      ServerCapacity.PlanBound plan key) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin ∧ FinishSpec d o fin := by
  obtain ⟨answer, hAns, hroom⟩ := FlowInvariants.authorize_total_of_catalog
    srv caller call revision bound hGrantsTotal hBindTotal hPlanBound
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_exact answer hroom o p hp d hd


theorem authorize_with_aliases_finish_exact_of_catalog
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (o : server.Observation)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result)
    (hPlanBound : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → ServerCapacity.PlanBound plan key) :
    ∃ answer,
      server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin ∧ FinishSpec d o fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    FlowInvariants.authorize_with_aliases_total_of_catalog srv caller call
      revision aliases bound hGrantsTotal hBindTotal hPlanBound
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_exact answer hroom o p hp d hd


theorem authorize_finish_exact_of_catalog_privacy
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (o : server.Observation)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (privacy : AuthzProof.ResolverPrivacy.PrivacyRoom srv.policy)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result)
    (hPlanBound : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      ServerCapacity.PlanBound plan key) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin ∧ FinishSpec d o fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    FlowInvariants.authorize_total_of_catalog_privacy srv caller call revision
      bound privacy stored provided hBindTotal hPlanBound
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_exact answer hroom o p hp d hd

end AuthzProof.ReadFinishExact
