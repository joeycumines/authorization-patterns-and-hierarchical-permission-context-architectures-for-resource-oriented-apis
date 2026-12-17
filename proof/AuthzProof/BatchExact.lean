module
public import AuthzProof.AuthorizeExact
public import AuthzProof.BatchGate
public import AuthzProof.BatchEffects
public import AuthzProof.ServerComposition
public import AuthzProof.ServerScans
public import AuthzProof.Denial
public import AuthzProof.CheckPreview
public import AuthzProof.ServerHelpers

/-! Exact necessity-and-sufficiency characterizations of the generated
    `server.authorize_batch` flow and its loops. All relations below describe
    results, obligations, effects, failed-request records and status fields
    independently of the generated control flow; the theorems relate the
    unedited translation to those relations in both directions. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace AuthzProof.BatchExact

open AuthzProof
open AuthzProof.ServerHelpers
open AuthzProof.ServerScans
open AuthzProof.CheckPreview
open AuthzProof.Denial
open AuthzProof.ServerFlow
open AuthzProof.AuthorizeExact
open AuthzProof.BatchGate
open AuthzProof.ServerComposition
open AuthzProof.BatchEffects

-- Small general utilities.

private theorem bool_false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

private theorem bool_true_of_not_false (b : Bool) (h : ¬ b = false) : b = true := by
  cases b with
  | false => exact False.elim (h rfl)
  | true => rfl

private theorem new_vec0 {α : Type} : alloc.vec.Vec.new α = ServerFlow.vec0 := rfl

private theorem runs_done_inv {α β : Type}
    {body : α → Result (ControlFlow α β)} {s : α} {n : Nat}
    {y : β} {r : Result β}
    (hbody : body s = .ok (.done y)) (hrun : Runs body s n r) : r = .ok y :=
  Runs.unique hrun (.done hbody)

private theorem runs_cont_inv {α β : Type}
    {body : α → Result (ControlFlow α β)} {s s' : α} {n : Nat}
    {r : Result β}
    (hbody : body s = .ok (.cont s')) (hrun : Runs body s n r) :
    ∃ n', n = n' + 1 ∧ Runs body s' n' r := by
  cases hrun with
  | done h =>
    rw [hbody] at h
    cases h
  | fail h =>
    rw [hbody] at h
    cases h
  | cont h rest =>
    rw [hbody] at h
    injection h with hcf
    cases hcf
    exact ⟨_, rfl, rest⟩

-- Exact field descriptions for batch denial and the outer gate.

def BatchDenialFields (domain : name.Text) (plan : request.Plan)
    (key : name.Text) (st : server.Status) : Prop :=
  server.batch_denial domain plan key = .ok st ∧
    st.code = .PermissionDenied ∧ st.reason = reasonText ∧
    st.domain = domain ∧ st.permission = key ∧
    st.resource.val.length < UScalarTy.Usize.size

theorem batch_denial_fields_of_eq (domain : name.Text) (plan : request.Plan)
    (key : name.Text) (st : server.Status) (hcap : BatchDenialCap plan key)
    (h : server.batch_denial domain plan key = .ok st) :
    BatchDenialFields domain plan key st := by
  obtain ⟨st0, resource, h0, hcode, hreason, hdomain, hperm, hres, hlen⟩ :=
    batch_denial_ok domain plan key hcap
  have hst : st = st0 := by
    injection h.symm.trans h0
  subst hst
  refine ⟨h0, hcode, hreason, hdomain, hperm, ?_⟩
  rw [hres]
  exact hlen

theorem batch_denial_fields_iff (domain : name.Text) (plan : request.Plan)
    (key : name.Text) (st : server.Status) (hcap : BatchDenialCap plan key) :
    server.batch_denial domain plan key = .ok st ↔
      BatchDenialFields domain plan key st := by
  constructor
  · exact batch_denial_fields_of_eq domain plan key st hcap
  · intro h; exact h.1

def GatePendingFail (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (check : request.Check) : Prop :=
  check.address ≠ .Unbound ∧
    policy.Ceiling.permits caller.credential check.permission = .ok true ∧
    server.method_check_preview method check rules errors = .ok .Pending

def GatePassAll (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (checks : List request.Check) : Prop :=
  ∀ check ∈ checks, GatePass method caller rules errors check

def GateRefusalOn (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain : name.Text) (plan : request.Plan) (key : name.Text)
    (checks : List request.Check) (st : server.Status) : Prop :=
  ∃ before check after,
    checks = before ++ check :: after ∧
    (∀ d ∈ before, GatePass method caller rules errors d) ∧
    ¬ GatePass method caller rules errors check ∧
    ((GatePendingFail method caller rules errors check ∧
        BatchDenialFields domain plan key st) ∨
      (¬ GatePendingFail method caller rules errors check ∧
        CheckDenialFields domain check st))

def OuterGateSpecOn (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain : name.Text) (plan : request.Plan) (key : name.Text)
    (checks : List request.Check)
    (result : core.result.Result Unit server.Status) : Prop :=
  match result with
  | .Ok _ => GatePassAll method caller rules errors checks
  | .Err st => GateRefusalOn method caller rules errors domain plan key checks st

def OuterGateSpec (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain : name.Text) (plan : request.Plan) (key : name.Text)
    (result : core.result.Result Unit server.Status) : Prop :=
  OuterGateSpecOn method caller rules errors domain plan key
    plan.operation.val result

private theorem gate_step_class (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (c : request.Check) (rest : List request.Check) :
    (GatePass method caller rules errors c ∧
      server.batch_outer_gate_loop.body method plan.operation plan.items
        plan.parent plan.partial plan.allow_missing plan.validate_only plan.invalid
        caller rules errors domain key ⟨c :: rest⟩ = .ok (.cont ⟨rest⟩)) ∨
    (GatePendingFail method caller rules errors c ∧
      ∀ st : server.Status,
        server.batch_denial domain plan key = .ok st →
        server.batch_outer_gate_loop.body method plan.operation plan.items
          plan.parent plan.partial plan.allow_missing plan.validate_only plan.invalid
          caller rules errors domain key ⟨c :: rest⟩ = .ok (.done (.Err st))) ∨
    (¬ GatePass method caller rules errors c ∧
      ¬ GatePendingFail method caller rules errors c ∧
      ∀ st : server.Status,
        server.check_denial domain c = .ok st →
        server.batch_outer_gate_loop.body method plan.operation plan.items
          plan.parent plan.partial plan.allow_missing plan.validate_only plan.invalid
          caller rules errors domain key ⟨c :: rest⟩ = .ok (.done (.Err st))) := by
  rcases c with ⟨permission, target, supplied, address⟩
  obtain ⟨bp, hbp⟩ := permits_total caller.credential permission
  obtain ⟨p, hp, _⟩ := method_check_preview_exact method
    { permission := permission, target := target, supplied := supplied,
      address := address } rules errors
  cases address with
  | Unbound =>
    right; right
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact h.1 rfl
    · intro h; exact h.1 rfl
    · intro st hst
      simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons, hst]
  | Concrete value =>
    cases bp with
    | false =>
      right; right
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hT := h.2.1
        rw [hbp] at hT
        cases hT
      · intro h
        have hT := h.2.1
        rw [hbp] at hT
        cases hT
      · intro st hst
        simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
          hst, hbp]
    | true =>
      cases p with
      | Allowed =>
        left
        refine ⟨⟨?_, hbp, hp⟩, ?_⟩
        · intro h; cases h
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp]
      | Refuse =>
        right; right
        refine ⟨?_, ?_, ?_⟩
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · intro st hst
          simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hst]
      | Pending =>
        right; left
        refine ⟨⟨?_, hbp, hp⟩, ?_⟩
        · intro h; cases h
        · intro st hst
          simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hst]
  | Wildcard pattern =>
    cases bp with
    | false =>
      right; right
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hT := h.2.1
        rw [hbp] at hT
        cases hT
      · intro h
        have hT := h.2.1
        rw [hbp] at hT
        cases hT
      · intro st hst
        simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
          hst, hbp]
    | true =>
      cases p with
      | Allowed =>
        left
        refine ⟨⟨?_, hbp, hp⟩, ?_⟩
        · intro h; cases h
        · simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp]
      | Refuse =>
        right; right
        refine ⟨?_, ?_, ?_⟩
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · intro h
          have hc := h.2.2
          rw [hp] at hc
          cases hc
        · intro st hst
          simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hst]
      | Pending =>
        right; left
        refine ⟨⟨?_, hbp, hp⟩, ?_⟩
        · intro h; cases h
        · intro st hst
          simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_cons,
            hbp, hp, hst]

private theorem gatePass_not_pending (method : descriptor.Method)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (check : request.Check)
    (hpass : GatePass method caller rules errors check) :
    ¬ GatePendingFail method caller rules errors check := by
  intro hpend
  have hA : server.method_check_preview method check rules errors = .ok .Allowed :=
    hpass.2.2
  have hP : server.method_check_preview method check rules errors = .ok .Pending :=
    hpend.2.2
  rw [hA] at hP
  cases hP

private theorem gate_runs_prefix (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (st : server.Status) (check : request.Check) (after : List request.Check)
    (hstop : ¬ GatePass method caller rules errors check ∧
      ((GatePendingFail method caller rules errors check ∧
          BatchDenialFields domain plan key st) ∨
        (¬ GatePendingFail method caller rules errors check ∧
          CheckDenialFields domain check st))) :
    ∀ before : List request.Check,
      (∀ d ∈ before, GatePass method caller rules errors d) →
      ∃ n, n ≤ (before ++ check :: after).length + 1 ∧
        Runs (fun iter =>
          server.batch_outer_gate_loop.body method plan.operation plan.items
            plan.parent plan.partial plan.allow_missing plan.validate_only
            plan.invalid caller rules errors domain key iter)
          ⟨before ++ check :: after⟩ n (.ok (.Err st)) := by
  intro before
  induction before with
  | nil =>
    intro _
    obtain ⟨hfail, hBranch⟩ := hstop
    have hdone : server.batch_outer_gate_loop.body method plan.operation
        plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
        plan.invalid caller rules errors domain key ⟨check :: after⟩ =
        .ok (.done (.Err st)) := by
      rcases gate_step_class method plan caller rules errors domain key check after with
        ⟨hpass, _⟩ | ⟨hpend, hbody⟩ | ⟨_, hnotpend, hbody⟩
      · exact False.elim (hfail hpass)
      · rcases hBranch with ⟨_, hfields⟩ | ⟨hnpend, _⟩
        · exact hbody st hfields.1
        · exact False.elim (hnpend hpend)
      · rcases hBranch with ⟨hpend, _⟩ | ⟨_, hfields⟩
        · exact False.elim (hnotpend hpend)
        · exact hbody st hfields.1
    exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), .done hdone⟩
  | cons d ds ih =>
    intro hbefore
    have hdPass : GatePass method caller rules errors d :=
      hbefore d List.mem_cons_self
    have htail : ∀ x ∈ ds, GatePass method caller rules errors x :=
      fun x hx => hbefore x (List.mem_cons_of_mem _ hx)
    obtain ⟨n, bound, run⟩ := ih htail
    rcases gate_step_class method plan caller rules errors domain key d
      (ds ++ check :: after) with ⟨_, hstep⟩ | ⟨hpend, _⟩ | ⟨hnotpass, _, _⟩
    · refine ⟨n + 1, ?_, .cont hstep run⟩
      simp only [List.cons_append, List.length_cons] at bound ⊢
      omega
    · exact False.elim ((gatePass_not_pending method caller rules errors d hdPass) hpend)
    · exact False.elim (hnotpass hdPass)

private theorem gate_runs_pass (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text) :
    ∀ checks : List request.Check,
      (∀ c ∈ checks, GatePass method caller rules errors c) →
      ∃ n, n ≤ checks.length + 1 ∧
        Runs (fun iter =>
          server.batch_outer_gate_loop.body method plan.operation plan.items
            plan.parent plan.partial plan.allow_missing plan.validate_only
            plan.invalid caller rules errors domain key iter)
          ⟨checks⟩ n (.ok (.Ok ())) := by
  intro checks
  induction checks with
  | nil =>
    intro _
    refine ⟨1, Nat.le_refl _, .done ?_⟩
    simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_nil]
  | cons c rest ih =>
    intro hpass
    have hc : GatePass method caller rules errors c := hpass c List.mem_cons_self
    have htail : ∀ d ∈ rest, GatePass method caller rules errors d :=
      fun d hd => hpass d (List.mem_cons_of_mem _ hd)
    obtain ⟨n, bound, run⟩ := ih htail
    rcases gate_step_class method plan caller rules errors domain key c rest with
      ⟨_, hstep⟩ | ⟨hpend, _⟩ | ⟨hnotpass, _, _⟩
    · refine ⟨n + 1, ?_, .cont hstep run⟩
      simp only [List.length_cons] at bound ⊢
      omega
    · exact False.elim ((gatePass_not_pending method caller rules errors c hc) hpend)
    · exact False.elim (hnotpass hc)

theorem check_denial_fields_iff (domain : name.Text) (check : request.Check)
    (st : server.Status) (hcap : CheckCap check) :
    server.check_denial domain check = .ok st ↔
      CheckDenialFields domain check st := by
  constructor
  · intro h
    obtain ⟨hc, hr, hd, hp, hs⟩ :=
      check_denial_fields_of_eq_cap domain check st hcap h
    exact ⟨h, hc, hr, hd, hp, hs⟩
  · intro h; exact h.1

private theorem gate_runs_spec (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hbatchCap : BatchDenialCap plan key) :
    ∀ (checks : List request.Check),
      (∀ c ∈ checks, CheckCap c) →
      ∀ (n : Nat) (result : core.result.Result Unit server.Status),
        Runs (fun iter =>
          server.batch_outer_gate_loop.body method plan.operation plan.items
            plan.parent plan.partial plan.allow_missing plan.validate_only
            plan.invalid caller rules errors domain key iter)
          ⟨checks⟩ n (.ok result) →
        OuterGateSpecOn method caller rules errors domain plan key checks result := by
  intro checks
  induction checks with
  | nil =>
    intro hcap n result hrun
    have hbody : server.batch_outer_gate_loop.body method plan.operation
        plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
        plan.invalid caller rules errors domain key ⟨[]⟩ =
        .ok (.done (.Ok ())) := by
      simp [server.batch_outer_gate_loop.body, IteratorSliceIter.next_nil]
    have hres := runs_done_inv hbody hrun
    have hresult : result = .Ok () := by injection hres
    rw [hresult]
    simp [OuterGateSpecOn, GatePassAll]
  | cons c rest ih =>
    intro hcap n result hrun
    have hcCap : CheckCap c := hcap c List.mem_cons_self
    have htailCap : ∀ d ∈ rest, CheckCap d :=
      fun d hd => hcap d (List.mem_cons_of_mem _ hd)
    rcases gate_step_class method plan caller rules errors domain key c rest with
      ⟨hcPass, hstep⟩ | ⟨hcPend, hbody⟩ | ⟨hcNotPass, hcNotPend, hbody⟩
    · obtain ⟨n', _, runTail⟩ := runs_cont_inv hstep hrun
      have htailSpec := ih htailCap n' result runTail
      cases result with
      | Ok u =>
        simp only [OuterGateSpecOn, GatePassAll] at htailSpec ⊢
        intro x hx
        cases List.mem_cons.mp hx with
        | inl hxc => rw [hxc]; exact hcPass
        | inr hxr => exact htailSpec x hxr
      | Err st =>
        simp only [OuterGateSpecOn, GateRefusalOn] at htailSpec ⊢
        rcases htailSpec with ⟨before, check, after, heq, hbefore, hfail, hbranch⟩
        refine ⟨c :: before, check, after, ?_, ?_, hfail, hbranch⟩
        · simp [heq]
        · intro d hd
          cases List.mem_cons.mp hd with
          | inl hdc => rw [hdc]; exact hcPass
          | inr hdb => exact hbefore d hdb
    · obtain ⟨st, resource, hst, hcode, hreason, hdomain, hperm, hres,
        hlen⟩ := batch_denial_ok domain plan key hbatchCap
      have hbodyDone := hbody st hst
      have hdone := runs_done_inv hbodyDone hrun
      have hresult : result = .Err st := by injection hdone
      rw [hresult]
      simp only [OuterGateSpecOn, GateRefusalOn]
      refine ⟨[], c, rest, rfl, by simp, ?_, Or.inl ⟨hcPend,
        batch_denial_fields_of_eq domain plan key st hbatchCap hst⟩⟩
      intro hpass
      exact (gatePass_not_pending method caller rules errors c hpass) hcPend
    · obtain ⟨st, resource, hst, hcode, hreason, hdomain, hperm, hspec⟩ :=
        check_denial_total domain c hcCap.1 hcCap.2.1 hcCap.2.2
      have hbodyDone := hbody st hst
      have hdone := runs_done_inv hbodyDone hrun
      have hresult : result = .Err st := by injection hdone
      rw [hresult]
      simp only [OuterGateSpecOn, GateRefusalOn]
      refine ⟨[], c, rest, rfl, by simp, hcNotPass,
        Or.inr ⟨hcNotPend, (check_denial_fields_iff domain c st hcCap).mp hst⟩⟩

theorem batch_outer_gate_exact_iff (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hcheck : PlanCheckCap plan) (hbatchCap : BatchDenialCap plan key)
    (result : core.result.Result Unit server.Status) :
    server.batch_outer_gate method plan caller rules errors domain key = .ok result ↔
      OuterGateSpec method caller rules errors domain plan key result := by
  constructor
  · intro hgate
    have hloop : server.batch_outer_gate_loop ⟨plan.operation.val⟩ method
        plan.operation plan.items plan.parent plan.partial plan.allow_missing
        plan.validate_only plan.invalid caller rules errors domain key =
        .ok result := by
      simpa [server.batch_outer_gate, alloc.vec.Vec.deref_eq,
        core.slice.iter.iter_eq_ok, bind_ok] using hgate
    have hiter := hloop
    simp only [server.batch_outer_gate_loop, loop] at hiter
    have hne : Result.ok result ≠ .exhausted := by simp
    obtain ⟨n, _, run⟩ := iterate_sound hiter hne
    exact gate_runs_spec method plan caller rules errors domain key hbatchCap
      plan.operation.val hcheck n result run
  · intro hspec
    have hloop : server.batch_outer_gate_loop ⟨plan.operation.val⟩ method
        plan.operation plan.items plan.parent plan.partial plan.allow_missing
        plan.validate_only plan.invalid caller rules errors domain key =
        .ok result := by
      cases result with
      | Ok u =>
        cases u
        simp only [OuterGateSpec] at hspec
        obtain ⟨n, bound, run⟩ :=
          gate_runs_pass method plan caller rules errors domain key
            plan.operation.val hspec
        unfold server.batch_outer_gate_loop loop
        exact run.iterate_eq bound
      | Err st =>
        simp only [OuterGateSpec, OuterGateSpecOn, GateRefusalOn] at hspec
        rcases hspec with ⟨before, check, after, heq, hbefore, hfail, hbranch⟩
        have hstop : ¬ GatePass method caller rules errors check ∧
            ((GatePendingFail method caller rules errors check ∧
                BatchDenialFields domain plan key st) ∨
              (¬ GatePendingFail method caller rules errors check ∧
                CheckDenialFields domain check st)) :=
          ⟨hfail, hbranch⟩
        obtain ⟨n, bound, run⟩ :=
          gate_runs_prefix method plan caller rules errors domain key st check after
            hstop before hbefore
        have hchecks : before ++ check :: after = plan.operation.val := heq.symm
        rw [hchecks] at run bound
        unfold server.batch_outer_gate_loop loop
        exact run.iterate_eq bound
    simp only [server.batch_outer_gate, alloc.vec.Vec.deref_eq,
      core.slice.iter.iter_eq_ok, bind_ok, hloop]

-- Partial batch outcome: item classification and loop relation.

def PartialItemSuccess (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (item : request.Item) : Prop :=
  item.invalid = false ∧
    server.item_unbound item = .ok false ∧
    server.item_credential_denied item caller = .ok false ∧
    server.item_allowed_static item rules errors = .ok true

def PartialItemFailure (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text) (universal : Bool)
    (item : request.Item) (st : server.Status) : Prop :=
  (item.invalid = true ∧ st = invalidArgument domain) ∨
  (item.invalid = false ∧ server.item_unbound item = .ok true ∧
    ((universal = true ∧ st = invalidArgument domain) ∨
      (universal = false ∧
        server.batch_item_denial domain item key = .ok st))) ∨
  (item.invalid = false ∧ server.item_unbound item = .ok false ∧
    (server.item_credential_denied item caller = .ok true ∨
      (server.item_credential_denied item caller = .ok false ∧
        server.item_allowed_static item rules errors = .ok false)) ∧
    server.batch_item_denial domain item key = .ok st)

inductive PartialListRel (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text) (universal : Bool) :
    Std.Usize → List request.Item → List server.Effect →
      List (Std.Usize × server.Status) → Prop
  | nil (index : Std.Usize) :
      PartialListRel method plan caller rules errors domain key universal
        index [] [] []
  | successNone (index : Std.Usize) (item : request.Item)
      (rest : List request.Item) (effTail : List server.Effect)
      (failTail : List (Std.Usize × server.Status)) (next : Std.Usize) :
      PartialItemSuccess caller rules errors item →
      itemEffectSpec method item = none →
      index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next →
      PartialListRel method plan caller rules errors domain key universal
        next rest effTail failTail →
      PartialListRel method plan caller rules errors domain key universal
        index (item :: rest) effTail failTail
  | successSome (index : Std.Usize) (item : request.Item)
      (rest : List request.Item) (effTail : List server.Effect)
      (failTail : List (Std.Usize × server.Status)) (next : Std.Usize)
      (effect : server.Effect) :
      PartialItemSuccess caller rules errors item →
      itemEffectSpec method item = some effect →
      index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next →
      PartialListRel method plan caller rules errors domain key universal
        next rest effTail failTail →
      PartialListRel method plan caller rules errors domain key universal
        index (item :: rest) (effect :: effTail) failTail
  | failure (index : Std.Usize) (item : request.Item)
      (rest : List request.Item) (effTail : List server.Effect)
      (failTail : List (Std.Usize × server.Status)) (next : Std.Usize)
      (st : server.Status) :
      PartialItemFailure caller rules errors domain key universal item st →
      index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next →
      PartialListRel method plan caller rules errors domain key universal
        next rest effTail failTail →
      PartialListRel method plan caller rules errors domain key universal
        index (item :: rest) effTail ((index, st) :: failTail)

private theorem partial_success_not_failure (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool) (item : request.Item)
    (hsucc : PartialItemSuccess caller rules errors item) :
    ¬ ∃ st, PartialItemFailure caller rules errors domain key universal item st := by
  rintro ⟨st, hfail⟩
  rcases hsucc with ⟨hi, hu, hc, ha⟩
  rcases hfail with ⟨hi', _⟩ | ⟨hi', hu', _⟩ | ⟨hi', hu', hc', _⟩
  · rw [hi] at hi'; cases hi'
  · rw [hu] at hu'; cases hu'
  · rcases hc' with hct | ⟨hcf, haf⟩
    · rw [hc] at hct; cases hct
    · rw [ha] at haf; cases haf

private theorem partial_item_dichotomy (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool) (item : request.Item)
    (hden : ∃ st, server.batch_item_denial domain item key = .ok st) :
    PartialItemSuccess caller rules errors item ∨
      ∃ st, PartialItemFailure caller rules errors domain key universal item st := by
  obtain ⟨bu, hu, _⟩ := item_unbound_exact item
  obtain ⟨bc, hc, _⟩ := item_credential_denied_exact item caller
  obtain ⟨ba, ha, _⟩ := item_allowed_static_exact item rules errors
  cases hi : item.invalid with
  | true =>
    right
    exact ⟨invalidArgument domain, Or.inl ⟨hi, rfl⟩⟩
  | false =>
    cases bu with
    | true =>
      cases universal with
      | true =>
        right
        exact ⟨invalidArgument domain,
          Or.inr (Or.inl ⟨hi, hu, Or.inl ⟨rfl, rfl⟩⟩)⟩
      | false =>
        obtain ⟨st, hst⟩ := hden
        right
        exact ⟨st, Or.inr (Or.inl ⟨hi, hu, Or.inr ⟨rfl, hst⟩⟩)⟩
    | false =>
      cases bc with
      | true =>
        obtain ⟨st, hst⟩ := hden
        right
        exact ⟨st, Or.inr (Or.inr ⟨hi, hu, Or.inl hc, hst⟩)⟩
      | false =>
        cases ba with
        | false =>
          obtain ⟨st, hst⟩ := hden
          right
          exact ⟨st, Or.inr (Or.inr ⟨hi, hu,
            Or.inr ⟨hc, ha⟩, hst⟩)⟩
        | true =>
          left
          exact ⟨hi, hu, hc, ha⟩

theorem partial_list_rel_failed_len_le (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool) :
    ∀ {index : Std.Usize} {items : List request.Item}
      {effs : List server.Effect} {fails : List (Std.Usize × server.Status)},
      PartialListRel method plan caller rules errors domain key universal
        index items effs fails →
      fails.length ≤ items.length := by
  intro index items effs fails hrel
  induction hrel with
  | nil => simp
  | successNone index item rest effTail failTail next hsucc heff hnext tail ih =>
    simp only [List.length_cons]
    omega
  | successSome index item rest effTail failTail next effect hsucc heff hnext tail ih =>
    simp only [List.length_cons]
    omega
  | failure index item rest effTail failTail next st hfail hnext tail ih =>
    simp only [List.length_cons, List.length_cons]
    omega

theorem partial_list_rel_failed_len_eq_iff (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool) :
    ∀ {index : Std.Usize} {items : List request.Item}
      {effs : List server.Effect} {fails : List (Std.Usize × server.Status)},
      PartialListRel method plan caller rules errors domain key universal
        index items effs fails →
      (fails.length = items.length ↔
        ∀ item ∈ items,
          ∃ st, PartialItemFailure caller rules errors domain key universal item st) := by
  intro index items effs fails hrel
  induction hrel with
  | nil =>
    simp
  | successNone index item rest effTail failTail next hsucc heff hnext tail ih =>
    constructor
    · intro hlen
      have hle := partial_list_rel_failed_len_le method plan caller rules errors
        domain key universal tail
      simp only [List.length_cons] at hlen
      omega
    · intro hall
      have hfailItem : ∃ st, PartialItemFailure caller rules errors domain key
          universal item st := hall item List.mem_cons_self
      exact False.elim ((partial_success_not_failure caller rules errors domain key
        universal item hsucc) hfailItem)
  | successSome index item rest effTail failTail next effect hsucc heff hnext tail ih =>
    constructor
    · intro hlen
      have hle := partial_list_rel_failed_len_le method plan caller rules errors
        domain key universal tail
      simp only [List.length_cons] at hlen
      omega
    · intro hall
      have hfailItem : ∃ st, PartialItemFailure caller rules errors domain key
          universal item st := hall item List.mem_cons_self
      exact False.elim ((partial_success_not_failure caller rules errors domain key
        universal item hsucc) hfailItem)
  | failure index item rest effTail failTail next st hfail hnext tail ih =>
    simp only [List.length_cons] at ih ⊢
    constructor
    · intro hlen
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxi =>
        rw [hxi]
        exact ⟨st, hfail⟩
      | inr hxr =>
        exact (ih.mp (by omega)) x hxr
    · intro hall
      have hrest : ∀ x ∈ rest, ∃ s, PartialItemFailure caller rules errors
          domain key universal x s :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hlenTail : failTail.length = rest.length := ih.mpr hrest
      omega

theorem partial_list_rel_effects_len_le (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool) :
    ∀ {index : Std.Usize} {items : List request.Item}
      {effs : List server.Effect} {fails : List (Std.Usize × server.Status)},
      PartialListRel method plan caller rules errors domain key universal
        index items effs fails →
      effs.length ≤ items.length := by
  intro index items effs fails hrel
  induction hrel with
  | nil => simp
  | successNone index item rest effTail failTail next hsucc heff hnext tail ih =>
    simp only [List.length_cons]
    omega
  | successSome index item rest effTail failTail next effect hsucc heff hnext tail ih =>
    simp only [List.length_cons, List.length_cons]
    omega
  | failure index item rest effTail failTail next st hfail hnext tail ih =>
    simp only [List.length_cons]
    omega

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem partial_loop_rel_runs (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool)
    (hden : ∀ it ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain it key = .ok st) :
    ∀ (rest : List request.Item) (index : Std.Usize)
      (effects : alloc.vec.Vec server.Effect)
      (failed : alloc.vec.Vec (Std.Usize × server.Status)),
      index.val + rest.length = plan.items.val.length →
      plan.items.val.drop index.val = rest →
      effects.val.length ≤ index.val →
      failed.val.length ≤ index.val →
      ∃ (n : Nat) (newEff : List server.Effect)
        (newFail : List (Std.Usize × server.Status))
        (outEff : alloc.vec.Vec server.Effect)
        (outFail : alloc.vec.Vec (Std.Usize × server.Status)),
        n ≤ rest.length + 1 ∧
        PartialListRel method plan caller rules errors domain key universal
          index rest newEff newFail ∧
        outEff.val = effects.val ++ newEff ∧
        outFail.val = failed.val ++ newFail ∧
        Runs (fun state : alloc.vec.Vec server.Effect ×
              alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize =>
            server.partial_batch_outcome_loop.body method plan caller rules
              errors domain key universal state.1 state.2.1 state.2.2)
          (effects, failed, index) n (.ok (plan.items, outEff, outFail)) := by
  intro rest
  induction rest with
  | nil =>
    intro index effects failed hfit hdrop heff hfail
    have hnot : ¬ index < alloc.vec.Vec.len plan.items := by
      show ¬ index.val < plan.items.val.length
      simp at hfit
      omega
    refine ⟨1, [], [], effects, failed, Nat.le_refl _, .nil index, by simp,
      by simp, .done ?_⟩
    simp [server.partial_batch_outcome_loop.body, hnot]
  | cons item tail ih =>
    intro index effects failed hfit hdrop heff hfail
    have hlt : index.val < plan.items.val.length := by simp at hfit; omega
    have hcond : index < alloc.vec.Vec.len plan.items := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : plan.items.val[index.val] = item := hhead.1
    have htailDrop : plan.items.val.drop (index.val + 1) = tail := hhead.2
    have hitemMem : item ∈ plan.items.val := by
      rw [← hget]
      exact List.getElem_mem hlt
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
        plan.items index = .ok item := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    have hboundNext : index.val + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    let next : Std.Usize := ⟨index.val + 1, hboundNext⟩
    have hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt index _ hboundNext
    have hfitNext : next.val + tail.length = plan.items.val.length := by
      show index.val + 1 + tail.length = plan.items.val.length
      simp at hfit; omega
    have hdropNext : plan.items.val.drop next.val = tail := by
      show plan.items.val.drop (index.val + 1) = tail
      exact htailDrop
    have hroomFail : failed.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    have hroomEff : effects.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    have hidxVal : index.val < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    have hnextVal : next.val = index.val + 1 := rfl
    have heffNext0 : effects.val.length ≤ next.val := by
      show effects.val.length ≤ index.val + 1; omega
    have hfailNext0 : failed.val.length ≤ next.val := by
      show failed.val.length ≤ index.val + 1; omega
    -- Split on the independent item classification.
    obtain ⟨bu, hu, _⟩ := item_unbound_exact item
    obtain ⟨bc, hc, _⟩ := item_credential_denied_exact item caller
    obtain ⟨ba, ha, _⟩ := item_allowed_static_exact item rules errors
    have heffeq := item_effect_exact method item
    cases hi : item.invalid with
    | true =>
      have hst := invalid_argument_exact domain
      let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
        ⟨failed.val ++ [(index, invalidArgument domain)], by simpa using hroomFail⟩
      have hpushFail : alloc.vec.Vec.push failed
          (index, invalidArgument domain) = .ok outFailed :=
        alloc.vec.Vec.push_of_lt failed (index, invalidArgument domain) hroomFail
      have hstep : server.partial_batch_outcome_loop.body method plan caller
          rules errors domain key universal effects failed index =
          .ok (.cont (effects, outFailed, next)) := by
        simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hst,
          hpushFail, hnext]
      have hfailNext : outFailed.val.length ≤ next.val := by
        simp only [outFailed, next, List.length_append, List.length_cons,
          List.length_nil]
        omega
      obtain ⟨n, newEff, newFail, outEff, outFail, bound, rel, heffOut,
        hfailOut, run⟩ :=
        ih next effects outFailed hfitNext hdropNext heffNext0 hfailNext
      refine ⟨n + 1, newEff, (index, invalidArgument domain) :: newFail,
        outEff, outFail, Nat.succ_le_succ bound, ?_, heffOut, ?_, .cont hstep run⟩
      · apply PartialListRel.failure index item tail newEff newFail next
          (invalidArgument domain)
        · exact Or.inl ⟨hi, rfl⟩
        · exact hnext
        · exact rel
      · simp only [outFailed, List.append_assoc] at hfailOut
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hfailOut
    | false =>
      cases bu with
      | true =>
        by_cases huniv : universal = true
        · have hst := invalid_argument_exact domain
          let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
            ⟨failed.val ++ [(index, invalidArgument domain)], by simpa using hroomFail⟩
          have hpushFail : alloc.vec.Vec.push failed
              (index, invalidArgument domain) = .ok outFailed :=
            alloc.vec.Vec.push_of_lt failed (index, invalidArgument domain) hroomFail
          have hstep : server.partial_batch_outcome_loop.body method plan caller
              rules errors domain key universal effects failed index =
              .ok (.cont (effects, outFailed, next)) := by
            simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
              hst, hpushFail, hnext, huniv]
          have hfailNext : outFailed.val.length ≤ next.val := by
            simp only [outFailed, next, List.length_append, List.length_cons,
              List.length_nil]
            omega
          obtain ⟨n, newEff, newFail, outEff, outFail, bound, rel, heffOut,
            hfailOut, run⟩ :=
            ih next effects outFailed hfitNext hdropNext heffNext0 hfailNext
          refine ⟨n + 1, newEff, (index, invalidArgument domain) :: newFail,
            outEff, outFail, Nat.succ_le_succ bound, ?_, heffOut, ?_, .cont hstep run⟩
          · apply PartialListRel.failure index item tail newEff newFail next
              (invalidArgument domain)
            · exact Or.inr (Or.inl ⟨hi, hu, Or.inl ⟨huniv, rfl⟩⟩)
            · exact hnext
            · exact rel
          · simp only [outFailed, List.append_assoc] at hfailOut
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hfailOut
        · have hunivF : universal = false := bool_false_of_not_true universal huniv
          obtain ⟨stItem, hstItem⟩ := hden item hitemMem
          let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
            ⟨failed.val ++ [(index, stItem)], by simpa using hroomFail⟩
          have hpushFail : alloc.vec.Vec.push failed (index, stItem) = .ok outFailed :=
            alloc.vec.Vec.push_of_lt failed (index, stItem) hroomFail
          have hstep : server.partial_batch_outcome_loop.body method plan caller
              rules errors domain key universal effects failed index =
              .ok (.cont (effects, outFailed, next)) := by
            simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
              hstItem, hpushFail, hnext, hunivF]
          have hfailNext : outFailed.val.length ≤ next.val := by
            simp only [outFailed, next, List.length_append, List.length_cons,
              List.length_nil]
            omega
          obtain ⟨n, newEff, newFail, outEff, outFail, bound, rel, heffOut,
            hfailOut, run⟩ :=
            ih next effects outFailed hfitNext hdropNext heffNext0 hfailNext
          refine ⟨n + 1, newEff, (index, stItem) :: newFail, outEff, outFail,
            Nat.succ_le_succ bound, ?_, heffOut, ?_, .cont hstep run⟩
          · apply PartialListRel.failure index item tail newEff newFail next stItem
            · exact Or.inr (Or.inl ⟨hi, hu, Or.inr ⟨hunivF, hstItem⟩⟩)
            · exact hnext
            · exact rel
          · simp only [outFailed, List.append_assoc] at hfailOut
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hfailOut
      | false =>
        cases bc with
        | true =>
          obtain ⟨stItem, hstItem⟩ := hden item hitemMem
          let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
            ⟨failed.val ++ [(index, stItem)], by simpa using hroomFail⟩
          have hpushFail : alloc.vec.Vec.push failed (index, stItem) = .ok outFailed :=
            alloc.vec.Vec.push_of_lt failed (index, stItem) hroomFail
          have hstep : server.partial_batch_outcome_loop.body method plan caller
              rules errors domain key universal effects failed index =
              .ok (.cont (effects, outFailed, next)) := by
            simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
              hc, hstItem, hpushFail, hnext]
          have hfailNext : outFailed.val.length ≤ next.val := by
            simp only [outFailed, next, List.length_append, List.length_cons,
              List.length_nil]
            omega
          obtain ⟨n, newEff, newFail, outEff, outFail, bound, rel, heffOut,
            hfailOut, run⟩ :=
            ih next effects outFailed hfitNext hdropNext heffNext0 hfailNext
          refine ⟨n + 1, newEff, (index, stItem) :: newFail, outEff, outFail,
            Nat.succ_le_succ bound, ?_, heffOut, ?_, .cont hstep run⟩
          · apply PartialListRel.failure index item tail newEff newFail next stItem
            · exact Or.inr (Or.inr ⟨hi, hu, Or.inl hc, hstItem⟩)
            · exact hnext
            · exact rel
          · simp only [outFailed, List.append_assoc] at hfailOut
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using hfailOut
        | false =>
          cases ba with
          | false =>
            obtain ⟨stItem, hstItem⟩ := hden item hitemMem
            let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
              ⟨failed.val ++ [(index, stItem)], by simpa using hroomFail⟩
            have hpushFail : alloc.vec.Vec.push failed (index, stItem) = .ok outFailed :=
              alloc.vec.Vec.push_of_lt failed (index, stItem) hroomFail
            have hstep : server.partial_batch_outcome_loop.body method plan caller
                rules errors domain key universal effects failed index =
                .ok (.cont (effects, outFailed, next)) := by
              simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
                hc, ha, hstItem, hpushFail, hnext]
            have hfailNext : outFailed.val.length ≤ next.val := by
              simp only [outFailed, next, List.length_append, List.length_cons,
                List.length_nil]
              omega
            obtain ⟨n, newEff, newFail, outEff, outFail, bound, rel, heffOut,
              hfailOut, run⟩ :=
              ih next effects outFailed hfitNext hdropNext heffNext0 hfailNext
            refine ⟨n + 1, newEff, (index, stItem) :: newFail, outEff, outFail,
              Nat.succ_le_succ bound, ?_, heffOut, ?_, .cont hstep run⟩
            · apply PartialListRel.failure index item tail newEff newFail next stItem
              · exact Or.inr (Or.inr ⟨hi, hu, Or.inr ⟨hc, ha⟩, hstItem⟩)
              · exact hnext
              · exact rel
            · simp only [outFailed, List.append_assoc] at hfailOut
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using hfailOut
          | true =>
            cases he : itemEffectSpec method item with
            | none =>
              have hstep : server.partial_batch_outcome_loop.body method plan caller
                  rules errors domain key universal effects failed index =
                  .ok (.cont (effects, failed, next)) := by
                simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
                  hc, ha, heffeq, he, hnext]
              obtain ⟨n, newEff, newFail, outEff, outFail, bound, rel, heffOut,
                hfailOut, run⟩ :=
                ih next effects failed hfitNext hdropNext heffNext0 hfailNext0
              refine ⟨n + 1, newEff, newFail, outEff, outFail,
                Nat.succ_le_succ bound, ?_, heffOut, hfailOut, .cont hstep run⟩
              apply PartialListRel.successNone index item tail newEff newFail next
              · exact ⟨hi, hu, hc, ha⟩
              · exact he
              · exact hnext
              · exact rel
            | some effect =>
              let outEffects : alloc.vec.Vec server.Effect :=
                ⟨effects.val ++ [effect], by simpa using hroomEff⟩
              have hpushEff : alloc.vec.Vec.push effects effect = .ok outEffects :=
                alloc.vec.Vec.push_of_lt effects effect hroomEff
              have heffNext : outEffects.val.length ≤ next.val := by
                simp only [outEffects, next, List.length_append, List.length_cons,
                  List.length_nil]
                omega
              have hstep : server.partial_batch_outcome_loop.body method plan caller
                  rules errors domain key universal effects failed index =
                  .ok (.cont (outEffects, failed, next)) := by
                simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
                  hc, ha, heffeq, he, hpushEff, hnext]
              obtain ⟨n, newEff, newFail, outEff, outFail, bound, rel, heffOut,
                hfailOut, run⟩ :=
                ih next outEffects failed hfitNext hdropNext heffNext hfailNext0
              refine ⟨n + 1, effect :: newEff, newFail, outEff, outFail,
                Nat.succ_le_succ bound, ?_, ?_, hfailOut, .cont hstep run⟩
              · apply PartialListRel.successSome index item tail newEff newFail
                  next effect
                · exact ⟨hi, hu, hc, ha⟩
                · exact he
                · exact hnext
                · exact rel
              · simp only [outEffects, List.append_assoc] at heffOut
                simpa only [List.append_assoc, List.cons_append, List.nil_append]
                  using heffOut

private theorem partial_step_failure (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool)
    (item : request.Item) (index next : Std.Usize)
    (effects : alloc.vec.Vec server.Effect)
    (failed : alloc.vec.Vec (Std.Usize × server.Status))
    (st : server.Status)
    (hcond : index < alloc.vec.Vec.len plan.items)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
      plan.items index = .ok item)
    (hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (hroomFail : failed.val.length + 1 < UScalarTy.Usize.size)
    (hfail : PartialItemFailure caller rules errors domain key universal item st) :
    server.partial_batch_outcome_loop.body method plan caller rules errors
      domain key universal effects failed index =
      .ok (.cont (effects,
        ⟨failed.val ++ [(index, st)], by simpa using hroomFail⟩, next)) := by
  have hpush := alloc.vec.Vec.push_of_lt failed (index, st) hroomFail
  rcases hfail with ⟨hi, hst⟩ | ⟨hi, hu, hbranch⟩ | ⟨hi, hu, hcred, hst⟩
  · subst st
    have hstInv := invalid_argument_exact domain
    simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hstInv,
      hpush, hnext]
  · rcases hbranch with ⟨huniv, hst⟩ | ⟨huniv, hst⟩
    · subst st
      have hstInv := invalid_argument_exact domain
      simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
        huniv, hstInv, hpush, hnext]
    · simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
        huniv, hst, hpush, hnext]
  · rcases hcred with hct | ⟨hcf, haf⟩
    · simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
        hct, hst, hpush, hnext]
    · simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu,
        hcf, haf, hst, hpush, hnext]

private theorem partial_step_success (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool)
    (item : request.Item) (index next : Std.Usize)
    (effects : alloc.vec.Vec server.Effect)
    (failed : alloc.vec.Vec (Std.Usize × server.Status))
    (hcond : index < alloc.vec.Vec.len plan.items)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
      plan.items index = .ok item)
    (hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (hroomEff : effects.val.length + 1 < UScalarTy.Usize.size)
    (hsucc : PartialItemSuccess caller rules errors item) :
    (itemEffectSpec method item = none ∧
      server.partial_batch_outcome_loop.body method plan caller rules errors
        domain key universal effects failed index =
        .ok (.cont (effects, failed, next))) ∨
    (∃ (effect : server.Effect) (outEff : alloc.vec.Vec server.Effect),
      itemEffectSpec method item = some effect ∧
      outEff.val = effects.val ++ [effect] ∧
      server.partial_batch_outcome_loop.body method plan caller rules errors
        domain key universal effects failed index =
        .ok (.cont (outEff, failed, next))) := by
  rcases hsucc with ⟨hi, hu, hc, ha⟩
  have heffeq := item_effect_exact method item
  cases he : itemEffectSpec method item with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu, hc, ha,
      heffeq, he, hnext]
  | some effect =>
    right
    let outEff : alloc.vec.Vec server.Effect :=
      ⟨effects.val ++ [effect], by simpa using hroomEff⟩
    have hpush := alloc.vec.Vec.push_of_lt effects effect hroomEff
    refine ⟨effect, outEff, rfl, ?_, ?_⟩
    · show outEff.val = effects.val ++ [effect]
      rfl
    · simp [server.partial_batch_outcome_loop.body, hcond, hidx, hi, hu, hc, ha,
        heffeq, he, hpush, hnext, outEff]

private theorem partial_loop_runs_rel (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool)
    (hden : ∀ it ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain it key = .ok st) :
    ∀ (rest : List request.Item) (index : Std.Usize)
      (effects : alloc.vec.Vec server.Effect)
      (failed : alloc.vec.Vec (Std.Usize × server.Status))
      (n : Nat)
      (out : alloc.vec.Vec request.Item × alloc.vec.Vec server.Effect ×
        alloc.vec.Vec (Std.Usize × server.Status)),
      index.val + rest.length = plan.items.val.length →
      plan.items.val.drop index.val = rest →
      effects.val.length ≤ index.val →
      failed.val.length ≤ index.val →
      Runs (fun state : alloc.vec.Vec server.Effect ×
            alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize =>
          server.partial_batch_outcome_loop.body method plan caller rules
            errors domain key universal state.1 state.2.1 state.2.2)
        (effects, failed, index) n (.ok out) →
      ∃ (newEff : List server.Effect)
        (newFail : List (Std.Usize × server.Status))
        (outEff : alloc.vec.Vec server.Effect)
        (outFail : alloc.vec.Vec (Std.Usize × server.Status)),
        out = (plan.items, outEff, outFail) ∧
        PartialListRel method plan caller rules errors domain key universal
          index rest newEff newFail ∧
        outEff.val = effects.val ++ newEff ∧
        outFail.val = failed.val ++ newFail := by
  intro rest
  induction rest with
  | nil =>
    intro index effects failed n out hfit hdrop heff hfail hrun
    have hnot : ¬ index < alloc.vec.Vec.len plan.items := by
      show ¬ index.val < plan.items.val.length
      simp at hfit
      omega
    have hbody : server.partial_batch_outcome_loop.body method plan caller
        rules errors domain key universal effects failed index =
        .ok (.done (plan.items, effects, failed)) := by
      simp [server.partial_batch_outcome_loop.body, hnot]
    have hres := runs_done_inv hbody hrun
    have hout : out = (plan.items, effects, failed) := by injection hres
    rw [hout]
    exact ⟨[], [], effects, failed, rfl, .nil index, by simp, by simp⟩
  | cons item tail ih =>
    intro index effects failed n out hfit hdrop heff hfail hrun
    have hlt : index.val < plan.items.val.length := by simp at hfit; omega
    have hcond : index < alloc.vec.Vec.len plan.items := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : plan.items.val[index.val] = item := hhead.1
    have htailDrop : plan.items.val.drop (index.val + 1) = tail := hhead.2
    have hitemMem : item ∈ plan.items.val := by
      rw [← hget]
      exact List.getElem_mem hlt
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
        plan.items index = .ok item := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    have hboundNext : index.val + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    let next : Std.Usize := ⟨index.val + 1, hboundNext⟩
    have hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt index _ hboundNext
    have hfitNext : next.val + tail.length = plan.items.val.length := by
      show index.val + 1 + tail.length = plan.items.val.length
      simp at hfit; omega
    have hdropNext : plan.items.val.drop next.val = tail := by
      show plan.items.val.drop (index.val + 1) = tail
      exact htailDrop
    have hroomFail : failed.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    have hroomEff : effects.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    have heffNext0 : effects.val.length ≤ next.val := by
      show effects.val.length ≤ index.val + 1; omega
    have hfailNext0 : failed.val.length ≤ next.val := by
      show failed.val.length ≤ index.val + 1; omega
    rcases partial_item_dichotomy caller rules errors domain key universal item
      (hden item hitemMem) with hsucc | ⟨st, hfailItem⟩
    · rcases partial_step_success method plan caller rules errors domain key
          universal item index next effects failed hcond hidx hnext hroomEff hsucc
        with ⟨he, hbody⟩ | ⟨effect, outEffects, he, houtVal, hbody⟩
      · obtain ⟨n', _, runTail⟩ := runs_cont_inv hbody hrun
        obtain ⟨newEff, newFail, outEff, outFail, hout, rel, heffOut,
          hfailOut⟩ :=
          ih next effects failed n' out hfitNext hdropNext heffNext0 hfailNext0
            runTail
        exact ⟨newEff, newFail, outEff, outFail, hout,
          .successNone index item tail newEff newFail next hsucc he hnext rel,
          heffOut, hfailOut⟩
      · have heffNext : outEffects.val.length ≤ next.val := by
          have hval : outEffects.val = effects.val ++ [effect] := houtVal
          have hlen : outEffects.val.length = effects.val.length + 1 := by
            rw [hval]; simp
          show outEffects.val.length ≤ index.val + 1
          omega
        obtain ⟨n', _, runTail⟩ := runs_cont_inv hbody hrun
        obtain ⟨newEff, newFail, outEff, outFail, hout, rel, heffOut,
          hfailOut⟩ :=
          ih next outEffects failed n' out hfitNext hdropNext heffNext hfailNext0
            runTail
        refine ⟨effect :: newEff, newFail, outEff, outFail, hout, ?_,
          ?_, hfailOut⟩
        · apply PartialListRel.successSome index item tail newEff newFail next
            effect
          · exact hsucc
          · exact he
          · exact hnext
          · exact rel
        · rw [heffOut, houtVal]
          simp [List.append_assoc]
    · have hbody := partial_step_failure method plan caller rules errors domain
        key universal item index next effects failed st hcond hidx hnext hroomFail
        hfailItem
      let outFailed : alloc.vec.Vec (Std.Usize × server.Status) :=
        ⟨failed.val ++ [(index, st)], by simpa using hroomFail⟩
      have hbody' : server.partial_batch_outcome_loop.body method plan caller
          rules errors domain key universal effects failed index =
          .ok (.cont (effects, outFailed, next)) := hbody
      have hfailNext : outFailed.val.length ≤ next.val := by
        simp only [outFailed, next, List.length_append, List.length_cons,
          List.length_nil]
        omega
      obtain ⟨n', _, runTail⟩ := runs_cont_inv hbody' hrun
      obtain ⟨newEff, newFail, outEff, outFail, hout, rel, heffOut,
        hfailOut⟩ :=
        ih next effects outFailed n' out hfitNext hdropNext heffNext0 hfailNext
          runTail
      refine ⟨newEff, (index, st) :: newFail, outEff, outFail, hout, ?_,
        heffOut, ?_⟩
      · apply PartialListRel.failure index item tail newEff newFail next st
        · exact hfailItem
        · exact hnext
        · exact rel
      · rw [hfailOut]
        simp only [outFailed, List.append_assoc, List.cons_append,
          List.nil_append]

private theorem partial_list_rel_runs (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool) :
    ∀ {index : Std.Usize} {rest : List request.Item}
      {newEff : List server.Effect}
      {newFail : List (Std.Usize × server.Status)},
      PartialListRel method plan caller rules errors domain key universal
        index rest newEff newFail →
      ∀ (effects : alloc.vec.Vec server.Effect)
        (failed : alloc.vec.Vec (Std.Usize × server.Status))
        (outEff : alloc.vec.Vec server.Effect)
        (outFail : alloc.vec.Vec (Std.Usize × server.Status)),
        outEff.val = effects.val ++ newEff →
        outFail.val = failed.val ++ newFail →
        index.val + rest.length = plan.items.val.length →
        plan.items.val.drop index.val = rest →
        effects.val.length ≤ index.val →
        failed.val.length ≤ index.val →
        ∃ n, n ≤ rest.length + 1 ∧
          Runs (fun state : alloc.vec.Vec server.Effect ×
                alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize =>
              server.partial_batch_outcome_loop.body method plan caller rules
                errors domain key universal state.1 state.2.1 state.2.2)
            (effects, failed, index) n
            (.ok (plan.items, outEff, outFail)) := by
  intro index rest newEff newFail rel
  induction rel with
  | nil index =>
    intro effects failed outEff outFail heff hfail hfit hdrop heffLen hfailLen
    have hnot : ¬ index < alloc.vec.Vec.len plan.items := by
      show ¬ index.val < plan.items.val.length
      simp at hfit
      omega
    have houtEff : outEff = effects := by
      apply Slice.val_inj
      rw [heff]
      simp
    have houtFail : outFail = failed := by
      apply Slice.val_inj
      rw [hfail]
      simp
    rw [houtEff, houtFail]
    refine ⟨1, Nat.le_refl _, .done ?_⟩
    simp [server.partial_batch_outcome_loop.body, hnot]
  | successNone index item rest effTail failTail next hsucc he hnext tailRel ih =>
    intro effects failed outEff outFail heffOut hfailOut hfit hdrop heffLen hfailLen
    have hlt : index.val < plan.items.val.length := by simp at hfit; omega
    have hcond : index < alloc.vec.Vec.len plan.items := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : plan.items.val[index.val] = item := hhead.1
    have htailDrop : plan.items.val.drop (index.val + 1) = rest := hhead.2
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
        plan.items index = .ok item := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    have hnextVal : next.val = index.val + 1 :=
      UScalar.add_eq_ok_iff.mp hnext
    have hfitNext : next.val + rest.length = plan.items.val.length := by
      rw [hnextVal]
      simp at hfit; omega
    have hdropNext : plan.items.val.drop next.val = rest := by
      rw [hnextVal]
      exact htailDrop
    have hroomEff : effects.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    have heffNext : effects.val.length ≤ next.val := by
      rw [hnextVal]; omega
    have hfailNext : failed.val.length ≤ next.val := by
      rw [hnextVal]; omega
    have hbody : server.partial_batch_outcome_loop.body method plan caller
        rules errors domain key universal effects failed index =
        .ok (.cont (effects, failed, next)) := by
      rcases partial_step_success method plan caller rules errors domain key
          universal item index next effects failed hcond hidx hnext hroomEff hsucc
        with ⟨he', hbody⟩ | ⟨effect, outEffects, he', _, hbody⟩
      · exact hbody
      · rw [he] at he'
        cases he'
    obtain ⟨n, bound, run⟩ :=
      ih effects failed outEff outFail heffOut hfailOut hfitNext hdropNext
        heffNext hfailNext
    refine ⟨n + 1, ?_, .cont hbody run⟩
    simp only [List.length_cons] at bound ⊢
    omega
  | successSome index item rest effTail failTail next effect hsucc he hnext tailRel ih =>
    intro effects failed outEff outFail heffOut hfailOut hfit hdrop heffLen hfailLen
    have hlt : index.val < plan.items.val.length := by simp at hfit; omega
    have hcond : index < alloc.vec.Vec.len plan.items := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : plan.items.val[index.val] = item := hhead.1
    have htailDrop : plan.items.val.drop (index.val + 1) = rest := hhead.2
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
        plan.items index = .ok item := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    have hnextVal : next.val = index.val + 1 :=
      UScalar.add_eq_ok_iff.mp hnext
    have hfitNext : next.val + rest.length = plan.items.val.length := by
      rw [hnextVal]
      simp at hfit; omega
    have hdropNext : plan.items.val.drop next.val = rest := by
      rw [hnextVal]
      exact htailDrop
    have hroomEff : effects.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    rcases partial_step_success method plan caller rules errors domain key
        universal item index next effects failed hcond hidx hnext hroomEff hsucc
      with ⟨he', _⟩ | ⟨effect', outEffects, he', houtVal, hbody⟩
    · rw [he] at he'; cases he'
    · rw [he] at he'
      injection he' with heq
      subst heq
      have houtEffTarget : outEff.val = outEffects.val ++ effTail := by
        rw [heffOut, houtVal]
        simp [List.append_assoc]
      have houtLen : outEffects.val.length = effects.val.length + 1 := by
        rw [houtVal]; simp
      have heffNext : outEffects.val.length ≤ next.val := by
        rw [hnextVal, houtLen]; omega
      have hfailNext : failed.val.length ≤ next.val := by
        rw [hnextVal]; omega
      obtain ⟨n, bound, run⟩ :=
        ih outEffects failed outEff outFail houtEffTarget hfailOut hfitNext hdropNext
          heffNext hfailNext
      refine ⟨n + 1, ?_, .cont hbody run⟩
      simp only [List.length_cons] at bound ⊢
      omega
  | failure index item rest effTail failTail next st hfail hnext tailRel ih =>
    intro effects failed outEff outFail heffOut hfailOut hfit hdrop heffLen hfailLen
    have hlt : index.val < plan.items.val.length := by simp at hfit; omega
    have hcond : index < alloc.vec.Vec.len plan.items := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : plan.items.val[index.val] = item := hhead.1
    have htailDrop : plan.items.val.drop (index.val + 1) = rest := hhead.2
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
        plan.items index = .ok item := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    have hnextVal : next.val = index.val + 1 :=
      UScalar.add_eq_ok_iff.mp hnext
    have hfitNext : next.val + rest.length = plan.items.val.length := by
      rw [hnextVal]
      simp at hfit; omega
    have hdropNext : plan.items.val.drop next.val = rest := by
      rw [hnextVal]
      exact htailDrop
    have hroomFail : failed.val.length + 1 < UScalarTy.Usize.size := by
      have := plan.items.bound; omega
    let failedPush : alloc.vec.Vec (Std.Usize × server.Status) :=
      ⟨failed.val ++ [(index, st)], by simpa using hroomFail⟩
    have hbody : server.partial_batch_outcome_loop.body method plan caller
        rules errors domain key universal effects failed index =
        .ok (.cont (effects, failedPush, next)) := by
      have hstep := partial_step_failure method plan caller rules errors domain
        key universal item index next effects failed st hcond hidx hnext hroomFail
        hfail
      exact hstep
    have htargetFail : outFail.val = failedPush.val ++ failTail := by
      rw [hfailOut]
      simp only [failedPush, List.append_assoc, List.cons_append,
        List.nil_append]
    have heffNext : effects.val.length ≤ next.val := by
      rw [hnextVal]; omega
    have hfailPushNext : failedPush.val.length ≤ next.val := by
      simp only [failedPush, List.length_append, List.length_cons,
        List.length_nil]
      rw [hnextVal]; omega
    obtain ⟨n, bound, run⟩ :=
      ih effects failedPush outEff outFail heffOut htargetFail hfitNext hdropNext
        heffNext hfailPushNext
    refine ⟨n + 1, ?_, .cont hbody run⟩
    simp only [List.length_cons] at bound ⊢
    omega

private theorem usize_eq_iff_val (a b : Std.Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => congrArg UScalar.val h, UScalar.val_inj⟩

def PartialOutcomeSpec (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text) (universal : Bool)
    (result : core.result.Result server.Outcome server.Status) : Prop :=
  match result with
  | .Ok outcome =>
      (plan.items.val = [] ∨
        ∃ item ∈ plan.items.val,
          ¬ ∃ st, PartialItemFailure caller rules errors domain key universal item st) ∧
      ∃ (newEff : List server.Effect)
        (newFail : List (Std.Usize × server.Status)),
        outcome.effects.val = newEff ∧
        outcome.failed_requests.val = newFail ∧
        PartialListRel method plan caller rules errors domain key universal
          (⟨0, by decide⟩ : Std.Usize) plan.items.val newEff newFail
  | .Err st =>
      AbortedFields domain st ∧
        plan.items.val ≠ [] ∧
        ∀ item ∈ plan.items.val,
          ∃ s, PartialItemFailure caller rules errors domain key universal item s

theorem partial_batch_outcome_exact (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (universal : Bool)
    (hden : ∀ item ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain item key = .ok st)
    (huniv : server.universal_parent_ok method plan rules errors = .ok universal) :
    ∀ result : core.result.Result server.Outcome server.Status,
      server.partial_batch_outcome method plan caller rules errors domain key =
          .ok result ↔
        PartialOutcomeSpec method plan caller rules errors domain key universal
          result := by
  obtain ⟨n, canEff, canFail, outEff, outFail, bound, rel, heffOut, hfailOut,
    run⟩ :=
    partial_loop_rel_runs method plan caller rules errors domain key universal hden
      plan.items.val (⟨0, by decide⟩ : Std.Usize)
      (alloc.vec.Vec.new server.Effect)
      (alloc.vec.Vec.new (Std.Usize × server.Status))
      (by simp) (by simp) (by simp) (by simp)
  have houtEffVal : outEff.val = canEff := by simpa using heffOut
  have houtFailVal : outFail.val = canFail := by simpa using hfailOut
  have steps : n ≤ LoopBound.steps
      (((alloc.vec.Vec.new server.Effect),
        (alloc.vec.Vec.new (Std.Usize × server.Status)),
        (⟨0, by decide⟩ : Std.Usize)) :
          alloc.vec.Vec server.Effect ×
            alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb := plan.items.bound
    omega
  have loopEq : server.partial_batch_outcome_loop method plan caller rules errors
      domain key (alloc.vec.Vec.new server.Effect)
      (alloc.vec.Vec.new (Std.Usize × server.Status)) universal
      (⟨0, by decide⟩ : Std.Usize) =
      .ok (plan.items, outEff, outFail) := by
    unfold server.partial_batch_outcome_loop loop
    exact run.iterate_eq steps
  let stAborted : server.Status :=
    ⟨.Aborted,
      (Str.ofBytes [79,112,101,114,97,116,105,111,110,32,97,98,111,114,116,101,100,46]).bytes,
      (Str.ofBytes [65,66,79,82,84,69,68]).bytes,
      domain, ServerFlow.emptyText, ServerFlow.emptyText⟩
  have hstAborted : server.Status.aborted domain = .ok stAborted := by
    simpa [stAborted] using aborted_eq_status domain
  have hcalcTrue (h : alloc.vec.Vec.is_empty plan.items = .ok true) :
      server.partial_batch_outcome method plan caller rules errors domain key =
        .ok (.Ok { effects := outEff, failed_requests := outFail }) := by
    simp [server.partial_batch_outcome, huniv, loopEq, h]
  have hcalcFalse (h : alloc.vec.Vec.is_empty plan.items = .ok false) :
      server.partial_batch_outcome method plan caller rules errors domain key =
        if alloc.vec.Vec.len outFail = alloc.vec.Vec.len plan.items then
          .ok (.Err stAborted)
        else
          .ok (.Ok { effects := outEff, failed_requests := outFail }) := by
    simp [server.partial_batch_outcome, huniv, loopEq, h, hstAborted]
  have hallFailIff : alloc.vec.Vec.len outFail = alloc.vec.Vec.len plan.items ↔
      ∀ item ∈ plan.items.val,
        ∃ s, PartialItemFailure caller rules errors domain key universal item s := by
    rw [usize_eq_iff_val]
    simp only [alloc.vec.Vec.len_val, houtFailVal]
    exact partial_list_rel_failed_len_eq_iff method plan caller rules errors
      domain key universal rel
  have hAbortedFields : AbortedFields domain stAborted := by
    simp [AbortedFields, FixedFields, stAborted, ServerFlow.emptyText]
  intro result
  constructor
  · intro hres
    obtain ⟨isEmptyB, hisEmpty⟩ :=
      AuthzProof.DescriptorHelpers.vec_is_empty_exists plan.items
    cases isEmptyB with
    | true =>
      have hnil : plan.items.val = [] := by
        have hlen := alloc.vec.Vec.is_empty_eq_ok_true_iff.mp hisEmpty
        have hlen0 : plan.items.val.length = 0 := by
          simpa [alloc.vec.Vec.len_val] using hlen
        exact List.length_eq_zero_iff.mp hlen0
      rw [hcalcTrue hisEmpty] at hres
      injection hres with hresInner
      rw [← hresInner]
      refine ⟨?_, canEff, canFail, houtEffVal, houtFailVal, rel⟩
      exact Or.inl hnil
    | false =>
      rw [hcalcFalse hisEmpty] at hres
      by_cases hlen : alloc.vec.Vec.len outFail = alloc.vec.Vec.len plan.items
      · simp only [hlen, ite_true] at hres
        injection hres with hresInner
        rw [← hresInner]
        have hpos := alloc.vec.Vec.is_empty_eq_ok_false_iff.mp hisEmpty
        simp only [alloc.vec.Vec.len_val] at hpos
        have hne : plan.items.val ≠ [] := List.length_pos_iff.mp hpos
        exact ⟨hAbortedFields, hne, hallFailIff.mp hlen⟩
      · simp only [hlen, ite_false] at hres
        injection hres with hresInner
        rw [← hresInner]
        refine ⟨?_, canEff, canFail, houtEffVal, houtFailVal, rel⟩
        right
        have hnotall : ¬ ∀ item ∈ plan.items.val,
            ∃ s, PartialItemFailure caller rules errors domain key universal item s :=
          fun hall => hlen (hallFailIff.mpr hall)
        by_cases hsome : ∃ item ∈ plan.items.val,
            ¬ ∃ s, PartialItemFailure caller rules errors domain key universal item s
        · exact hsome
        · refine False.elim (hnotall ?_)
          intro item hitem
          by_cases hfail : ∃ s,
              PartialItemFailure caller rules errors domain key universal item s
          · exact hfail
          · exact False.elim (hsome ⟨item, hitem, hfail⟩)
  · intro hspec
    cases result with
    | Err st =>
      rcases hspec with ⟨hfields, hne, hall⟩
      have hst : server.Status.aborted domain = .ok st :=
        (aborted_iff_fields domain st).mpr hfields
      have hstEq : st = stAborted := by
        injection hst.symm.trans hstAborted
      have hpos : 0 < plan.items.len.val := by
        simp only [alloc.vec.Vec.len_val]
        exact List.length_pos_iff.mpr hne
      have hfalse : alloc.vec.Vec.is_empty plan.items = .ok false :=
        alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr hpos
      have hlen : alloc.vec.Vec.len outFail = alloc.vec.Vec.len plan.items :=
        hallFailIff.mpr hall
      rw [hcalcFalse hfalse]
      simp only [hlen, ite_true]
      rw [hstEq]
    | Ok outcome =>
      cases outcome with
      | mk outE outF =>
        rcases hspec with ⟨hcond, newEff, newFail, houtEff, houtFail, specRel⟩
        have hEffTarget : outE.val =
            (alloc.vec.Vec.new server.Effect).val ++ newEff := by
          rw [houtEff]; simp
        have hFailTarget : outF.val =
            (alloc.vec.Vec.new (Std.Usize × server.Status)).val ++ newFail := by
          rw [houtFail]; simp
        obtain ⟨ns, bounds, runSpec⟩ :=
          partial_list_rel_runs method plan caller rules errors domain key universal
            specRel (alloc.vec.Vec.new server.Effect)
            (alloc.vec.Vec.new (Std.Usize × server.Status)) outE outF
            hEffTarget hFailTarget (by simp) (by simp) (by simp) (by simp)
        have stepsSpec : ns ≤ LoopBound.steps
            (((alloc.vec.Vec.new server.Effect),
              (alloc.vec.Vec.new (Std.Usize × server.Status)),
              (⟨0, by decide⟩ : Std.Usize)) :
                alloc.vec.Vec server.Effect ×
                  alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize) := by
          show ns ≤ UScalarTy.Usize.size - 0
          have hb := plan.items.bound
          omega
        have loopEqSpec : server.partial_batch_outcome_loop method plan caller rules
            errors domain key (alloc.vec.Vec.new server.Effect)
            (alloc.vec.Vec.new (Std.Usize × server.Status)) universal
            (⟨0, by decide⟩ : Std.Usize) =
            .ok (plan.items, outE, outF) := by
          unfold server.partial_batch_outcome_loop loop
          exact runSpec.iterate_eq stepsSpec
        by_cases hnilt : plan.items.val = []
        · have hpos0 : plan.items.len.val = 0 := by
            simp [alloc.vec.Vec.len_val, hnilt]
          have htrue : alloc.vec.Vec.is_empty plan.items = .ok true :=
            alloc.vec.Vec.is_empty_eq_ok_true_iff.mpr hpos0
          have hfinal : server.partial_batch_outcome method plan caller rules errors
              domain key = .ok (.Ok { effects := outE, failed_requests := outF }) := by
            simp [server.partial_batch_outcome, huniv, loopEqSpec, htrue]
          simpa using hfinal
        · have hpos : 0 < plan.items.len.val := by
            simp only [alloc.vec.Vec.len_val]
            exact List.length_pos_iff.mpr hnilt
          have hfalse : alloc.vec.Vec.is_empty plan.items = .ok false :=
            alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr hpos
          have hnotall : ¬ ∀ item ∈ plan.items.val,
              ∃ s, PartialItemFailure caller rules errors domain key universal item s := by
            intro hall
            rcases hcond with hnil | ⟨item, hitem, hnotfail⟩
            · exact hnilt hnil
            · exact hnotfail (hall item hitem)
          have hlenIff : alloc.vec.Vec.len outF = alloc.vec.Vec.len plan.items ↔
              ∀ item ∈ plan.items.val,
                ∃ s, PartialItemFailure caller rules errors domain key universal
                  item s := by
            rw [usize_eq_iff_val]
            simp only [alloc.vec.Vec.len_val]
            rw [houtFail]
            exact partial_list_rel_failed_len_eq_iff method plan caller rules errors
              domain key universal specRel
          have hneLen : ¬ alloc.vec.Vec.len outF =
              alloc.vec.Vec.len plan.items :=
            fun heq => hnotall (hlenIff.mp heq)
          have hfinal : server.partial_batch_outcome method plan caller rules errors
              domain key = .ok (.Ok { effects := outE, failed_requests := outF }) := by
            simp [server.partial_batch_outcome, huniv, loopEqSpec, hfalse, hneLen]
          simpa using hfinal

-- Atomic batch effects: item pass predicate and exact loop characterization.

def AtomicItemPass (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (item : request.Item) : Prop :=
  item.invalid = false ∧
    server.item_allowed_static item rules errors = .ok true

def AtomicLoopSpec (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) :
    List request.Item → alloc.vec.Vec server.Effect →
      core.result.Result (alloc.vec.Vec server.Effect) server.Status → Prop
  | rest, effects, .Ok out =>
      (∀ item ∈ rest, AtomicItemPass rules errors item) ∧
      out.val = effects.val ++
        List.filterMap (fun item => itemEffectSpec method item) rest
  | rest, effects, .Err st =>
      ∃ before item after,
        rest = before ++ item :: after ∧
        (∀ d ∈ before, AtomicItemPass rules errors d) ∧
        ((item.invalid = true ∧ InvalidArgumentFields domain st) ∨
          (item.invalid = false ∧
            server.item_allowed_static item rules errors = .ok false ∧
            BatchDenialFields domain plan key st))

def AtomicResultSpec (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text)
    (result : core.result.Result (alloc.vec.Vec server.Effect) server.Status) :
    Prop :=
  AtomicLoopSpec method plan rules errors domain key plan.items.val
    (alloc.vec.Vec.new server.Effect) result

private theorem atomic_loop_runs_spec (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hbatchCap : BatchDenialCap plan key) :
    ∀ (rest : List request.Item) (effects : alloc.vec.Vec server.Effect)
      (n : Nat)
      (answer : core.result.Result (alloc.vec.Vec server.Effect) server.Status),
      effects.val.length + rest.length ≤ plan.items.val.length →
      Runs (fun state : core.slice.iter.Iter request.Item ×
            alloc.vec.Vec server.Effect =>
          server.atomic_batch_effects_loop.body method plan.operation plan.items
            plan.parent plan.partial plan.allow_missing plan.validate_only
            plan.invalid rules errors domain key state.1 state.2)
        (⟨rest⟩, effects) n (.ok answer) →
      AtomicLoopSpec method plan rules errors domain key rest effects answer := by
  intro rest
  induction rest with
  | nil =>
    intro effects n answer hbound hrun
    have hbody : server.atomic_batch_effects_loop.body method plan.operation
        plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
        plan.invalid rules errors domain key ⟨[]⟩ effects =
        .ok (.done (.Ok effects)) := by
      simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_nil]
    have hres := runs_done_inv hbody hrun
    have hanswer : answer = .Ok effects := by injection hres
    rw [hanswer]
    simp [AtomicLoopSpec]
  | cons item rest ih =>
    intro effects n answer hbound hrun
    obtain ⟨allowedB, hAllowed, hAllowedIff⟩ :=
      item_allowed_static_exact item rules errors
    have heff := item_effect_exact method item
    have hboundTail : effects.val.length + rest.length ≤ plan.items.val.length := by
      simp at hbound
      omega
    have hroomEff : effects.val.length + 1 < UScalarTy.Usize.size := by
      simp at hbound
      have := plan.items.bound
      omega
    cases hi : item.invalid with
    | true =>
      have hstInv := invalid_argument_exact domain
      have hbody : server.atomic_batch_effects_loop.body method plan.operation
          plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
          plan.invalid rules errors domain key ⟨item :: rest⟩ effects =
          .ok (.done (.Err (invalidArgument domain))) := by
        simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
          hi, hstInv]
      have hres := runs_done_inv hbody hrun
      have hanswer : answer = .Err (invalidArgument domain) := by injection hres
      rw [hanswer]
      refine ⟨[], item, rest, rfl, by simp, Or.inl ⟨hi, ?_⟩⟩
      simpa [InvalidArgumentFields, FixedFields, invalidArgument,
        ServerFlow.emptyText] using
        (invalid_argument_iff_fields domain (invalidArgument domain)).mp hstInv
    | false =>
      cases allowedB with
      | false =>
        obtain ⟨stDen, resource, hstDen, _, _, _, _, _, _⟩ :=
          batch_denial_ok domain plan key hbatchCap
        have hbody : server.atomic_batch_effects_loop.body method plan.operation
            plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
            plan.invalid rules errors domain key ⟨item :: rest⟩ effects =
            .ok (.done (.Err stDen)) := by
          simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
            hi, hAllowed, hstDen]
        have hres := runs_done_inv hbody hrun
        have hanswer : answer = .Err stDen := by injection hres
        rw [hanswer]
        refine ⟨[], item, rest, rfl, by simp, Or.inr ⟨hi, hAllowed, ?_⟩⟩
        exact batch_denial_fields_of_eq domain plan key stDen hbatchCap hstDen
      | true =>
        cases he : itemEffectSpec method item with
        | none =>
          have hbody : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
              plan.invalid rules errors domain key ⟨item :: rest⟩ effects =
              .ok (.cont (⟨rest⟩, effects)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hi, hAllowed, heff, he]
          obtain ⟨n', _, runTail⟩ := runs_cont_inv hbody hrun
          have htail := ih effects n' answer hboundTail runTail
          have hpass : AtomicItemPass rules errors item := ⟨hi, hAllowed⟩
          cases answer with
          | Ok out =>
            simp only [AtomicLoopSpec] at htail ⊢
            refine ⟨?_, ?_⟩
            · intro x hx
              cases List.mem_cons.mp hx with
              | inl hxi => rw [hxi]; exact hpass
              | inr hxr => exact htail.1 x hxr
            · rw [htail.2]
              simp [he]
          | Err st =>
            simp only [AtomicLoopSpec] at htail ⊢
            rcases htail with ⟨before, check, after, heq, hbefore, hbranch⟩
            exact ⟨item :: before, check, after, by simp [heq],
              fun x hx => by
                cases List.mem_cons.mp hx with
                | inl hxi => rw [hxi]; exact hpass
                | inr hxr => exact hbefore x hxr,
              hbranch⟩
        | some effect =>
          let outEffects : alloc.vec.Vec server.Effect :=
            ⟨effects.val ++ [effect], by simpa using hroomEff⟩
          have hpush : alloc.vec.Vec.push effects effect = .ok outEffects :=
            alloc.vec.Vec.push_of_lt effects effect hroomEff
          have hbody : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
              plan.invalid rules errors domain key ⟨item :: rest⟩ effects =
              .ok (.cont (⟨rest⟩, outEffects)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hi, hAllowed, heff, he, hpush]
          obtain ⟨n', _, runTail⟩ := runs_cont_inv hbody hrun
          have hboundNext : outEffects.val.length + rest.length ≤
              plan.items.val.length := by
            simp only [outEffects, List.length_append, List.length_cons,
              List.length_nil]
            simp at hbound
            omega
          have htail := ih outEffects n' answer hboundNext runTail
          have hpass : AtomicItemPass rules errors item := ⟨hi, hAllowed⟩
          cases answer with
          | Ok out =>
            simp only [AtomicLoopSpec] at htail ⊢
            refine ⟨?_, ?_⟩
            · intro x hx
              cases List.mem_cons.mp hx with
              | inl hxi => rw [hxi]; exact hpass
              | inr hxr => exact htail.1 x hxr
            · rw [htail.2]
              have houtVal : outEffects.val = effects.val ++ [effect] := rfl
              rw [houtVal]
              simp [he, List.append_assoc]
          | Err st =>
            simp only [AtomicLoopSpec] at htail ⊢
            rcases htail with ⟨before, check, after, heq, hbefore, hbranch⟩
            exact ⟨item :: before, check, after, by simp [heq],
              fun x hx => by
                cases List.mem_cons.mp hx with
                | inl hxi => rw [hxi]; exact hpass
                | inr hxr => exact hbefore x hxr,
              hbranch⟩

private theorem atomic_loop_spec_runs (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text) :
    ∀ (rest : List request.Item) (effects : alloc.vec.Vec server.Effect)
      (answer : core.result.Result (alloc.vec.Vec server.Effect) server.Status),
      AtomicLoopSpec method plan rules errors domain key rest effects answer →
      effects.val.length + rest.length ≤ plan.items.val.length →
      ∃ n, n ≤ rest.length + 1 ∧
        Runs (fun state : core.slice.iter.Iter request.Item ×
              alloc.vec.Vec server.Effect =>
            server.atomic_batch_effects_loop.body method plan.operation plan.items
              plan.parent plan.partial plan.allow_missing plan.validate_only
              plan.invalid rules errors domain key state.1 state.2)
          (⟨rest⟩, effects) n (.ok answer) := by
  intro rest
  induction rest with
  | nil =>
    intro effects answer hspec hbound
    cases answer with
    | Ok out =>
      simp only [AtomicLoopSpec] at hspec
      have hval : out.val = effects.val := by simpa using hspec.2
      have hout : out = effects := Slice.val_inj hval
      subst hout
      refine ⟨1, Nat.le_refl _, .done ?_⟩
      simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_nil]
    | Err st =>
      simp only [AtomicLoopSpec] at hspec
      rcases hspec with ⟨before, item, after, heq, _⟩
      cases before <;> simp at heq
  | cons item rest ih =>
    intro effects answer hspec hbound
    have hboundTail : effects.val.length + rest.length ≤ plan.items.val.length := by
      simp at hbound
      omega
    cases answer with
    | Ok out =>
      simp only [AtomicLoopSpec] at hspec
      rcases hspec with ⟨hpass, hout⟩
      have hitemPass : AtomicItemPass rules errors item := hpass item List.mem_cons_self
      have htailPass : ∀ x ∈ rest, AtomicItemPass rules errors x :=
        fun x hx => hpass x (List.mem_cons_of_mem _ hx)
      rcases hitemPass with ⟨hi, hAllowed⟩
      have heff := item_effect_exact method item
      cases he : itemEffectSpec method item with
      | none =>
        have hbody : server.atomic_batch_effects_loop.body method plan.operation
            plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
            plan.invalid rules errors domain key ⟨item :: rest⟩ effects =
            .ok (.cont (⟨rest⟩, effects)) := by
          simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
            hi, hAllowed, heff, he]
        have htailOut : out.val = effects.val ++
            List.filterMap (fun item => itemEffectSpec method item) rest := by
          rw [hout]
          simp [he]
        obtain ⟨n, bound, run⟩ :=
          ih effects (.Ok out) ⟨htailPass, htailOut⟩ hboundTail
        refine ⟨n + 1, ?_, .cont hbody run⟩
        simp only [List.length_cons] at bound ⊢
        omega
      | some effect =>
        have hroom : effects.val.length + 1 < UScalarTy.Usize.size := by
          simp at hbound
          have := plan.items.bound
          omega
        let outEffects : alloc.vec.Vec server.Effect :=
          ⟨effects.val ++ [effect], by simpa using hroom⟩
        have hpush : alloc.vec.Vec.push effects effect = .ok outEffects :=
          alloc.vec.Vec.push_of_lt effects effect hroom
        have hbody : server.atomic_batch_effects_loop.body method plan.operation
            plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
            plan.invalid rules errors domain key ⟨item :: rest⟩ effects =
            .ok (.cont (⟨rest⟩, outEffects)) := by
          simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
            hi, hAllowed, heff, he, hpush]
        have htailOut : out.val = outEffects.val ++
            List.filterMap (fun item => itemEffectSpec method item) rest := by
          rw [hout]
          have houtVal : outEffects.val = effects.val ++ [effect] := rfl
          rw [houtVal]
          simp [he, List.append_assoc]
        have hboundNext : outEffects.val.length + rest.length ≤
            plan.items.val.length := by
          simp only [outEffects, List.length_append, List.length_cons,
            List.length_nil]
          simp at hbound
          omega
        obtain ⟨n, bound, run⟩ :=
          ih outEffects (.Ok out) ⟨htailPass, htailOut⟩ hboundNext
        refine ⟨n + 1, ?_, .cont hbody run⟩
        simp only [List.length_cons] at bound ⊢
        omega
    | Err st =>
      simp only [AtomicLoopSpec] at hspec
      rcases hspec with ⟨before, check, after, heq, hbefore, hbranch⟩
      cases before with
      | nil =>
        simp only [List.nil_append] at heq
        injection heq with hitem hrest
        subst check
        subst after
        rcases hbranch with ⟨hi, hfields⟩ | ⟨hi, hAllowedF, hfields⟩
        · have hst : server.Status.invalid_argument domain = .ok st :=
            (invalid_argument_iff_fields domain st).mpr hfields
          have hbody : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing
              plan.validate_only plan.invalid rules errors domain key
              ⟨item :: rest⟩ effects = .ok (.done (.Err st)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hi, hst]
          exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), .done hbody⟩
        · have hst : server.batch_denial domain plan key = .ok st := hfields.1
          have hbody : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing
              plan.validate_only plan.invalid rules errors domain key
              ⟨item :: rest⟩ effects = .ok (.done (.Err st)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hi, hAllowedF, hst]
          exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), .done hbody⟩
      | cons d ds =>
        simp only [List.cons_append] at heq
        injection heq with hitem hrest
        subst d
        subst rest
        have hdPass : AtomicItemPass rules errors item :=
          hbefore item List.mem_cons_self
        have hrestPass : ∀ x ∈ ds, AtomicItemPass rules errors x :=
          fun x hx => hbefore x (List.mem_cons_of_mem _ hx)
        rcases hdPass with ⟨hdi, hdA⟩
        have heff := item_effect_exact method item
        have hboundNextRest : effects.val.length + (ds ++ check :: after).length ≤
            plan.items.val.length := by
          simp only [List.length_cons, List.length_append] at hbound ⊢
          omega
        cases he : itemEffectSpec method item with
        | none =>
          have hbody : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing
              plan.validate_only plan.invalid rules errors domain key
              ⟨item :: (ds ++ check :: after)⟩ effects =
              .ok (.cont (⟨ds ++ check :: after⟩, effects)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hdi, hdA, heff, he]
          have htailSpec : AtomicLoopSpec method plan rules errors domain key
              (ds ++ check :: after) effects (.Err st) :=
            ⟨ds, check, after, rfl, hrestPass, hbranch⟩
          obtain ⟨n, bound, run⟩ :=
            ih effects (.Err st) htailSpec hboundNextRest
          refine ⟨n + 1, ?_, .cont hbody run⟩
          simp only [List.length_cons] at bound ⊢
          omega
        | some effect =>
          have hroom : effects.val.length + 1 < UScalarTy.Usize.size := by
            simp only [List.length_cons, List.length_append] at hbound
            have := plan.items.bound
            omega
          let outEffects : alloc.vec.Vec server.Effect :=
            ⟨effects.val ++ [effect], by simpa using hroom⟩
          have hpush : alloc.vec.Vec.push effects effect = .ok outEffects :=
            alloc.vec.Vec.push_of_lt effects effect hroom
          have hbody : server.atomic_batch_effects_loop.body method plan.operation
              plan.items plan.parent plan.partial plan.allow_missing
              plan.validate_only plan.invalid rules errors domain key
              ⟨item :: (ds ++ check :: after)⟩ effects =
              .ok (.cont (⟨ds ++ check :: after⟩, outEffects)) := by
            simp [server.atomic_batch_effects_loop.body, IteratorSliceIter.next_cons,
              hdi, hdA, heff, he, hpush]
          have htailSpec : AtomicLoopSpec method plan rules errors domain key
              (ds ++ check :: after) outEffects (.Err st) :=
            ⟨ds, check, after, rfl, hrestPass, hbranch⟩
          have hboundOut : outEffects.val.length + (ds ++ check :: after).length ≤
              plan.items.val.length := by
            simp only [outEffects, List.length_append, List.length_cons,
              List.length_nil] at hbound ⊢
            omega
          obtain ⟨n, bound, run⟩ :=
            ih outEffects (.Err st) htailSpec hboundOut
          refine ⟨n + 1, ?_, .cont hbody run⟩
          simp only [List.length_cons] at bound ⊢
          omega

theorem atomic_batch_effects_exact (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hbatchCap : BatchDenialCap plan key) :
    ∀ result : core.result.Result (alloc.vec.Vec server.Effect) server.Status,
      server.atomic_batch_effects method plan rules errors domain key =
          .ok result ↔
        AtomicResultSpec method plan rules errors domain key result := by
  have hspecOfRuns : ∀ result,
      server.atomic_batch_effects method plan rules errors domain key =
          .ok result →
        AtomicResultSpec method plan rules errors domain key result := by
    intro result hres
    have hloop : server.atomic_batch_effects_loop ⟨plan.items.val⟩ method
        plan.operation plan.items plan.parent plan.partial plan.allow_missing
        plan.validate_only plan.invalid rules errors domain key
        (alloc.vec.Vec.new server.Effect) = .ok result := by
      simpa [server.atomic_batch_effects, alloc.vec.Vec.deref_eq,
        core.slice.iter.iter_eq_ok, bind_ok] using hres
    have hiter := hloop
    simp only [server.atomic_batch_effects_loop, loop] at hiter
    have hne : Result.ok result ≠ .exhausted := by simp
    obtain ⟨n, _, run⟩ := iterate_sound hiter hne
    have hbound : (alloc.vec.Vec.new server.Effect).val.length +
        plan.items.val.length ≤ plan.items.val.length := by simp
    exact atomic_loop_runs_spec method plan rules errors domain key hbatchCap
      plan.items.val (alloc.vec.Vec.new server.Effect) n result hbound run
  intro result
  constructor
  · exact hspecOfRuns result
  · intro hspec
    have hbound : (alloc.vec.Vec.new server.Effect).val.length +
        plan.items.val.length ≤ plan.items.val.length := by simp
    obtain ⟨n, bound, run⟩ :=
      atomic_loop_spec_runs method plan rules errors domain key
        plan.items.val (alloc.vec.Vec.new server.Effect) result hspec hbound
    have steps : n ≤ LoopBound.steps
        ((⟨plan.items.val⟩ : core.slice.iter.Iter request.Item),
          (alloc.vec.Vec.new server.Effect)) := by
      show n ≤ plan.items.val.length + 1
      exact bound
    have hloop : server.atomic_batch_effects_loop ⟨plan.items.val⟩ method
        plan.operation plan.items plan.parent plan.partial plan.allow_missing
        plan.validate_only plan.invalid rules errors domain key
        (alloc.vec.Vec.new server.Effect) = .ok result := by
      unfold server.atomic_batch_effects_loop loop
      exact run.iterate_eq steps
    simp [server.atomic_batch_effects, alloc.vec.Vec.deref_eq,
      core.slice.iter.iter_eq_ok, bind_ok, hloop]

-- Top-level batch authorization branch predicates.

def PartialTrue (method : descriptor.Method) (plan : request.Plan) : Prop :=
  server.is_partial method plan = .ok true

def PartialFalse (method : descriptor.Method) (plan : request.Plan) : Prop :=
  server.is_partial method plan = .ok false

def PartialHandlerTrue (method : descriptor.Method) (handlers : server.Handlers) : Prop :=
  server.contains_rpc method handlers.partial_batches = .ok true

def PartialHandlerFalse (method : descriptor.Method) (handlers : server.Handlers) : Prop :=
  server.contains_rpc method handlers.partial_batches = .ok false

def UniversalTrue (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) : Prop :=
  server.universal_parent_ok method plan rules errors = .ok true

def UniversalFalse (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) : Prop :=
  server.universal_parent_ok method plan rules errors = .ok false

def GatePasses (method : descriptor.Method) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (plan : request.Plan) : Prop :=
  GatePassAll method caller rules errors plan.operation.val

def ScanRefusedSpec (items : Slice request.Item) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) : Prop :=
  ∃ item ∈ items.val,
    server.item_credential_denied item caller = .ok true ∨
      server.item_has_refusal item rules errors = .ok true

def ScanPendingSpec (items : Slice request.Item) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) : Prop :=
  ∃ item ∈ items.val,
    server.item_has_pending item rules errors = .ok true

def ScanUnboundSpec (items : Slice request.Item) : Prop :=
  ∃ item ∈ items.val, server.item_unbound item = .ok true

def AllAuthorizedStatic (items : Slice request.Item)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) : Prop :=
  ∀ item ∈ items.val,
    server.item_allowed_static item rules errors = .ok true

def HasInvalidItem (items : Slice request.Item) : Prop :=
  ∃ item ∈ items.val, item.invalid = true

def AtomicProceed (effects : alloc.vec.Vec server.Effect) : server.Proceed :=
  ⟨ServerFlow.vec0, .Complete ⟨effects, ServerFlow.vec0⟩⟩

def PartialProceed (outcome : server.Outcome) : server.Proceed :=
  ⟨ServerFlow.vec1 .PartialBatch, .Complete outcome⟩

theorem scan_refused_iff (items : Slice request.Item)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (refused pending unbound : Bool)
    (hscan : server.batch_scan_static items caller rules errors =
      .ok (refused, pending, unbound)) :
    refused = true ↔ ScanRefusedSpec items caller rules errors := by
  obtain ⟨bR, bP, bU, hscan0, hRi, hPi, hUi⟩ :=
    batch_scan_static_exact items caller rules errors
  have heq := hscan.symm.trans hscan0
  have htuple : (refused, pending, unbound) = (bR, bP, bU) := by injection heq
  injection htuple with hR htail
  injection htail with hP hU
  rw [hR]
  exact hRi

theorem scan_pending_iff (items : Slice request.Item)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (refused pending unbound : Bool)
    (hscan : server.batch_scan_static items caller rules errors =
      .ok (refused, pending, unbound)) :
    pending = true ↔ ScanPendingSpec items rules errors := by
  obtain ⟨bR, bP, bU, hscan0, hRi, hPi, hUi⟩ :=
    batch_scan_static_exact items caller rules errors
  have heq := hscan.symm.trans hscan0
  have htuple : (refused, pending, unbound) = (bR, bP, bU) := by injection heq
  injection htuple with hR htail
  injection htail with hP hU
  rw [hP]
  exact hPi

theorem scan_unbound_iff (items : Slice request.Item)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (refused pending unbound : Bool)
    (hscan : server.batch_scan_static items caller rules errors =
      .ok (refused, pending, unbound)) :
    unbound = true ↔ ScanUnboundSpec items := by
  obtain ⟨bR, bP, bU, hscan0, hRi, hPi, hUi⟩ :=
    batch_scan_static_exact items caller rules errors
  have heq := hscan.symm.trans hscan0
  have htuple : (refused, pending, unbound) = (bR, bP, bU) := by injection heq
  injection htuple with hR htail
  injection htail with hP hU
  rw [hU]
  exact hUi

theorem batch_all_authorized_iff (items : Slice request.Item)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (b : Bool)
    (h : server.batch_all_authorized items rules errors = .ok b) :
    b = true ↔ AllAuthorizedStatic items rules errors := by
  obtain ⟨b0, hb0, hbi⟩ := batch_all_authorized_exact items rules errors
  have heq := h.symm.trans hb0
  injection heq with hb
  rw [hb]
  exact hbi

def AtomicResultOkSpec (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (effects : alloc.vec.Vec server.Effect) : Prop :=
  AtomicResultSpec method plan rules errors domain key (.Ok effects)

def AtomicResultErrSpec (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (st : server.Status) : Prop :=
  AtomicResultSpec method plan rules errors domain key (.Err st)

def LoopSuccessSpec (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (p : server.Proceed) : Prop :=
  ¬ HasInvalidItem plan.items ∧
    ∃ effects, AtomicResultOkSpec method plan rules errors domain key effects ∧
      p = AtomicProceed effects

def LoopRefusalSpec (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (st : server.Status) : Prop :=
  (HasInvalidItem plan.items ∧
      AllAuthorizedStatic plan.items rules errors ∧ InvalidArgumentFields domain st) ∨
    (HasInvalidItem plan.items ∧ ¬ AllAuthorizedStatic plan.items rules errors ∧
      BatchDenialFields domain plan key st) ∨
    (¬ HasInvalidItem plan.items ∧
      AtomicResultErrSpec method plan rules errors domain key st)

private theorem plan_reconstruct_false (plan : request.Plan)
    (h : plan.invalid = false) :
    ({ operation := plan.operation, items := plan.items,
       parent := plan.parent, «partial» := plan.partial,
       allow_missing := plan.allow_missing, validate_only := plan.validate_only,
       invalid := false } : request.Plan) = plan := by
  cases plan with
  | mk operation items parent part allow_missing validate_only invalid =>
    simp at h
    subst invalid
    simp

theorem authorize_batch_loop1_exact (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hbatchCap : BatchDenialCap plan key)
    (hinv : plan.invalid = false) :
    ∀ answer : core.result.Result server.Proceed server.Status,
      server.authorize_batch_loop1 ⟨plan.items.val⟩ method plan.operation
          plan.items plan.parent plan.partial plan.allow_missing
          plan.validate_only false rules errors domain key = .ok answer ↔
        match answer with
        | .Ok p => LoopSuccessSpec method plan rules errors domain key p
        | .Err st => LoopRefusalSpec method plan rules errors domain key st := by
  intro answer
  constructor
  · intro hloop
    by_cases hsome : HasInvalidItem plan.items
    · obtain ⟨b, hb, hbi⟩ :=
        batch_all_authorized_exact plan.items rules errors
      cases b with
      | true =>
        have hall : AllAuthorizedStatic plan.items rules errors :=
          (batch_all_authorized_iff plan.items rules errors true hb).mp rfl
        let stInv : server.Status := invalidArgument domain
        have hstInv : server.Status.invalid_argument domain = .ok stInv :=
          invalid_argument_exact domain
        have hfields : InvalidArgumentFields domain stInv :=
          (invalid_argument_iff_fields domain stInv).mp hstInv
        have hloopEq := authorize_batch_loop1_invalid_true method plan.operation
          plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
          false rules errors domain key stInv hb hstInv hsome
        have hanswer : answer = .Err stInv := by
          injection hloop.symm.trans hloopEq
        rw [hanswer]
        exact Or.inl ⟨hsome, hall, hfields⟩
      | false =>
        have hna : ¬ AllAuthorizedStatic plan.items rules errors := by
          intro hall
          have hbT := (batch_all_authorized_iff plan.items rules errors false hb).mpr hall
          cases hbT
        obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
          batch_denial_ok domain plan key hbatchCap
        have hstRec : server.batch_denial domain
            { operation := plan.operation, items := plan.items,
              parent := plan.parent, «partial» := plan.partial,
              allow_missing := plan.allow_missing, validate_only := plan.validate_only,
              invalid := false } key = .ok stB := by
          rw [plan_reconstruct_false plan hinv]
          exact hstB
        have hloopEq := authorize_batch_loop1_invalid_false method plan.operation
          plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
          false rules errors domain key stB hb hstRec hsome
        have hanswer : answer = .Err stB := by
          injection hloop.symm.trans hloopEq
        rw [hanswer]
        refine Or.inr (Or.inl ⟨hsome, hna, ?_⟩)
        exact batch_denial_fields_of_eq domain plan key stB hbatchCap hstB
    · have hno : ∀ item ∈ plan.items.val, item.invalid = false := by
        intro item hit
        cases hi : item.invalid with
        | false => rfl
        | true => exact False.elim (hsome ⟨item, hit, hi⟩)
      obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
        batch_denial_ok domain plan key hbatchCap
      obtain ⟨atomicRes, hout⟩ :=
        atomic_batch_effects_total method plan rules errors domain key
          ⟨stB, hstB⟩
      have houtRec : server.atomic_batch_effects method
          { operation := plan.operation, items := plan.items,
            parent := plan.parent, «partial» := plan.partial,
            allow_missing := plan.allow_missing, validate_only := plan.validate_only,
            invalid := false } rules errors domain key = .ok atomicRes := by
        rw [plan_reconstruct_false plan hinv]
        exact hout
      have hloopEq := authorize_batch_loop1_no_invalid method plan.operation
        plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
        false rules errors domain key atomicRes houtRec hno
      have hanswer : answer = batchLoopBaseResult atomicRes := by
        injection hloop.symm.trans hloopEq
      have hspecAtomic :=
        (atomic_batch_effects_exact method plan rules errors domain key hbatchCap
          atomicRes).mp hout
      rw [hanswer]
      cases atomicRes with
      | Ok effects =>
        simp only [batchLoopBaseResult]
        refine ⟨hsome, effects, hspecAtomic, ?_⟩
        simp [AtomicProceed, new_vec0]
      | Err st =>
        simp only [batchLoopBaseResult]
        exact Or.inr (Or.inr ⟨hsome, hspecAtomic⟩)
  · intro hspec
    cases answer with
    | Ok p =>
      simp only at hspec
      rcases hspec with ⟨hno, effects, hspecAtomic, rfl⟩
      have hout :=
        (atomic_batch_effects_exact method plan rules errors domain key hbatchCap
          (.Ok effects)).mpr hspecAtomic
      have houtRec : server.atomic_batch_effects method
          { operation := plan.operation, items := plan.items,
            parent := plan.parent, «partial» := plan.partial,
            allow_missing := plan.allow_missing, validate_only := plan.validate_only,
            invalid := false } rules errors domain key = .ok (.Ok effects) := by
        rw [plan_reconstruct_false plan hinv]
        exact hout
      have hno' : ∀ item ∈ plan.items.val, item.invalid = false := by
        intro item hit
        cases hi : item.invalid with
        | false => rfl
        | true => exact False.elim (hno ⟨item, hit, hi⟩)
      have hloop := authorize_batch_loop1_no_invalid method plan.operation
        plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
        false rules errors domain key (.Ok effects) houtRec hno'
      simpa [batchLoopBaseResult, AtomicProceed, new_vec0] using hloop
    | Err st =>
      simp only at hspec
      rcases hspec with ⟨hsome, hall, hfields⟩ | ⟨hsome, hna, hfields⟩ |
        ⟨hno, hspecAtomic⟩
      · obtain ⟨b, hb, hbi⟩ :=
          batch_all_authorized_exact plan.items rules errors
        have hbt : b = true :=
          (batch_all_authorized_iff plan.items rules errors b hb).mpr hall
        have hauth : server.batch_all_authorized plan.items rules errors = .ok true := by
          rw [hb, hbt]
        have hstEq : server.Status.invalid_argument domain = .ok st :=
          (invalid_argument_iff_fields domain st).mpr hfields
        have hloop := authorize_batch_loop1_invalid_true method plan.operation
          plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
          false rules errors domain key st hauth hstEq hsome
        exact hloop
      · obtain ⟨b, hb, hbi⟩ :=
          batch_all_authorized_exact plan.items rules errors
        have hbf : b = false := by
          cases b with
          | false => rfl
          | true =>
            exact False.elim (hna ((batch_all_authorized_iff plan.items rules errors
              true hb).mp rfl))
        have hauth : server.batch_all_authorized plan.items rules errors = .ok false := by
          rw [hb, hbf]
        have hstRec : server.batch_denial domain
            { operation := plan.operation, items := plan.items,
              parent := plan.parent, «partial» := plan.partial,
              allow_missing := plan.allow_missing, validate_only := plan.validate_only,
              invalid := false } key = .ok st := by
          rw [plan_reconstruct_false plan hinv]
          exact hfields.1
        have hloop := authorize_batch_loop1_invalid_false method plan.operation
          plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
          false rules errors domain key st hauth hstRec hsome
        exact hloop
      · have hout :=
          (atomic_batch_effects_exact method plan rules errors domain key hbatchCap
            (.Err st)).mpr hspecAtomic
        have houtRec : server.atomic_batch_effects method
            { operation := plan.operation, items := plan.items,
              parent := plan.parent, «partial» := plan.partial,
              allow_missing := plan.allow_missing, validate_only := plan.validate_only,
              invalid := false } rules errors domain key = .ok (.Err st) := by
          rw [plan_reconstruct_false plan hinv]
          exact hout
        have hno' : ∀ item ∈ plan.items.val, item.invalid = false := by
          intro item hit
          cases hi : item.invalid with
          | false => rfl
          | true => exact False.elim (hno ⟨item, hit, hi⟩)
        have hloop := authorize_batch_loop1_no_invalid method plan.operation
          plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
          false rules errors domain key (.Err st) houtRec hno'
        simpa [batchLoopBaseResult] using hloop

def BatchSuccessSpec (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain key : name.Text) (p : server.Proceed) : Prop :=
  (PartialTrue method plan ∧ GatePasses method caller rules errors plan ∧
    PartialHandlerTrue method handlers ∧ plan.items.val ≠ [] ∧
    ∃ (universal : Bool) (outcome : server.Outcome),
      server.universal_parent_ok method plan rules errors = .ok universal ∧
      PartialOutcomeSpec method plan caller rules errors domain key universal
        (.Ok outcome) ∧
      p = PartialProceed outcome) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val ≠ [] ∧
    ¬ ScanRefusedSpec plan.items caller rules errors ∧
    ¬ ScanPendingSpec plan.items rules errors ∧
    ¬ ScanUnboundSpec plan.items ∧
    plan.invalid = false ∧
    LoopSuccessSpec method plan rules errors domain key p)

def BatchRefusalSpec (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain key : name.Text) (st : server.Status) : Prop :=
  GateRefusalOn method caller rules errors domain plan key plan.operation.val st ∨
  (PartialTrue method plan ∧ GatePasses method caller rules errors plan ∧
    PartialHandlerFalse method handlers ∧ BatchDenialFields domain plan key st) ∨
  (PartialTrue method plan ∧ GatePasses method caller rules errors plan ∧
    PartialHandlerTrue method handlers ∧ plan.items.val = [] ∧
    UniversalTrue method plan rules errors ∧ InvalidArgumentFields domain st) ∨
  (PartialTrue method plan ∧ GatePasses method caller rules errors plan ∧
    PartialHandlerTrue method handlers ∧ plan.items.val = [] ∧
    UniversalFalse method plan rules errors ∧ BatchDenialFields domain plan key st) ∨
  (PartialTrue method plan ∧ GatePasses method caller rules errors plan ∧
    PartialHandlerTrue method handlers ∧ plan.items.val ≠ [] ∧
    ∃ universal : Bool,
      server.universal_parent_ok method plan rules errors = .ok universal ∧
      PartialOutcomeSpec method plan caller rules errors domain key universal
        (.Err st)) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val = [] ∧ UniversalTrue method plan rules errors ∧
    InvalidArgumentFields domain st) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val = [] ∧ UniversalFalse method plan rules errors ∧
    BatchDenialFields domain plan key st) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val ≠ [] ∧ ScanRefusedSpec plan.items caller rules errors ∧
    BatchDenialFields domain plan key st) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val ≠ [] ∧ ¬ ScanRefusedSpec plan.items caller rules errors ∧
    ScanPendingSpec plan.items rules errors ∧
    BatchDenialFields domain plan key st) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val ≠ [] ∧ ¬ ScanRefusedSpec plan.items caller rules errors ∧
    ¬ ScanPendingSpec plan.items rules errors ∧
    ScanUnboundSpec plan.items ∧
    ((UniversalTrue method plan rules errors ∧ InvalidArgumentFields domain st) ∨
      (UniversalFalse method plan rules errors ∧ BatchDenialFields domain plan key st))) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val ≠ [] ∧ ¬ ScanRefusedSpec plan.items caller rules errors ∧
    ¬ ScanPendingSpec plan.items rules errors ∧ ¬ ScanUnboundSpec plan.items ∧
    plan.invalid = true ∧
    ((AllAuthorizedStatic plan.items rules errors ∧ InvalidArgumentFields domain st) ∨
      (¬ AllAuthorizedStatic plan.items rules errors ∧
        BatchDenialFields domain plan key st))) ∨
  (PartialFalse method plan ∧ GatePasses method caller rules errors plan ∧
    plan.items.val ≠ [] ∧ ¬ ScanRefusedSpec plan.items caller rules errors ∧
    ¬ ScanPendingSpec plan.items rules errors ∧ ¬ ScanUnboundSpec plan.items ∧
    plan.invalid = false ∧
    LoopRefusalSpec method plan rules errors domain key st)

def BatchOutcomeSpec (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain key : name.Text)
    (answer : core.result.Result server.Proceed server.Status) : Prop :=
  match answer with
  | .Ok p => BatchSuccessSpec method plan caller rules errors handlers domain key p
  | .Err st => BatchRefusalSpec method plan caller rules errors handlers domain key st

private theorem is_empty_true_of_nil (items : Slice request.Item)
    (h : items.val = []) :
    alloc.vec.Vec.is_empty items = .ok true := by
  apply alloc.vec.Vec.is_empty_eq_ok_true_iff.mpr
  simp [alloc.vec.Vec.len_val, h]

private theorem is_empty_false_of_ne_nil (items : Slice request.Item)
    (h : items.val ≠ []) :
    alloc.vec.Vec.is_empty items = .ok false := by
  apply alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr
  simp only [alloc.vec.Vec.len_val]
  exact List.length_pos_iff.mpr h

private theorem ne_nil_of_is_empty_false (items : Slice request.Item)
    (h : alloc.vec.Vec.is_empty items = .ok false) :
    items.val ≠ [] := by
  have hpos := alloc.vec.Vec.is_empty_eq_ok_false_iff.mp h
  simp only [alloc.vec.Vec.len_val] at hpos
  exact List.length_pos_iff.mp hpos

private theorem not_true_of_false_eq (b : Bool) (h : b = false) : ¬ b = true := by
  intro ht; rw [h] at ht; cases ht

private theorem false_of_not_true_eq (b : Bool) (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

private theorem outer_gate_ok_of_passes (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan key)
    (hpass : GatePasses method caller rules errors plan) :
    server.batch_outer_gate method plan caller rules errors domain key =
      .ok (.Ok ()) := by
  apply (batch_outer_gate_exact_iff method plan caller rules errors domain key
    hcheck hbatchCap (.Ok ())).mpr
  simpa [OuterGateSpec, OuterGateSpecOn, GatePasses] using hpass

private theorem outer_gate_err_of_refusal (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain key : name.Text) (st : server.Status)
    (hcheck : PlanCheckCap plan) (hbatchCap : BatchDenialCap plan key)
    (hrefusal : GateRefusalOn method caller rules errors domain plan key
      plan.operation.val st) :
    server.batch_outer_gate method plan caller rules errors domain key =
      .ok (.Err st) := by
  apply (batch_outer_gate_exact_iff method plan caller rules errors domain key
    hcheck hbatchCap (.Err st)).mpr
  simpa [OuterGateSpec, OuterGateSpecOn] using hrefusal

private theorem scan_clear_of_not_specs (items : Slice request.Item)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy)
    (hnotR : ¬ ScanRefusedSpec items caller rules errors)
    (hnotP : ¬ ScanPendingSpec items rules errors)
    (hnotU : ¬ ScanUnboundSpec items) :
    ∃ hscan : server.batch_scan_static items caller rules errors =
        .ok (false, false, false), True := by
  obtain ⟨bR, bP, bU, hscan, hRi, hPi, hUi⟩ :=
    batch_scan_static_exact items caller rules errors
  have hbR : bR = false :=
    false_of_not_true_eq bR (fun h => hnotR (hRi.mp h))
  have hbP : bP = false :=
    false_of_not_true_eq bP (fun h => hnotP (hPi.mp h))
  have hbU : bU = false :=
    false_of_not_true_eq bU (fun h => hnotU (hUi.mp h))
  exact ⟨by rw [hscan, hbR, hbP, hbU], trivial⟩

private theorem scan_clear_eq (items : Slice request.Item)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy)
    (hnotR : ¬ ScanRefusedSpec items caller rules errors)
    (hnotP : ¬ ScanPendingSpec items rules errors)
    (hnotU : ¬ ScanUnboundSpec items) :
    server.batch_scan_static items caller rules errors =
      .ok (false, false, false) := by
  obtain ⟨hscan, _⟩ := scan_clear_of_not_specs items caller rules errors
    hnotR hnotP hnotU
  exact hscan

private theorem batch_success_spec_implies (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain key : name.Text)
    (hkey : server.method_key method = .ok key)
    (hcheck : PlanCheckCap plan) (hbatchCap : BatchDenialCap plan key)
    (hitemDen : ∀ item ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain item key = .ok st)
    (p : server.Proceed)
    (hspec : BatchSuccessSpec method plan caller rules errors handlers domain key p) :
    server.authorize_batch method plan caller rules errors handlers domain =
      .ok (.Ok p) := by
  rcases hspec with
    ⟨hpart, hgatePass, hcon, hnonnil, universal, outcome, huniv, houtSpec, rfl⟩ |
    ⟨hpart, hgatePass, hnonnil, hnotR, hnotP, hnotU, hinv, hno, effects,
      hspecAtomic, rfl⟩
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    have hout : server.partial_batch_outcome method plan caller rules errors
        domain key = .ok (.Ok outcome) :=
      (partial_batch_outcome_exact method plan caller rules errors domain key
        universal hitemDen huniv (.Ok outcome)).mpr houtSpec
    have hres := authorize_batch_partial_outcome_ok method plan caller rules
      errors handlers domain key outcome hkey hgate hpart hcon hempty hout
    simpa [PartialProceed] using hres
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    have hscan := scan_clear_eq plan.items caller rules errors hnotR hnotP hnotU
    have hout := (atomic_batch_effects_exact method plan rules errors domain
      key hbatchCap (.Ok effects)).mpr hspecAtomic
    have houtRec : server.atomic_batch_effects method
        { operation := plan.operation, items := plan.items,
          parent := plan.parent, «partial» := plan.partial,
          allow_missing := plan.allow_missing, validate_only := plan.validate_only,
          invalid := false } rules errors domain key = .ok (.Ok effects) := by
      rw [plan_reconstruct_false plan hinv]
      exact hout
    have hno' : ∀ item ∈ plan.items.val, item.invalid = false := by
      intro item hit
      cases hi : item.invalid with
      | false => rfl
      | true => exact False.elim (hno ⟨item, hit, hi⟩)
    have hloopNo := authorize_batch_loop1_no_invalid method plan.operation
      plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
      false rules errors domain key (.Ok effects) houtRec hno'
    have hloop : server.authorize_batch_loop1 ⟨plan.items.val⟩ method
        plan.operation plan.items plan.parent plan.partial plan.allow_missing
        plan.validate_only false rules errors domain key =
        .ok (.Ok (AtomicProceed effects)) := by
      simpa [batchLoopBaseResult, AtomicProceed, new_vec0] using hloopNo
    exact authorize_batch_nonpartial_loop method plan caller rules errors handlers
      domain key (.Ok (AtomicProceed effects)) hkey hgate hpart hempty hscan hinv
      hloop

private theorem batch_refusal_spec_implies (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain key : name.Text)
    (hkey : server.method_key method = .ok key)
    (hcheck : PlanCheckCap plan) (hbatchCap : BatchDenialCap plan key)
    (hitemDen : ∀ item ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain item key = .ok st)
    (st : server.Status)
    (hspec : BatchRefusalSpec method plan caller rules errors handlers domain key st) :
    server.authorize_batch method plan caller rules errors handlers domain =
      .ok (.Err st) := by
  rcases hspec with
    hgateRef | ⟨hpart, hgatePass, hconF, hfields⟩ |
    ⟨hpart, hgatePass, hconT, hnil, hunivT, hfields⟩ |
    ⟨hpart, hgatePass, hconT, hnil, hunivF, hfields⟩ |
    ⟨hpart, hgatePass, hconT, hnonnil, universal, huniv, houtSpec⟩ |
    ⟨hpartF, hgatePass, hnil, hunivT, hfields⟩ |
    ⟨hpartF, hgatePass, hnil, hunivF, hfields⟩ |
    ⟨hpartF, hgatePass, hnonnil, hrefused, hfields⟩ |
    ⟨hpartF, hgatePass, hnonnil, hnotR, hpending, hfields⟩ |
    ⟨hpartF, hgatePass, hnonnil, hnotR, hnotP, hunbound, hbranch⟩ |
    ⟨hpartF, hgatePass, hnonnil, hnotR, hnotP, hnotU, hinvT, hbranch⟩ |
    ⟨hpartF, hgatePass, hnonnil, hnotR, hnotP, hnotU, hinvF, hloopRef⟩
  · have hgate := outer_gate_err_of_refusal method plan caller rules errors domain
      key st hcheck hbatchCap hgateRef
    exact authorize_batch_gate_denied method plan caller rules errors handlers
      domain key st hkey hgate
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    exact authorize_batch_partial_no_handler method plan caller rules errors
      handlers domain key st hkey hgate hpart hconF hfields.1
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_true_of_nil plan.items hnil
    have hstatus := (invalid_argument_iff_fields domain st).mpr hfields
    exact authorize_batch_partial_empty_universal method plan caller rules errors
      handlers domain key st hkey hgate hpart hconT hempty hunivT hstatus
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_true_of_nil plan.items hnil
    exact authorize_batch_partial_empty_denied method plan caller rules errors
      handlers domain key st hkey hgate hpart hconT hempty hunivF hfields.1
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    have hout : server.partial_batch_outcome method plan caller rules errors
        domain key = .ok (.Err st) :=
      (partial_batch_outcome_exact method plan caller rules errors domain key
        universal hitemDen huniv (.Err st)).mpr houtSpec
    exact authorize_batch_partial_outcome_error method plan caller rules errors
      handlers domain key st hkey hgate hpart hconT hempty hout
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_true_of_nil plan.items hnil
    have hstatus := (invalid_argument_iff_fields domain st).mpr hfields
    exact authorize_batch_nonpartial_empty_universal method plan caller rules
      errors handlers domain key st hkey hgate hpartF hempty hunivT hstatus
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_true_of_nil plan.items hnil
    exact authorize_batch_nonpartial_empty_denied method plan caller rules errors
      handlers domain key st hkey hgate hpartF hempty hunivF hfields.1
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    obtain ⟨bR, bP, bU, hscan, hRi, hPi, hUi⟩ :=
      batch_scan_static_exact plan.items caller rules errors
    have hbR : bR = true := (scan_refused_iff plan.items caller rules errors
      bR bP bU hscan).mpr hrefused
    have hscanR : server.batch_scan_static plan.items caller rules errors =
        .ok (true, bP, bU) := by rw [hscan, hbR]
    exact authorize_batch_nonpartial_scan_refused method plan caller rules errors
      handlers domain key st bP bU hkey hgate hpartF hempty hscanR hfields.1
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    obtain ⟨bR, bP, bU, hscan, hRi, hPi, hUi⟩ :=
      batch_scan_static_exact plan.items caller rules errors
    have hbR : bR = false := false_of_not_true_eq bR
      (fun h => hnotR ((scan_refused_iff plan.items caller rules errors bR bP bU
        hscan).mp h))
    have hbP : bP = true := (scan_pending_iff plan.items caller rules errors
      bR bP bU hscan).mpr hpending
    have hscanP : server.batch_scan_static plan.items caller rules errors =
        .ok (false, true, bU) := by rw [hscan, hbR, hbP]
    exact authorize_batch_nonpartial_scan_pending method plan caller rules errors
      handlers domain key st bU hkey hgate hpartF hempty hscanP hfields.1
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    obtain ⟨bR, bP, bU, hscan, hRi, hPi, hUi⟩ :=
      batch_scan_static_exact plan.items caller rules errors
    have hbR : bR = false := false_of_not_true_eq bR
      (fun h => hnotR ((scan_refused_iff plan.items caller rules errors bR bP bU
        hscan).mp h))
    have hbP : bP = false := false_of_not_true_eq bP
      (fun h => hnotP ((scan_pending_iff plan.items caller rules errors bR bP bU
        hscan).mp h))
    have hbU : bU = true := (scan_unbound_iff plan.items caller rules errors
      bR bP bU hscan).mpr hunbound
    have hscanU : server.batch_scan_static plan.items caller rules errors =
        .ok (false, false, true) := by rw [hscan, hbR, hbP, hbU]
    rcases hbranch with ⟨hunivT, hfields⟩ | ⟨hunivF, hfields⟩
    · have hstatus := (invalid_argument_iff_fields domain st).mpr hfields
      exact authorize_batch_nonpartial_scan_unbound_universal method plan caller
        rules errors handlers domain key st hkey hgate hpartF hempty hscanU
        hunivT hstatus
    · exact authorize_batch_nonpartial_scan_unbound_denied method plan caller
        rules errors handlers domain key st hkey hgate hpartF hempty hscanU
        hunivF hfields.1
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    have hscanZ := scan_clear_eq plan.items caller rules errors hnotR hnotP hnotU
    rcases hbranch with ⟨hall, hfields⟩ | ⟨hna, hfields⟩
    · obtain ⟨b, hb, hbi⟩ := batch_all_authorized_exact plan.items rules errors
      have hbt : b = true := hbi.mpr hall
      have hauth : server.batch_all_authorized plan.items rules errors =
          .ok true := by rw [hb, hbt]
      have hstatus := (invalid_argument_iff_fields domain st).mpr hfields
      exact authorize_batch_nonpartial_invalid_authorized method plan caller
        rules errors handlers domain key st hkey hgate hpartF hempty hscanZ
        hinvT hauth hstatus
    · obtain ⟨b, hb, hbi⟩ := batch_all_authorized_exact plan.items rules errors
      have hbf : b = false := false_of_not_true_eq b
        (fun hbt => hna (hbi.mp hbt))
      have hauth : server.batch_all_authorized plan.items rules errors =
          .ok false := by rw [hb, hbf]
      exact authorize_batch_nonpartial_invalid_denied method plan caller rules
        errors handlers domain key st hkey hgate hpartF hempty hscanZ hinvT
        hauth hfields.1
  · have hgate := outer_gate_ok_of_passes method plan caller rules errors domain
      key hcheck hbatchCap hgatePass
    have hempty := is_empty_false_of_ne_nil plan.items hnonnil
    have hscanZ := scan_clear_eq plan.items caller rules errors hnotR hnotP hnotU
    have hloop := (authorize_batch_loop1_exact method plan rules errors domain
      key hbatchCap hinvF (.Err st)).mpr (by simpa using hloopRef)
    exact authorize_batch_nonpartial_loop method plan caller rules errors handlers
      domain key (.Err st) hkey hgate hpartF hempty hscanZ hinvF hloop

private theorem authorize_batch_forward_spec (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain : name.Text)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan (methodKeySpec method))
    (hitemDen : ∀ item ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain item (methodKeySpec method) = .ok st)
    (answer : core.result.Result server.Proceed server.Status)
    (h : server.authorize_batch method plan caller rules errors handlers domain =
      .ok answer) :
    BatchOutcomeSpec method plan caller rules errors handlers domain
      (methodKeySpec method) answer := by
  have hstBatch : ∃ st, server.batch_denial domain plan (methodKeySpec method) =
      .ok st := by
    obtain ⟨st, resource, hst, _, _, _, _, _, _⟩ :=
      batch_denial_ok domain plan (methodKeySpec method) hbatchCap
    exact ⟨st, hst⟩
  have hgateDen : ∀ c ∈ plan.operation.val,
      ∃ st, server.check_denial domain c = .ok st := by
    intro c hc
    obtain ⟨st, resource, hst, _, _, _, _, _, _⟩ :=
      check_denial_ok domain c (hcheck c hc)
    exact ⟨st, hst⟩
  have hpreview : ∀ c ∈ plan.operation.val,
      ∃ p, server.method_check_preview method c rules errors = .ok p := by
    intro c _
    obtain ⟨p, hp, _⟩ := method_check_preview_exact method c rules errors
    exact ⟨p, hp⟩
  obtain ⟨gateRes, hgateOk, _⟩ :=
    batch_outer_gate_exact method plan caller rules errors domain
      (methodKeySpec method) hgateDen hstBatch hpreview
  have hgateSpec : OuterGateSpec method caller rules errors domain plan
      (methodKeySpec method) gateRes :=
    (batch_outer_gate_exact_iff method plan caller rules errors domain
      (methodKeySpec method) hcheck hbatchCap gateRes).mp hgateOk
  cases gateRes with
  | Err st =>
    have hres := authorize_batch_gate_denied method plan caller rules errors
      handlers domain (methodKeySpec method) st hkey hgateOk
    have hanswer : answer = .Err st := by
      injection h.symm.trans hres
    rw [hanswer]
    simp only [BatchOutcomeSpec]
    exact Or.inl (by simpa [OuterGateSpec, OuterGateSpecOn] using hgateSpec)
  | Ok u =>
    cases u
    have hgatePass : GatePasses method caller rules errors plan := by
      simpa [OuterGateSpec, OuterGateSpecOn, GatePasses] using hgateSpec
    obtain ⟨bpart, hpart⟩ := is_partial_exists method plan
    cases bpart with
    | true =>
      obtain ⟨bcon, hcon, hconIff⟩ :=
        AuthzProof.Rpc.contains_rpc_exact method handlers.partial_batches
      cases bcon with
      | false =>
        obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
          batch_denial_ok domain plan (methodKeySpec method) hbatchCap
        have hres := authorize_batch_partial_no_handler method plan caller rules
          errors handlers domain (methodKeySpec method) stB hkey hgateOk hpart
          hcon hstB
        have hanswer : answer = .Err stB := by
          injection h.symm.trans hres
        rw [hanswer]
        simp only [BatchOutcomeSpec]
        refine Or.inr (Or.inl ⟨hpart, hgatePass, hcon, ?_⟩)
        exact batch_denial_fields_of_eq domain plan (methodKeySpec method) stB
          hbatchCap hstB
      | true =>
        obtain ⟨isEmptyB, hempty⟩ :=
          AuthzProof.DescriptorHelpers.vec_is_empty_exists plan.items
        cases isEmptyB with
        | true =>
          have hnil : plan.items.val = [] := by
            have hlen := alloc.vec.Vec.is_empty_eq_ok_true_iff.mp hempty
            have hlen0 : plan.items.val.length = 0 := by
              simpa [alloc.vec.Vec.len_val] using hlen
            exact List.length_eq_zero_iff.mp hlen0
          obtain ⟨univB, hunivB, _⟩ :=
            universal_parent_ok_exact method plan rules errors
          cases univB with
          | true =>
            have hstatus := invalid_argument_exact domain
            have hres := authorize_batch_partial_empty_universal method plan
              caller rules errors handlers domain (methodKeySpec method)
              (invalidArgument domain) hkey hgateOk hpart hcon hempty hunivB
              hstatus
            have hanswer : answer = .Err (invalidArgument domain) := by
              injection h.symm.trans hres
            rw [hanswer]
            simp only [BatchOutcomeSpec]
            refine Or.inr (Or.inr (Or.inl ⟨hpart, hgatePass, hcon, hnil,
              hunivB, ?_⟩))
            exact (invalid_argument_iff_fields domain (invalidArgument domain)).mp
              hstatus
          | false =>
            obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
              batch_denial_ok domain plan (methodKeySpec method) hbatchCap
            have hres := authorize_batch_partial_empty_denied method plan caller
              rules errors handlers domain (methodKeySpec method) stB hkey
              hgateOk hpart hcon hempty hunivB hstB
            have hanswer : answer = .Err stB := by
              injection h.symm.trans hres
            rw [hanswer]
            simp only [BatchOutcomeSpec]
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hpart, hgatePass, hcon,
              hnil, hunivB, ?_⟩)))
            exact batch_denial_fields_of_eq domain plan (methodKeySpec method)
              stB hbatchCap hstB
        | false =>
          have hnonempty := ne_nil_of_is_empty_false plan.items hempty
          obtain ⟨univB, hunivB, _⟩ :=
            universal_parent_ok_exact method plan rules errors
          obtain ⟨outAns, hout⟩ :=
            partial_batch_outcome_total method plan caller rules errors domain
              (methodKeySpec method) hitemDen
          have houtSpec :=
            (partial_batch_outcome_exact method plan caller rules errors domain
              (methodKeySpec method) univB hitemDen hunivB outAns).mp hout
          cases outAns with
          | Ok outcome =>
            have hres := authorize_batch_partial_outcome_ok method plan caller
              rules errors handlers domain (methodKeySpec method) outcome hkey
              hgateOk hpart hcon hempty hout
            have hanswer : answer =
                .Ok { obligations := ServerFlow.vec1 .PartialBatch,
                      next := .Complete outcome } := by
              injection h.symm.trans hres
            rw [hanswer]
            simp only [BatchOutcomeSpec]
            refine Or.inl ⟨hpart, hgatePass, hcon, hnonempty, univB, outcome,
              hunivB, houtSpec, ?_⟩
            rfl
          | Err st =>
            have hres := authorize_batch_partial_outcome_error method plan caller
              rules errors handlers domain (methodKeySpec method) st hkey
              hgateOk hpart hcon hempty hout
            have hanswer : answer = .Err st := by
              injection h.symm.trans hres
            rw [hanswer]
            simp only [BatchOutcomeSpec]
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hpart, hgatePass, hcon, hnonempty, univB, hunivB,
                houtSpec⟩))))
    | false =>
      obtain ⟨isEmptyB, hempty⟩ :=
        AuthzProof.DescriptorHelpers.vec_is_empty_exists plan.items
      cases isEmptyB with
      | true =>
        have hnil : plan.items.val = [] := by
          have hlen := alloc.vec.Vec.is_empty_eq_ok_true_iff.mp hempty
          have hlen0 : plan.items.val.length = 0 := by
            simpa [alloc.vec.Vec.len_val] using hlen
          exact List.length_eq_zero_iff.mp hlen0
        obtain ⟨univB, hunivB, _⟩ :=
          universal_parent_ok_exact method plan rules errors
        cases univB with
        | true =>
          have hstatus := invalid_argument_exact domain
          have hres := authorize_batch_nonpartial_empty_universal method plan
            caller rules errors handlers domain (methodKeySpec method)
            (invalidArgument domain) hkey hgateOk hpart hempty hunivB hstatus
          have hanswer : answer = .Err (invalidArgument domain) := by
            injection h.symm.trans hres
          rw [hanswer]
          simp only [BatchOutcomeSpec]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hpart, hgatePass, hnil, hunivB, ?_⟩)))))
          exact (invalid_argument_iff_fields domain (invalidArgument domain)).mp
            hstatus
        | false =>
          obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
            batch_denial_ok domain plan (methodKeySpec method) hbatchCap
          have hres := authorize_batch_nonpartial_empty_denied method plan caller
            rules errors handlers domain (methodKeySpec method) stB hkey
            hgateOk hpart hempty hunivB hstB
          have hanswer : answer = .Err stB := by
            injection h.symm.trans hres
          rw [hanswer]
          simp only [BatchOutcomeSpec]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hpart, hgatePass, hnil, hunivB, ?_⟩))))))
          exact batch_denial_fields_of_eq domain plan (methodKeySpec method) stB
            hbatchCap hstB
      | false =>
        have hnonempty := ne_nil_of_is_empty_false plan.items hempty
        obtain ⟨bR, bP, bU, hscan, hRi, hPi, hUi⟩ :=
          batch_scan_static_exact plan.items caller rules errors
        cases bR with
        | true =>
          have hrefused : ScanRefusedSpec plan.items caller rules errors :=
            hRi.mp rfl
          obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
            batch_denial_ok domain plan (methodKeySpec method) hbatchCap
          have hres := authorize_batch_nonpartial_scan_refused method plan caller
            rules errors handlers domain (methodKeySpec method) stB bP bU hkey
            hgateOk hpart hempty hscan hstB
          have hanswer : answer = .Err stB := by
            injection h.symm.trans hres
          rw [hanswer]
          simp only [BatchOutcomeSpec]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hpart, hgatePass, hnonempty, hrefused, ?_⟩)))))))
          exact batch_denial_fields_of_eq domain plan (methodKeySpec method) stB
            hbatchCap hstB
        | false =>
          cases bP with
          | true =>
            have hnotR : ¬ ScanRefusedSpec plan.items caller rules errors := by
              intro hr; have h := hRi.mpr hr; cases h
            have hpending : ScanPendingSpec plan.items rules errors := hPi.mp rfl
            obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
              batch_denial_ok domain plan (methodKeySpec method) hbatchCap
            have hres := authorize_batch_nonpartial_scan_pending method plan
              caller rules errors handlers domain (methodKeySpec method) stB bU
              hkey hgateOk hpart hempty hscan hstB
            have hanswer : answer = .Err stB := by
              injection h.symm.trans hres
            rw [hanswer]
            simp only [BatchOutcomeSpec]
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨hpart, hgatePass, hnonempty, hnotR,
                hpending, ?_⟩))))))))
            exact batch_denial_fields_of_eq domain plan (methodKeySpec method)
              stB hbatchCap hstB
          | false =>
            have hnotR : ¬ ScanRefusedSpec plan.items caller rules errors := by
              intro hr; have h := hRi.mpr hr; cases h
            have hnotP : ¬ ScanPendingSpec plan.items rules errors := by
              intro hp; have h := hPi.mpr hp; cases h
            cases bU with
            | true =>
              have hunbound : ScanUnboundSpec plan.items := hUi.mp rfl
              obtain ⟨univB, hunivB, _⟩ :=
                universal_parent_ok_exact method plan rules errors
              cases univB with
              | true =>
                have hstatus := invalid_argument_exact domain
                have hres := authorize_batch_nonpartial_scan_unbound_universal
                  method plan caller rules errors handlers domain
                  (methodKeySpec method) (invalidArgument domain) hkey hgateOk
                  hpart hempty hscan hunivB hstatus
                have hanswer : answer = .Err (invalidArgument domain) := by
                  injection h.symm.trans hres
                rw [hanswer]
                simp only [BatchOutcomeSpec]
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inl
                    ⟨hpart, hgatePass, hnonempty, hnotR, hnotP, hunbound,
                      Or.inl ⟨hunivB, ?_⟩⟩)))))))))
                exact (invalid_argument_iff_fields domain
                  (invalidArgument domain)).mp hstatus
              | false =>
                obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
                  batch_denial_ok domain plan (methodKeySpec method) hbatchCap
                have hres :=
                  authorize_batch_nonpartial_scan_unbound_denied method plan
                    caller rules errors handlers domain (methodKeySpec method)
                    stB hkey hgateOk hpart hempty hscan hunivB hstB
                have hanswer : answer = .Err stB := by
                  injection h.symm.trans hres
                rw [hanswer]
                simp only [BatchOutcomeSpec]
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inl
                    ⟨hpart, hgatePass, hnonempty, hnotR, hnotP, hunbound,
                      Or.inr ⟨hunivB, ?_⟩⟩)))))))))
                exact batch_denial_fields_of_eq domain plan (methodKeySpec
                  method) stB hbatchCap hstB
            | false =>
              have hnotU : ¬ ScanUnboundSpec plan.items := by
                intro hu; have h := hUi.mpr hu; cases h
              cases hinv : plan.invalid with
              | true =>
                obtain ⟨ba, hba, hbai⟩ :=
                  batch_all_authorized_exact plan.items rules errors
                cases ba with
                | true =>
                  have hall : AllAuthorizedStatic plan.items rules errors :=
                    hbai.mp rfl
                  have hstatus := invalid_argument_exact domain
                  have hres :=
                    authorize_batch_nonpartial_invalid_authorized method plan
                      caller rules errors handlers domain (methodKeySpec method)
                      (invalidArgument domain) hkey hgateOk hpart hempty hscan
                      hinv hba hstatus
                  have hanswer : answer = .Err (invalidArgument domain) := by
                    injection h.symm.trans hres
                  rw [hanswer]
                  simp only [BatchOutcomeSpec]
                  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨hpart, hgatePass, hnonempty, hnotR, hnotP, hnotU, hinv,
                        Or.inl ⟨hall, ?_⟩⟩))))))))))
                  exact (invalid_argument_iff_fields domain
                    (invalidArgument domain)).mp hstatus
                | false =>
                  have hna : ¬ AllAuthorizedStatic plan.items rules errors := by
                    intro hall
                    have hbt : false = true := hbai.mpr hall
                    cases hbt
                  obtain ⟨stB, resource, hstB, _, _, _, _, _, _⟩ :=
                    batch_denial_ok domain plan (methodKeySpec method) hbatchCap
                  have hres :=
                    authorize_batch_nonpartial_invalid_denied method plan caller
                      rules errors handlers domain (methodKeySpec method) stB hkey
                      hgateOk hpart hempty hscan hinv hba hstB
                  have hanswer : answer = .Err stB := by
                    injection h.symm.trans hres
                  rw [hanswer]
                  simp only [BatchOutcomeSpec]
                  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨hpart, hgatePass, hnonempty, hnotR, hnotP, hnotU, hinv,
                        Or.inr ⟨hna, ?_⟩⟩))))))))))
                  exact batch_denial_fields_of_eq domain plan
                    (methodKeySpec method) stB hbatchCap hstB
              | false =>
                obtain ⟨loopAns, hloop, _⟩ :=
                  authorize_batch_loop1_total method plan caller rules errors
                    domain (methodKeySpec method) hstBatch
                have hres := authorize_batch_nonpartial_loop method plan caller
                  rules errors handlers domain (methodKeySpec method) loopAns
                  hkey hgateOk hpart hempty hscan hinv hloop
                have hanswer : answer = loopAns := by
                  injection h.symm.trans hres
                have hloopSpec :=
                  (authorize_batch_loop1_exact method plan rules errors domain
                    (methodKeySpec method) hbatchCap hinv loopAns).mp hloop
                rw [hanswer]
                simp only [BatchOutcomeSpec]
                cases loopAns with
                | Ok p =>
                  right
                  refine ⟨hpart, hgatePass, hnonempty, hnotR, hnotP, hnotU,
                    hinv, ?_⟩
                  exact hloopSpec
                | Err st =>
                  repeat (first | apply Or.inr)
                  refine ⟨hpart, hgatePass, hnonempty, hnotR, hnotP, hnotU,
                    hinv, ?_⟩
                  exact hloopSpec

theorem authorize_batch_exact (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain : name.Text)
    (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan (methodKeySpec method))
    (hitemCap : PlanItemCap plan (methodKeySpec method)) :
    ∀ answer : core.result.Result server.Proceed server.Status,
      server.authorize_batch method plan caller rules errors handlers domain =
          .ok answer ↔
        BatchOutcomeSpec method plan caller rules errors handlers domain
          (methodKeySpec method) answer := by
  have hkey : server.method_key method = .ok (methodKeySpec method) :=
    method_key_exact method
  have hitemDen : ∀ item ∈ plan.items.val,
      ∃ st, server.batch_item_denial domain item (methodKeySpec method) =
        .ok st := by
    intro item hit
    obtain ⟨st, hst⟩ := batch_item_denial_ok domain item
      (methodKeySpec method) (hitemCap item hit)
    exact ⟨st, hst⟩
  intro answer
  constructor
  · intro h
    exact authorize_batch_forward_spec method plan caller rules errors handlers
      domain hkey hcheck hbatchCap hitemDen answer h
  · intro hspec
    cases answer with
    | Ok p =>
      simp only [BatchOutcomeSpec] at hspec
      exact batch_success_spec_implies method plan caller rules errors handlers
        domain (methodKeySpec method) hkey hcheck hbatchCap hitemDen p hspec
    | Err st =>
      simp only [BatchOutcomeSpec] at hspec
      exact batch_refusal_spec_implies method plan caller rules errors handlers
        domain (methodKeySpec method) hkey hcheck hbatchCap hitemDen st hspec

theorem atomic_result_spec_simple_iff (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (result : core.result.Result (alloc.vec.Vec server.Effect) server.Status) :
    AtomicResultSpec method plan rules errors domain key result ↔
      match result with
      | .Ok effects =>
          (∀ item ∈ plan.items.val, AtomicItemPass rules errors item) ∧
          effects.val = List.filterMap
            (fun item => itemEffectSpec method item) plan.items.val
      | .Err st =>
          ∃ before item after,
            plan.items.val = before ++ item :: after ∧
            (∀ d ∈ before, AtomicItemPass rules errors d) ∧
            ((item.invalid = true ∧ InvalidArgumentFields domain st) ∨
              (item.invalid = false ∧
                server.item_allowed_static item rules errors = .ok false ∧
                BatchDenialFields domain plan key st)) := by
  cases result with
  | Ok effects =>
    simp [AtomicResultSpec, AtomicLoopSpec]
  | Err st =>
    simp [AtomicResultSpec, AtomicLoopSpec]

theorem atomic_batch_effects_exact_list (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain key : name.Text)
    (hbatchCap : BatchDenialCap plan key) :
    ∀ result : core.result.Result (alloc.vec.Vec server.Effect) server.Status,
      server.atomic_batch_effects method plan rules errors domain key =
          .ok result ↔
        match result with
        | .Ok effects =>
            (∀ item ∈ plan.items.val, AtomicItemPass rules errors item) ∧
            effects.val = List.filterMap
              (fun item => itemEffectSpec method item) plan.items.val
        | .Err st =>
            ∃ before item after,
              plan.items.val = before ++ item :: after ∧
              (∀ d ∈ before, AtomicItemPass rules errors d) ∧
              ((item.invalid = true ∧ InvalidArgumentFields domain st) ∨
                (item.invalid = false ∧
                  server.item_allowed_static item rules errors = .ok false ∧
                  BatchDenialFields domain plan key st)) := by
  intro result
  rw [atomic_batch_effects_exact method plan rules errors domain key hbatchCap]
  exact atomic_result_spec_simple_iff method plan rules errors domain key result

theorem authorize_batch_exact_flowCap (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain : name.Text)
    (hcap : FlowCap plan (methodKeySpec method)) :
    ∀ answer : core.result.Result server.Proceed server.Status,
      server.authorize_batch method plan caller rules errors handlers domain =
          .ok answer ↔
        BatchOutcomeSpec method plan caller rules errors handlers domain
          (methodKeySpec method) answer :=
  authorize_batch_exact method plan caller rules errors handlers domain
    hcap.1 hcap.2.2.1 hcap.2.2.2.1

end AuthzProof.BatchExact
