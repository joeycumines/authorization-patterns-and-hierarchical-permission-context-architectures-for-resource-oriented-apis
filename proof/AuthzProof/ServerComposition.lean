module
public import AuthzProof.ServerFlow
public import AuthzProof.Alias
public import AuthzProof.Lookup
public import AuthzProof.DescriptorHelpers
public import AuthzProof.ReadFinish
public import AuthzProof.BatchGate
public import AuthzProof.BatchEffects

/-! Total and reachable-state composition of the `Server::authorize` path.
    The branch equations in `ServerFlow` are conditional on helper results;
    this module discharges those results under explicit capacity bounds and
    links generated `Read` values to `ReadFinish.finish_total`. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.ServerComposition
open AuthzProof
open AuthzProof.ServerHelpers
open AuthzProof.ServerScans
open AuthzProof.CheckPreview
open AuthzProof.DescriptorHelpers
open AuthzProof.ServerFlow
open AuthzProof.ReadFinish
open AuthzProof.Denial
open AuthzProof.BatchGate
open AuthzProof.BatchEffects

def CheckCap (c : request.Check) : Prop :=
  c.supplied.val.length * 2 + 2 < UScalarTy.Usize.size ∧
  permPrefix.val.length + c.permission.key.val.length +
    resourceSep.bytes.val.length + c.supplied.val.length * 2 +
    resourceTail.val.length < UScalarTy.Usize.size ∧
  permPrefix.val.length + c.permission.key.val.length +
    resourceSep.bytes.val.length + 65536 +
    resourceTail.val.length < UScalarTy.Usize.size

theorem check_denial_ok (domain1 : name.Text) (c : request.Check)
    (h : CheckCap c) :
    ∃ st resource, server.check_denial domain1 c = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain1 ∧ st.permission = c.permission.key ∧
      st.resource = resource ∧ CheckDenialResourceSpec c resource := by
  exact check_denial_total domain1 c h.1 h.2.1 h.2.2

def KeyStatusCap (key : name.Text) : Prop :=
  permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
    resourceTail.val.length < UScalarTy.Usize.size ∧
  permPrefix.val.length + key.val.length + deniedSuffix.val.length <
    UScalarTy.Usize.size

theorem denied_empty_supplied_ok (domain1 key : name.Text)
    (h : KeyStatusCap key) :
    ∃ st resource, server.Status.denied domain1 key ServerFlow.emptyText = .ok st ∧
      st.resource = resource ∧
      resource.val.length ≤ ServerFlow.emptyText.val.length * 2 := by
  have hdiag : ServerFlow.emptyText.val.length * 2 + 2 < UScalarTy.Usize.size := by
    change (0 : Nat) * 2 + 2 < UScalarTy.Usize.size
    decide
  have hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + ServerFlow.emptyText.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size := by
    change permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      0 + resourceTail.val.length < UScalarTy.Usize.size
    simpa using h.1
  obtain ⟨st, resource, hden, _, _, _, _, hres, _, hlen⟩ :=
    denied_total domain1 key ServerFlow.emptyText hdiag hroom
  exact ⟨st, resource, hden, hres, hlen⟩

def BatchDenialCap (plan : request.Plan) (key : name.Text) : Prop :=
  permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      resourceTail.val.length < UScalarTy.Usize.size ∧
  permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      131072 + resourceTail.val.length < UScalarTy.Usize.size ∧
  (∀ (pattern : authz.domain.Pattern),
    plan.parent = some (.Wildcard pattern) →
      ((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
          pattern.atoms.val.length < UScalarTy.Usize.size) ∧
      (((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
          pattern.atoms.val.length) * 2 + 2 < UScalarTy.Usize.size) ∧
      (permPrefix.val.length + key.val.length +
          resourceSep.bytes.val.length +
          ((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
            pattern.atoms.val.length) * 2 +
          resourceTail.val.length < UScalarTy.Usize.size)) ∧
  (∀ (name1 : name.Name),
    plan.parent = some (.Concrete name1) → Canonical name1)

theorem batch_denial_ok (domain1 : name.Text) (plan : request.Plan)
    (key : name.Text) (h : BatchDenialCap plan key) :
    ∃ st resource, server.batch_denial domain1 plan key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain1 ∧ st.permission = key ∧
      st.resource = resource ∧ resource.val.length < UScalarTy.Usize.size := by
  exact batch_denial_total domain1 plan key h.1 h.2.1 h.2.2.1 h.2.2.2

def ItemDenialCap (item : request.Item) (key : name.Text) : Prop :=
  (ServerScans.firstSupplied item.checks.val).val.length * 2 + 2 <
    UScalarTy.Usize.size ∧
  permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
    (ServerScans.firstSupplied item.checks.val).val.length * 2 +
    resourceTail.val.length < UScalarTy.Usize.size

theorem batch_item_denial_ok (domain1 : name.Text) (item : request.Item)
    (key : name.Text) (h : ItemDenialCap item key) :
    ∃ st, server.batch_item_denial domain1 item key = .ok st := by
  obtain ⟨st, _, hst, _, _, _, _, _, _, _⟩ :=
    batch_item_denial_bounded domain1 item key h.1 h.2
  exact ⟨st, hst⟩

def PlanRoom (plan : request.Plan) : Prop :=
  ∀ c ∈ plan.operation.val, ∀ resource,
    CheckDenialResourceSpec c resource →
      ∀ d ∈ plan.operation.val, RoomFor resource d.permission.key

def PlanCheckCap (plan : request.Plan) : Prop :=
  ∀ c ∈ plan.operation.val, CheckCap c

def PlanItemCap (plan : request.Plan) (key : name.Text) : Prop :=
  ∀ item ∈ plan.items.val, ItemDenialCap item key

def FlowCap (plan : request.Plan) (key : name.Text) : Prop :=
  PlanCheckCap plan ∧
  PlanRoom plan ∧
  BatchDenialCap plan key ∧
  PlanItemCap plan key ∧
  plan.operation.val.length + 1 < UScalarTy.Usize.size ∧
  KeyStatusCap key

def AnswerHasRoom : core.result.Result server.Proceed server.Status → Prop
  | .Ok p => ∀ d, p.next = server.Step.Read d → ReadRoom d
  | .Err _ => True

private theorem answerRoom_err (st : server.Status) :
    AnswerHasRoom (core.result.Result.Err st) := trivial

private theorem answerRoom_complete (obs : alloc.vec.Vec server.Obligation)
    (out : server.Outcome) :
    AnswerHasRoom (core.result.Result.Ok
      (⟨obs, server.Step.Complete out⟩ : server.Proceed)) := by
  intro d h
  cases h

private theorem answerRoom_read (obs : alloc.vec.Vec server.Obligation)
    (d : server.Read) (h : ReadRoom d) :
    AnswerHasRoom (core.result.Result.Ok
      (⟨obs, server.Step.Read d⟩ : server.Proceed)) := by
  intro d' heq
  injection heq with heq'
  subst heq'
  exact h

private theorem answerRoom_batchLoopBase
    (a : core.result.Result (alloc.vec.Vec server.Effect) server.Status) :
    AnswerHasRoom (batchLoopBaseResult a) := by
  cases a with
  | Ok value => exact answerRoom_complete _ _
  | Err st => exact answerRoom_err st


theorem PendingKeyList.mem_key {P : Nat → request.Check → Prop}
    {idx : Nat} {xs : List request.Check} {keys : List name.Text}
    (h : PendingKeyList P idx xs keys) :
    ∀ key ∈ keys, ∃ d ∈ xs, key = d.permission.key := by
  induction h with
  | nil => intro key hk; cases hk
  | keep idx c cs keys hP tail ih =>
    intro key hk
    rcases List.mem_cons.mp hk with rfl | htail
    · exact ⟨c, List.mem_cons_self, rfl⟩
    · obtain ⟨d, hd, hkey⟩ := ih key htail
      exact ⟨d, List.mem_cons_of_mem _ hd, hkey⟩
  | skip idx c cs keys hP tail ih =>
    intro key hk
    obtain ⟨d, hd, hkey⟩ := ih key hk
    exact ⟨d, List.mem_cons_of_mem _ hd, hkey⟩

theorem readInput_room (rules : alloc.vec.Vec policy.Rule)
    (errors : policy.ErrorPolicy) (kind : server.ReadKind)
    (plan : request.Plan) (name1 : name.Name) (denial : server.Status)
    (disclose : Bool) (extra : alloc.vec.Vec name.Text)
    (revision subject : name.Text) (check : request.Check)
    (hc : check ∈ plan.operation.val)
    (hspec : CheckDenialResourceSpec check denial.resource)
    (hkeys : ∀ key ∈ extra.val, ∃ d ∈ plan.operation.val, key = d.permission.key)
    (hroom : PlanRoom plan) :
    ReadRoom (readInput rules errors kind plan name1 denial disclose extra
      revision subject) := by
  intro key hkey
  obtain ⟨d, hd, hkeyEq⟩ := hkeys key hkey
  rw [hkeyEq]
  exact hroom check hc denial.resource hspec d hd

theorem readInput_room_of_pending (rules : alloc.vec.Vec policy.Rule)
    (errors : policy.ErrorPolicy) (kind : server.ReadKind)
    (plan : request.Plan) (name1 : name.Name) (denial : server.Status)
    (disclose : Bool) (extra : alloc.vec.Vec name.Text)
    (revision subject : name.Text) (method : descriptor.Method)
    (chosen : Std.Usize) (check : request.Check)
    (hchosen : chosen.val < plan.operation.val.length)
    (hc : check ∈ plan.operation.val)
    (hspec : CheckDenialResourceSpec check denial.resource)
    (pkl : PendingKeyList (ExtraPendingAt method chosen rules errors
      (plan.operation.val[chosen.val]).address) 0 plan.operation.val extra.val)
    (hroom : PlanRoom plan) :
    ReadRoom (readInput rules errors kind plan name1 denial disclose extra
      revision subject) := by
  apply readInput_room rules errors kind plan name1 denial disclose extra
    revision subject check hc hspec _ hroom
  intro key hkey
  exact PendingKeyList.mem_key pkl key hkey


theorem is_batch_exists (method : descriptor.Method) (plan : request.Plan) :
    ∃ b, server.is_batch method plan = .ok b := by
  obtain ⟨e, he⟩ := vec_is_empty_exists plan.items
  cases e with
  | false => exact ⟨true, by simp [server.is_batch, he]⟩
  | true =>
    cases hp : plan.partial with
    | true => exact ⟨true, by simp [server.is_batch, he, hp]⟩
    | false =>
      cases hb : method.batch with
      | none =>
        exact ⟨false, by simp [server.is_batch, he, hp, hb, core.option.Option.is_some]⟩
      | some batch =>
        exact ⟨true, by simp [server.is_batch, he, hp, hb, core.option.Option.is_some]⟩

theorem is_partial_exists (method : descriptor.Method) (plan : request.Plan) :
    ∃ b, server.is_partial method plan = .ok b := by
  cases hp : plan.partial with
  | false => exact ⟨false, by simp [server.is_partial, hp]⟩
  | true =>
    cases hb : method.batch with
    | none => exact ⟨false, by simp [server.is_partial, hp, hb]⟩
    | some batch =>
      rcases batch with ⟨items, parent, hoisted, part⟩
      cases part <;> simp [server.is_partial, hp, hb]

private theorem check_denial_for_gate (domain1 : name.Text)
    (plan : request.Plan) (hcap : PlanCheckCap plan) :
    ∀ c ∈ plan.operation.val, ∃ st, server.check_denial domain1 c = .ok st := by
  intro c hc
  obtain ⟨st, _, hst, _, _, _, _, _, _⟩ := check_denial_ok domain1 c (hcap c hc)
  exact ⟨st, hst⟩

theorem authorize_batch_loop1_total
    (method : descriptor.Method) (plan : request.Plan)
    (_caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain1 key : name.Text)
    (hbatch : ∃ st, server.batch_denial domain1 plan key = .ok st) :
    ∃ answer, server.authorize_batch_loop1 ⟨plan.items.val⟩ method plan.operation
      plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
      false rules errors domain1 key = .ok answer ∧ AnswerHasRoom answer := by
  by_cases hsome : ∃ item ∈ plan.items.val, item.invalid = true
  · obtain ⟨ba, hba, _⟩ := batch_all_authorized_exact plan.items rules errors
    cases ba with
    | true =>
      have hstatus : server.Status.invalid_argument domain1 =
          .ok (invalidArgument domain1) := invalid_argument_exact domain1
      refine ⟨.Err (invalidArgument domain1), ?_, answerRoom_err _⟩
      exact authorize_batch_loop1_invalid_true method plan.operation plan.items
        plan.parent plan.partial plan.allow_missing plan.validate_only false
        rules errors domain1 key (invalidArgument domain1) hba hstatus hsome
    | false =>
      obtain ⟨st, hbst⟩ := hbatch
      refine ⟨.Err st, ?_, answerRoom_err st⟩
      exact authorize_batch_loop1_invalid_false method plan.operation plan.items
        plan.parent plan.partial plan.allow_missing plan.validate_only false
        rules errors domain1 key st hba hbst hsome
  · have hno : ∀ item ∈ plan.items.val, item.invalid = false := by
      intro item hitem
      cases hi : item.invalid with
      | false => rfl
      | true => exact False.elim (hsome ⟨item, hitem, hi⟩)
    obtain ⟨answer, hout⟩ :=
      atomic_batch_effects_total method plan rules errors domain1 key hbatch
    refine ⟨batchLoopBaseResult answer, ?_, answerRoom_batchLoopBase answer⟩
    exact authorize_batch_loop1_no_invalid method plan.operation plan.items
      plan.parent plan.partial plan.allow_missing plan.validate_only false
      rules errors domain1 key answer hout hno

theorem authorize_batch_total
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 key : name.Text)
    (hkey : server.method_key method = .ok key)
    (hcap : FlowCap plan key) :
    ∃ answer, server.authorize_batch method plan caller rules errors handlers
      domain1 = .ok answer ∧ AnswerHasRoom answer := by
  rcases hcap with ⟨hcheckCap, hroom, hbatchCap, hitemsCap, hopLen, hkeyCap⟩
  obtain ⟨batchSt, _, hbatchDenial, _⟩ := batch_denial_ok domain1 plan key hbatchCap
  have hprev : ∀ c, ∃ p, server.method_check_preview method c rules errors =
      .ok p := by
    intro c
    obtain ⟨p, hp, _⟩ := method_check_preview_exact method c rules errors
    exact ⟨p, hp⟩
  obtain ⟨gateResult, hgate, hgateCase⟩ :=
    batch_outer_gate_exact method plan caller rules errors domain1 key
      (check_denial_for_gate domain1 plan hcheckCap) ⟨batchSt, hbatchDenial⟩
      (fun c _ => by
        obtain ⟨p, hp, _⟩ := method_check_preview_exact method c rules errors
        exact ⟨p, hp⟩)
  rcases hgateCase with ⟨hgateOk, _⟩ | ⟨st, hgateErr, _⟩
  · have hgate' : server.batch_outer_gate method plan caller rules errors
        domain1 key = .ok (.Ok ()) := by
      rw [hgate, hgateOk]
    obtain ⟨bpartial, hpartial⟩ := is_partial_exists method plan
    cases bpartial with
    | true =>
      obtain ⟨bcontains, hcontains, _⟩ :=
        AuthzProof.Rpc.contains_rpc_exact method handlers.partial_batches
      cases bcontains with
      | false =>
        refine ⟨.Err batchSt, ?_, answerRoom_err batchSt⟩
        exact authorize_batch_partial_no_handler method plan caller rules errors
          handlers domain1 key batchSt hkey hgate' hpartial hcontains hbatchDenial
      | true =>
        obtain ⟨eitems, heitems⟩ := vec_is_empty_exists plan.items
        cases eitems with
        | true =>
          obtain ⟨univ, huniv, _⟩ :=
            universal_parent_ok_exact method plan rules errors
          cases univ with
          | true =>
            have hstatus : server.Status.invalid_argument domain1 =
                .ok (invalidArgument domain1) := invalid_argument_exact domain1
            refine ⟨.Err (invalidArgument domain1), ?_, answerRoom_err _⟩
            exact authorize_batch_partial_empty_universal method plan caller rules
              errors handlers domain1 key (invalidArgument domain1) hkey hgate'
              hpartial hcontains heitems huniv hstatus
          | false =>
            refine ⟨.Err batchSt, ?_, answerRoom_err batchSt⟩
            exact authorize_batch_partial_empty_denied method plan caller rules
              errors handlers domain1 key batchSt hkey hgate' hpartial hcontains
              heitems huniv hbatchDenial
        | false =>
          have hitemsDen : ∀ it ∈ plan.items.val, ∃ st,
              server.batch_item_denial domain1 it key = .ok st := by
            intro it hit
            obtain ⟨st, hst⟩ := batch_item_denial_ok domain1 it key
              (hitemsCap it hit)
            exact ⟨st, hst⟩
          obtain ⟨out, hout⟩ :=
            partial_batch_outcome_total method plan caller rules errors domain1 key
              hitemsDen
          cases out with
          | Ok value =>
            refine ⟨.Ok ⟨ServerFlow.vec1 .PartialBatch, .Complete value⟩, ?_, answerRoom_complete _ _⟩
            exact authorize_batch_partial_outcome_ok method plan caller rules errors
              handlers domain1 key value hkey hgate' hpartial hcontains heitems
              hout
          | Err st =>
            refine ⟨.Err st, ?_, answerRoom_err st⟩
            exact authorize_batch_partial_outcome_error method plan caller rules
              errors handlers domain1 key st hkey hgate' hpartial hcontains
              heitems hout
    | false =>
      obtain ⟨eitems, heitems⟩ := vec_is_empty_exists plan.items
      cases eitems with
      | true =>
        obtain ⟨univ, huniv, _⟩ := universal_parent_ok_exact method plan rules errors
        cases univ with
        | true =>
          have hstatus : server.Status.invalid_argument domain1 =
              .ok (invalidArgument domain1) := invalid_argument_exact domain1
          refine ⟨.Err (invalidArgument domain1), ?_, answerRoom_err _⟩
          exact authorize_batch_nonpartial_empty_universal method plan caller rules
            errors handlers domain1 key (invalidArgument domain1) hkey hgate'
            hpartial heitems huniv hstatus
        | false =>
          refine ⟨.Err batchSt, ?_, answerRoom_err batchSt⟩
          exact authorize_batch_nonpartial_empty_denied method plan caller rules
            errors handlers domain1 key batchSt hkey hgate' hpartial heitems
            huniv hbatchDenial
      | false =>
        obtain ⟨bR, bP, bU, hscan, _⟩ :=
          batch_scan_static_exact plan.items caller rules errors
        cases bR with
        | true =>
          refine ⟨.Err batchSt, ?_, answerRoom_err batchSt⟩
          exact authorize_batch_nonpartial_scan_refused method plan caller rules
            errors handlers domain1 key batchSt bP bU hkey hgate' hpartial
            heitems hscan hbatchDenial
        | false =>
          cases bP with
          | true =>
            refine ⟨.Err batchSt, ?_, answerRoom_err batchSt⟩
            exact authorize_batch_nonpartial_scan_pending method plan caller rules
              errors handlers domain1 key batchSt bU hkey hgate' hpartial heitems
              hscan hbatchDenial
          | false =>
            cases bU with
            | true =>
              obtain ⟨univ, huniv, _⟩ :=
                universal_parent_ok_exact method plan rules errors
              cases univ with
              | true =>
                have hstatus : server.Status.invalid_argument domain1 =
                    .ok (invalidArgument domain1) := invalid_argument_exact domain1
                refine ⟨.Err (invalidArgument domain1), ?_, answerRoom_err _⟩
                exact authorize_batch_nonpartial_scan_unbound_universal method
                  plan caller rules errors handlers domain1 key
                  (invalidArgument domain1) hkey hgate' hpartial heitems hscan
                  huniv hstatus
              | false =>
                refine ⟨.Err batchSt, ?_, answerRoom_err batchSt⟩
                exact authorize_batch_nonpartial_scan_unbound_denied method plan
                  caller rules errors handlers domain1 key batchSt hkey hgate'
                  hpartial heitems hscan huniv hbatchDenial
            | false =>
              cases hinv : plan.invalid with
              | true =>
                obtain ⟨ba, hba, _⟩ :=
                  batch_all_authorized_exact plan.items rules errors
                cases ba with
                | true =>
                  have hstatus : server.Status.invalid_argument domain1 =
                      .ok (invalidArgument domain1) := invalid_argument_exact domain1
                  refine ⟨.Err (invalidArgument domain1), ?_, answerRoom_err _⟩
                  exact authorize_batch_nonpartial_invalid_authorized method plan
                    caller rules errors handlers domain1 key
                    (invalidArgument domain1) hkey hgate' hpartial heitems hscan
                    hinv hba hstatus
                | false =>
                  refine ⟨.Err batchSt, ?_, answerRoom_err batchSt⟩
                  exact authorize_batch_nonpartial_invalid_denied method plan caller
                    rules errors handlers domain1 key batchSt hkey hgate' hpartial
                    heitems hscan hinv hba hbatchDenial
              | false =>
                obtain ⟨answer, hloop, hroomLoop⟩ :=
                  authorize_batch_loop1_total method plan caller rules errors
                    domain1 key ⟨batchSt, hbatchDenial⟩
                refine ⟨answer, ?_, hroomLoop⟩
                exact authorize_batch_nonpartial_loop method plan caller rules errors
                  handlers domain1 key answer hkey hgate' hpartial heitems hscan
                  hinv hloop
  · have hgate' : server.batch_outer_gate method plan caller rules errors
        domain1 key = .ok (.Err st) := by
      rw [hgate, hgateErr]
    refine ⟨.Err st, ?_, answerRoom_err st⟩
    exact authorize_batch_gate_denied method plan caller rules errors
      handlers domain1 key st hkey hgate' 



private theorem keyStatusCap_empty : KeyStatusCap ServerFlow.emptyText := by
  constructor <;> decide

private theorem denied_empty_status_ok (domain1 key : name.Text)
    (h : KeyStatusCap key) :
    ∃ st, server.Status.denied domain1 key ServerFlow.emptyText = .ok st := by
  obtain ⟨st, _, hst, _, _⟩ := denied_empty_supplied_ok domain1 key h
  exact ⟨st, hst⟩

private theorem invalid_argument_status_ok (domain1 : name.Text) :
    ∃ st, server.Status.invalid_argument domain1 = .ok st := by
  exact ⟨invalidArgument domain1, invalid_argument_exact domain1⟩

private theorem unimplemented_status_ok (domain1 : name.Text) :
    ∃ st, server.Status.unimplemented domain1 = .ok st := by
  rw [ServerLaws.unimplemented_exact]
  exact ⟨_, rfl⟩

private theorem readInput_room_empty
    (rules : alloc.vec.Vec policy.Rule) (errors : policy.ErrorPolicy)
    (kind : server.ReadKind) (plan : request.Plan) (name1 : name.Name)
    (st : server.Status) (disclose : Bool) (revision subject : name.Text) :
    ReadRoom (readInput rules errors kind plan name1 st disclose
      (ServerFlow.vec0 : alloc.vec.Vec name.Text) revision subject) := by
  intro key hk
  change key ∈ (ServerFlow.vec0 : alloc.vec.Vec name.Text).val at hk
  simp [ServerFlow.vec0] at hk



private def standardOperationIsList : descriptor.Standard → Bool
  | .List => true
  | _ => false

private theorem standardOperationEqList (op : descriptor.Standard) :
    descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq op descriptor.Standard.List =
      .ok (standardOperationIsList op) := by
  cases op <;> rfl

private theorem mem_of_index_zero {α : Type} (v : alloc.vec.Vec α) (source : α)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v
      (⟨0, by decide⟩ : Std.Usize) = .ok source) : source ∈ v.val := by
  rcases Slice.index_usize_eq_ok_iff.mp h with ⟨hlt, hget⟩
  rw [← hget]
  exact List.getElem_mem hlt

private theorem index_zero_of_nonempty (v : alloc.vec.Vec α)
    (hne : alloc.vec.Vec.is_empty v = .ok false) :
    ∃ source : α,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v
        (⟨0, by decide⟩ : Std.Usize) = .ok source := by
  have hnil : v.val ≠ [] := by
    intro he
    have : alloc.vec.Vec.is_empty v = .ok true := by simp [alloc.vec.Vec.is_empty, he]
    rw [hne] at this
    cases this
  have hpos : (⟨0, by decide⟩ : Std.Usize).val < v.val.length := by
    change 0 < v.val.length
    exact List.length_pos_iff.mpr hnil
  let source : α := v.val[(⟨0, by decide⟩ : Std.Usize).val]'hpos
  refine ⟨source, ?_⟩
  apply Slice.index_usize_eq_ok_iff.mpr
  exact ⟨hpos, rfl⟩

theorem authorize_list_without_pending_total
    (method : descriptor.Method) (source : request.Check) (domain1 : name.Text)
    (hcap : CheckCap source) :
    ∃ answer,
      server.authorize_list_without_pending method source domain1 = .ok answer ∧
      AnswerHasRoom answer := by
  obtain ⟨st, _, hden, _, _, _, _, _, _⟩ := check_denial_ok domain1 source hcap
  cases haddr : source.address with
  | Unbound =>
    refine ⟨.Err st, ?_, answerRoom_err st⟩
    exact authorize_list_without_pending_unbound method source domain1 st haddr hden
  | Concrete parent =>
    cases hfilter : method.item_filter with
    | none =>
      refine ⟨.Ok ⟨ServerFlow.vec0, .Complete
          ⟨ServerFlow.vec1 (.List parent), ServerFlow.vec0⟩⟩, ?_, ?_⟩
      · exact authorize_list_without_pending_concrete_none method source domain1
          parent haddr hfilter
      · exact answerRoom_complete _ _
    | some filter =>
      refine ⟨.Ok ⟨ServerFlow.vec1 (.FilterItems filter.key), .Complete
          ⟨ServerFlow.vec1 (.List parent), ServerFlow.vec0⟩⟩, ?_, ?_⟩
      · exact authorize_list_without_pending_concrete_filter method source domain1
          parent filter haddr hfilter
      · exact answerRoom_complete _ _
  | Wildcard pattern =>
    cases hfilter : method.item_filter with
    | none =>
      refine ⟨.Ok ⟨ServerFlow.vec0, .Complete
          ⟨ServerFlow.vec1 (.ListRange pattern), ServerFlow.vec0⟩⟩, ?_, ?_⟩
      · exact authorize_list_without_pending_wildcard_none method source domain1
          pattern haddr hfilter
      · exact answerRoom_complete _ _
    | some filter =>
      refine ⟨.Ok ⟨ServerFlow.vec2 (.FilterParents source.permission.key pattern)
          (.FilterItems filter.key), .Complete
          ⟨ServerFlow.vec1 (.ListRange pattern), ServerFlow.vec0⟩⟩, ?_, ?_⟩
      · exact authorize_list_without_pending_wildcard_filter method source domain1
          pattern filter haddr hfilter
      · exact answerRoom_complete _ _

theorem authorize_wildcard_without_pending_total
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text)
    (hcap : CheckCap source) :
    ∃ answer,
      server.Server.authorize_wildcard_without_pending srv method source
        pattern domain1 = .ok answer ∧
      AnswerHasRoom answer := by
  by_cases htr : targetIsResource source.target
  · rcases htr with ⟨resource, htarget⟩
    obtain ⟨bcon, hcontains, _⟩ :=
      AuthzProof.Rpc.contains_rpc_exact method srv.handlers.wildcard_gets
    cases bcon with
    | true =>
      cases hfilter : method.item_filter with
      | none =>
        refine ⟨.Ok ⟨ServerFlow.vec1 (.Resolve source.permission.key pattern),
            .Complete ⟨ServerFlow.vec1 .NoChange, ServerFlow.vec0⟩⟩, ?_, ?_⟩
        · exact authorize_wildcard_without_pending_resource_ok_none srv method
            source pattern domain1 resource htarget hcontains hfilter
        · exact answerRoom_complete _ _
      | some filter =>
        refine ⟨.Ok ⟨ServerFlow.vec2 (.Resolve source.permission.key pattern)
            (.FilterItems filter.key),
            .Complete ⟨ServerFlow.vec1 .NoChange, ServerFlow.vec0⟩⟩, ?_, ?_⟩
        · exact authorize_wildcard_without_pending_resource_ok_filter srv method
            source pattern domain1 resource filter htarget hcontains hfilter
        · exact answerRoom_complete _ _
    | false =>
      obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
        check_denial_ok domain1 source hcap
      refine ⟨.Err st, ?_, answerRoom_err st⟩
      exact authorize_wildcard_without_pending_resource_denied srv method source
        pattern domain1 resource st htarget hcontains hden
  · obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
      check_denial_ok domain1 source hcap
    refine ⟨.Err st, ?_, answerRoom_err st⟩
    exact authorize_wildcard_without_pending_denied srv method source pattern
      domain1 st htr hden

theorem authorize_custom_without_pending_total
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text)
    (hcap : PlanCheckCap plan)
    (hkeyCap : KeyStatusCap (methodKeySpec method)) :
    ∃ answer,
      server.Server.authorize_custom_without_pending srv method plan rules
        caller revision domain1 = .ok answer ∧
      AnswerHasRoom answer := by
  cases hstream : method.server_streaming with
  | true =>
    refine ⟨.Ok ⟨ServerFlow.vec0, .Complete
        ⟨ServerFlow.vec1 .OpenStream, ServerFlow.vec0⟩⟩, ?_, ?_⟩
    · exact authorize_custom_streaming srv method plan rules caller revision
        domain1 hstream
    · exact answerRoom_complete _ _
  | false =>
    obtain ⟨bempty, hempty⟩ := vec_is_empty_exists plan.operation
    cases bempty with
    | true =>
      let key := methodKeySpec method
      have hkey : server.method_key method = .ok key := method_key_exact method
      obtain ⟨st, hst⟩ := denied_empty_status_ok domain1 key hkeyCap
      refine ⟨.Err st, ?_, answerRoom_err st⟩
      exact authorize_custom_empty_operation srv method plan rules caller revision
        domain1 key st hstream hempty hkey hst
    | false =>
      obtain ⟨source, hindex⟩ := index_zero_of_nonempty plan.operation hempty
      have hsourceMem : source ∈ plan.operation.val :=
        mem_of_index_zero plan.operation source hindex
      cases haddr : source.address with
      | Unbound =>
        obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
          check_denial_ok domain1 source (hcap source hsourceMem)
        refine ⟨.Err st, ?_, answerRoom_err st⟩
        exact authorize_custom_unbound srv method plan rules caller revision
          domain1 source st hstream hempty hindex haddr hden
      | Concrete target_name =>
        cases hfilter : method.item_filter with
        | none =>
          obtain ⟨bd, bw, kind, _, _, hkind, _, _, _⟩ := custom_read_kind_total method
          let rd := readInput rules srv.errors kind plan target_name
            (invalidArgument domain1) false
            (ServerFlow.vec0 : alloc.vec.Vec name.Text) revision.bytes
            caller.subject_context
          obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
            check_denial_ok domain1 source (hcap source hsourceMem)
          refine ⟨.Ok ⟨ServerFlow.vec0, .Read
              (readInput rules srv.errors kind plan target_name st false
                (ServerFlow.vec0 : alloc.vec.Vec name.Text) revision.bytes
                caller.subject_context)⟩, ?_, ?_⟩
          · exact authorize_custom_concrete_none srv method plan rules caller
              revision domain1 source target_name st kind hstream hempty hindex
              haddr hfilter hkind hden
          · exact answerRoom_read _ _ (readInput_room_empty rules srv.errors kind
              plan target_name st false revision.bytes caller.subject_context)
        | some filter =>
          cases hcomp : customFilterCompleteTarget source.target with
          | true =>
            refine ⟨.Ok ⟨ServerFlow.vec1 (.FilterItems filter.key), .Complete
                ⟨ServerFlow.vec1 .NoChange, ServerFlow.vec0⟩⟩, ?_, ?_⟩
            · exact authorize_custom_concrete_filter_complete srv method plan
                rules caller revision domain1 source target_name filter hstream
                hempty hindex haddr hfilter hcomp
            · exact answerRoom_complete _ _
          | false =>
            obtain ⟨bd, bw, kind, _, _, hkind, _, _, _⟩ :=
              custom_read_kind_total method
            obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
              check_denial_ok domain1 source (hcap source hsourceMem)
            refine ⟨.Ok ⟨ServerFlow.vec1 (.FilterItems filter.key), .Read
                (readInput rules srv.errors kind plan target_name st false
                  (ServerFlow.vec0 : alloc.vec.Vec name.Text) revision.bytes
                  caller.subject_context)⟩, ?_, ?_⟩
            · exact authorize_custom_concrete_filter_read srv method plan rules
                caller revision domain1 source target_name filter st kind
                hstream hempty hindex haddr hfilter hcomp hkind hden
            · exact answerRoom_read _ _ (readInput_room_empty rules srv.errors
                kind plan target_name st false revision.bytes
                caller.subject_context)
      | Wildcard pattern =>
        cases hfilter : method.item_filter with
        | none =>
          by_cases htr : targetIsResource source.target
          · rcases htr with ⟨resource, htarget⟩
            refine ⟨.Ok ⟨ServerFlow.vec1 (.Resolve source.permission.key pattern),
                .Complete ⟨ServerFlow.vec1 .NoChange, ServerFlow.vec0⟩⟩, ?_, ?_⟩
            · exact authorize_custom_wildcard_none_resolve srv method plan rules
                caller revision domain1 source pattern resource hstream hempty
                hindex haddr hfilter htarget
            · exact answerRoom_complete _ _
          · obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
              check_denial_ok domain1 source (hcap source hsourceMem)
            refine ⟨.Err st, ?_, answerRoom_err st⟩
            exact authorize_custom_wildcard_none_denied srv method plan rules
              caller revision domain1 source pattern st hstream hempty hindex
              haddr hfilter htr hden
        | some filter =>
          refine ⟨.Ok ⟨ServerFlow.vec2
              (.FilterParents source.permission.key pattern)
              (.FilterItems filter.key), .Complete
              ⟨ServerFlow.vec1 (.ListRange pattern), ServerFlow.vec0⟩⟩, ?_, ?_⟩
          · exact authorize_custom_wildcard_filter srv method plan rules caller
              revision domain1 source pattern filter hstream hempty hindex haddr
              hfilter
          · exact answerRoom_complete _ _

theorem authorize_without_pending_total
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text)
    (hcap : PlanCheckCap plan)
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hnonemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false) :
    ∃ answer,
      server.Server.authorize_without_pending srv method plan rules caller
        revision domain1 = .ok answer ∧
      AnswerHasRoom answer := by
  cases haddr : method.address with
  | none =>
    obtain ⟨answer, heq, hroom⟩ :=
      authorize_custom_without_pending_total srv method plan rules caller
        revision domain1 hcap hkeyCap
    refine ⟨answer, ?_, hroom⟩
    rw [authorize_without_pending_custom srv method plan rules caller revision
      domain1 haddr]
    exact heq
  | some address =>
    obtain ⟨source, hindex⟩ := index_zero_of_nonempty plan.operation hnonemptyop
    have hsourceMem : source ∈ plan.operation.val :=
      mem_of_index_zero plan.operation source hindex
    let kind := readKindForSpec address.operation
    have hkind : server.read_kind_for address.operation = .ok kind :=
      read_kind_for_exact address.operation
    cases hstream : method.server_streaming with
    | true =>
      refine ⟨.Ok ⟨ServerFlow.vec0, .Complete
          ⟨ServerFlow.vec1 .OpenStream, ServerFlow.vec0⟩⟩, ?_, ?_⟩
      · exact authorize_without_pending_streaming srv method plan rules caller
          revision domain1 address source kind haddr hindex hkind hstream
      · exact answerRoom_complete _ _
    | false =>
      cases hisList : standardOperationIsList address.operation with
      | true =>
        have hlist : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
            address.operation descriptor.Standard.List = .ok true := by
          rw [standardOperationEqList, hisList]
        have heqOut := authorize_without_pending_list srv method plan rules
          caller revision domain1 address source kind haddr hindex hkind
          hstream hlist
        obtain ⟨answer, heq, hroom⟩ :=
          authorize_list_without_pending_total method source domain1 (hcap source hsourceMem)
        refine ⟨answer, ?_, hroom⟩
        rw [heqOut]
        exact heq
      | false =>
        have hlistF : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
            address.operation descriptor.Standard.List = .ok false := by
          rw [standardOperationEqList, hisList]
        cases hsource : source.address with
        | Unbound =>
          obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
            check_denial_ok domain1 source (hcap source hsourceMem)
          refine ⟨.Err st, ?_, answerRoom_err st⟩
          exact authorize_without_pending_unbound srv method plan rules caller
            revision domain1 address source kind st haddr hindex hkind hstream
            hlistF hsource hden
        | Concrete name1 =>
          obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
            check_denial_ok domain1 source (hcap source hsourceMem)
          refine ⟨.Ok ⟨ServerFlow.vec0, .Read
              (readInput rules srv.errors kind plan name1 st true
                (ServerFlow.vec0 : alloc.vec.Vec name.Text) revision.bytes
                caller.subject_context)⟩, ?_, ?_⟩
          · exact authorize_without_pending_concrete srv method plan rules
              caller revision domain1 address source kind name1 st haddr hindex
              hkind hstream hlistF hsource hden
          · exact answerRoom_read _ _ (readInput_room_empty rules srv.errors kind
              plan name1 st true revision.bytes caller.subject_context)
        | Wildcard pattern =>
          have heqOut := authorize_without_pending_wildcard srv method plan
            rules caller revision domain1 address source kind pattern haddr
            hindex hkind hstream hlistF hsource
          obtain ⟨answer, heq, hroom⟩ :=
            authorize_wildcard_without_pending_total srv method source pattern
              domain1 (hcap source hsourceMem)
          refine ⟨answer, ?_, hroom⟩
          rw [heqOut]
          exact heq

theorem authorize_pending_wildcard_total
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (hcap : CheckCap check) :
    ∃ answer,
      server.Server.authorize_pending_wildcard srv method check chosen pattern
        domain1 = .ok answer ∧
      AnswerHasRoom answer := by
  obtain ⟨filterPassed, hsearch, _⟩ :=
    search_filter_check_exact method check
  cases filterPassed with
  | true =>
    by_cases hzero : chosen = usizeZero
    · cases hfilter : method.item_filter with
      | none =>
        refine ⟨.Ok ⟨ServerFlow.vec1 (.FilterParents check.permission.key pattern),
            .Complete ⟨ServerFlow.vec1 (.ListRange pattern), ServerFlow.vec0⟩⟩,
          ?_, ?_⟩
        · exact authorize_pending_wildcard_zero_none srv method check chosen
            pattern domain1 hsearch hzero hfilter
        · exact answerRoom_complete _ _
      | some filter =>
        refine ⟨.Ok ⟨ServerFlow.vec2
            (.FilterParents check.permission.key pattern)
            (.FilterItems filter.key), .Complete
            ⟨ServerFlow.vec1 (.ListRange pattern), ServerFlow.vec0⟩⟩, ?_, ?_⟩
        · exact authorize_pending_wildcard_zero_filter srv method check chosen
            pattern domain1 filter hsearch hzero hfilter
        · exact answerRoom_complete _ _
    · have hnz : true = true → chosen ≠ usizeZero := by
        intro _; exact hzero
      by_cases htr : targetIsResource check.target
      · rcases htr with ⟨resource, htarget⟩
        obtain ⟨bcon, hcontains, _⟩ :=
          AuthzProof.Rpc.contains_rpc_exact method srv.handlers.wildcard_gets
        cases bcon with
        | true =>
          refine ⟨.Ok ⟨ServerFlow.vec1 (.Resolve check.permission.key pattern),
              .Complete ⟨ServerFlow.vec1 .NoChange, ServerFlow.vec0⟩⟩, ?_, ?_⟩
          · exact authorize_pending_wildcard_resource_ok srv method check chosen
              pattern domain1 resource true hsearch hnz htarget hcontains
          · exact answerRoom_complete _ _
        | false =>
          obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
            check_denial_ok domain1 check hcap
          refine ⟨.Err st, ?_, answerRoom_err st⟩
          exact authorize_pending_wildcard_resource_denied srv method check
            chosen pattern domain1 resource true st hsearch hnz
            htarget hcontains hden
      · obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
          check_denial_ok domain1 check hcap
        refine ⟨.Err st, ?_, answerRoom_err st⟩
        exact authorize_pending_wildcard_denied srv method check chosen pattern
          domain1 true st hsearch hnz htr hden
  | false =>
    have hnz : false = true → chosen ≠ usizeZero := by intro h; cases h
    by_cases htr : targetIsResource check.target
    · rcases htr with ⟨resource, htarget⟩
      obtain ⟨bcon, hcontains, _⟩ :=
        AuthzProof.Rpc.contains_rpc_exact method srv.handlers.wildcard_gets
      cases bcon with
      | true =>
        refine ⟨.Ok ⟨ServerFlow.vec1 (.Resolve check.permission.key pattern),
            .Complete ⟨ServerFlow.vec1 .NoChange, ServerFlow.vec0⟩⟩, ?_, ?_⟩
        · exact authorize_pending_wildcard_resource_ok srv method check chosen
            pattern domain1 resource false hsearch hnz htarget hcontains
        · exact answerRoom_complete _ _
      | false =>
        obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
          check_denial_ok domain1 check hcap
        refine ⟨.Err st, ?_, answerRoom_err st⟩
        exact authorize_pending_wildcard_resource_denied srv method check chosen
          pattern domain1 resource false st hsearch hnz htarget
          hcontains hden
    · obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
        check_denial_ok domain1 check hcap
      refine ⟨.Err st, ?_, answerRoom_err st⟩
      exact authorize_pending_wildcard_denied srv method check chosen pattern
        domain1 false st hsearch hnz htr hden


private theorem option_cases {α : Type} (x : Option α) :
    x = none ∨ ∃ a, x = some a := by
  cases x with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

theorem authorize_with_aliases_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result) :
    ∃ answer,
      server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok answer ∧
      AnswerHasRoom answer := by
  obtain ⟨bvalid, hvalidEq, _⟩ :=
    AuthzProof.Alias.valid_for_catalog_iff srv.catalog aliases
  cases bvalid with
  | false =>
    refine ⟨.Err (Handler.unavailable (domainOf srv)), ?_, trivial⟩
    exact authorize_invalid_aliases srv caller call revision aliases hvalidEq
  | true =>
    obtain ⟨lookupResult, hlookupEq, _⟩ :=
      AuthzProof.Lookup.rpc srv.catalog call.rpc
    cases lookupResult with
    | none =>
      obtain ⟨st, hst⟩ :=
        denied_empty_status_ok (domainOf srv) ServerFlow.emptyText keyStatusCap_empty
      refine ⟨.Err st, ?_, trivial⟩
      exact authorize_unknown_rpc srv caller call revision aliases st hvalidEq
        hlookupEq hst
    | some method =>
      cases hdisp : method.disposition with
      | Undeclared =>
        obtain ⟨st, hst⟩ :=
          denied_empty_status_ok (domainOf srv) ServerFlow.emptyText keyStatusCap_empty
        refine ⟨.Err st, ?_, trivial⟩
        exact authorize_undeclared srv caller call revision aliases method st
          hvalidEq hlookupEq hdisp hst
      | Unimplemented =>
        obtain ⟨st, hst⟩ := unimplemented_status_ok (domainOf srv)
        refine ⟨.Err st, ?_, trivial⟩
        exact authorize_unimplemented srv caller call revision aliases method st
          hvalidEq hlookupEq hdisp hst
      | HandlerPolicy policyName =>
        obtain ⟨bcon, hconEq, _⟩ :=
          contains_exact srv.handlers.policies policyName
        cases bcon with
        | false =>
          obtain ⟨st, hst⟩ :=
            denied_empty_status_ok (domainOf srv) ServerFlow.emptyText keyStatusCap_empty
          refine ⟨.Err st, ?_, trivial⟩
          exact authorize_handler_policy_unregistered srv caller call revision
            aliases method policyName st hvalidEq hlookupEq hdisp hconEq hst
        | true =>
          refine ⟨.Ok ⟨ServerFlow.vec1 (.HandlerPolicy policyName),
              .Complete ⟨ServerFlow.vec1 .NoChange, ServerFlow.vec0⟩⟩, ?_, ?_⟩
          · exact authorize_handler_policy_registered srv caller call revision
              aliases method policyName hvalidEq hlookupEq hdisp hconEq
          · exact answerRoom_complete _ _
      | Requirements =>
        let key := methodKeySpec method
        have hkey : server.method_key method = .ok key := method_key_exact method
        obtain ⟨bemptyReq, hemptyReq⟩ := vec_is_empty_exists method.requirements
        cases bemptyReq with
        | true =>
          have hkeyCap := hKeyCap method key hlookupEq hkey
          obtain ⟨st, hst⟩ := denied_empty_status_ok (domainOf srv) key hkeyCap
          refine ⟨.Err st, ?_, trivial⟩
          exact authorize_empty_requirements srv caller call revision aliases
            method key st hvalidEq hlookupEq hdisp hkey hemptyReq hst
        | false =>
          obtain ⟨brev, hrev⟩ : ∃ b,
              core.slice.Slice.is_empty revision.bytes = .ok b := ⟨_, rfl⟩
          cases brev with
          | true =>
            refine ⟨.Err (Handler.unavailable (domainOf srv)), ?_, trivial⟩
            exact authorize_empty_revision srv caller call revision aliases
              method key hvalidEq hlookupEq hdisp hkey hemptyReq hrev
          | false =>
            obtain ⟨grantResult, hgrantEq⟩ := hGrantsTotal method hlookupEq
            cases grantResult with
            | Err err =>
              refine ⟨.Err (Handler.unavailable (domainOf srv)), ?_, trivial⟩
              exact authorize_effective_grants_error srv caller call revision
                aliases method key err hvalidEq hlookupEq hdisp hkey
                hemptyReq hrev hgrantEq
            | Ok rules =>
              obtain ⟨bindResult, hbindEq⟩ := hBindTotal method hlookupEq
              cases bindResult with
              | Err derr =>
                have hkeyCap := hKeyCap method key hlookupEq hkey
                obtain ⟨st, hst⟩ := denied_empty_status_ok (domainOf srv) key hkeyCap
                refine ⟨.Err st, ?_, trivial⟩
                exact authorize_bind_error srv caller call revision aliases
                  method key rules derr st hvalidEq hlookupEq hdisp hkey
                  hemptyReq hrev hgrantEq hbindEq hst
              | Ok plan =>
                have hflow := hFlowCap method key plan hlookupEq hkey hbindEq
                rcases hflow with ⟨hcheckCap, hroom, hbatchCap, hitemCap,
                  hopLen, hkeyCap⟩
                have hcapFlow : FlowCap plan key :=
                  ⟨hcheckCap, hroom, hbatchCap, hitemCap, hopLen, hkeyCap⟩
                obtain ⟨bbatch, hbatchEq⟩ := is_batch_exists method plan
                cases bbatch with
                | true =>
                  have hdispatch := authorize_batch_dispatch srv caller call
                    revision aliases method key rules plan hvalidEq hlookupEq
                    hdisp hkey hemptyReq hrev hgrantEq hbindEq hbatchEq
                  obtain ⟨answer, hbatch, hroomAns⟩ :=
                    authorize_batch_total method plan caller rules srv.errors
                      srv.handlers (domainOf srv) key hkey hcapFlow
                  refine ⟨answer, ?_, hroomAns⟩
                  rw [hdispatch]
                  exact hbatch
                | false =>
                  obtain ⟨bpartial, hpartialEq⟩ := is_partial_exists method plan
                  cases bpartial with
                  | true =>
                    have hdispatch := authorize_partial_dispatch srv caller call
                      revision aliases method key rules plan hvalidEq hlookupEq
                      hdisp hkey hemptyReq hrev hgrantEq hbindEq hbatchEq
                      hpartialEq
                    obtain ⟨answer, hbatch, hroomAns⟩ :=
                      authorize_batch_total method plan caller rules srv.errors
                        srv.handlers (domainOf srv) key hkey hcapFlow
                    refine ⟨answer, ?_, hroomAns⟩
                    rw [hdispatch]
                    exact hbatch
                  | false =>
                    obtain ⟨bopEmpty, hopEmpty⟩ := vec_is_empty_exists plan.operation
                    cases bopEmpty with
                    | true =>
                      obtain ⟨st, hst⟩ := denied_empty_status_ok (domainOf srv)
                        key hkeyCap
                      refine ⟨.Err st, ?_, trivial⟩
                      exact authorize_empty_operation srv caller call revision
                        aliases method key rules plan st hvalidEq hlookupEq
                        hdisp hkey hemptyReq hrev hgrantEq hbindEq hbatchEq
                        hpartialEq hopEmpty hst
                    | false =>
                      have hdenAll : ∀ c ∈ plan.operation.val, ∃ st,
                          server.check_denial (domainOf srv) c = .ok st :=
                        check_denial_for_gate (domainOf srv) plan hcheckCap
                      have hprevPlan : ∀ c ∈ plan.operation.val, ∃ p,
                          server.method_check_preview method c rules srv.errors =
                            .ok p := by
                        intro c _
                        obtain ⟨p, hp, _⟩ :=
                          method_check_preview_exact method c rules srv.errors
                        exact ⟨p, hp⟩
                      cases hfilter : method.item_filter with
                      | none =>
                        obtain ⟨credResult, hcredEq⟩ :=
                          first_bound_credential_denial_total plan caller
                            (domainOf srv) hdenAll
                        cases credResult with
                        | some st =>
                          refine ⟨.Err st, ?_, trivial⟩
                          exact authorize_no_filter_credential_denial srv caller
                            call revision aliases method key rules plan st hvalidEq
                            hlookupEq hdisp hkey hemptyReq hrev hgrantEq
                            hbindEq hbatchEq hpartialEq hopEmpty hfilter hcredEq
                        | none =>
                          obtain ⟨staticResult, hstaticEq⟩ :=
                            first_static_denial_total method plan rules
                              srv.errors (domainOf srv) hdenAll
                          cases staticResult with
                          | some st =>
                            refine ⟨.Err st, ?_, trivial⟩
                            exact authorize_no_filter_static_denial srv caller
                              call revision aliases method key rules plan st
                              hvalidEq hlookupEq hdisp hkey hemptyReq hrev
                              hgrantEq hbindEq hbatchEq hpartialEq hopEmpty
                              hfilter hcredEq hstaticEq
                          | none =>
                            obtain ⟨pendingResult, hpendingEq, hpendingBound⟩ :=
                              pending_index_total method plan rules srv.errors
                            rcases option_cases pendingResult with hnone | ⟨chosen, hsome⟩
                            · rw [hnone] at hpendingEq
                              have hdispatch := authorize_no_filter_pending_none
                                srv caller call revision aliases method key rules
                                plan hvalidEq hlookupEq hdisp hkey hemptyReq hrev
                                hgrantEq hbindEq hbatchEq hpartialEq hopEmpty
                                hfilter hcredEq hstaticEq hpendingEq
                              obtain ⟨answer, hwithout, hroomAns⟩ :=
                                authorize_without_pending_total srv method plan
                                  rules caller revision (domainOf srv) hcheckCap
                                  hkeyCap hopEmpty
                              refine ⟨answer, ?_, hroomAns⟩
                              rw [hdispatch]
                              exact hwithout
                            · have hchosen : chosen.val < plan.operation.val.length :=
                                hpendingBound chosen hsome
                              rw [hsome] at hpendingEq
                              let check : request.Check :=
                                plan.operation.val[chosen.val]'hchosen
                              have hcheckEq : alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexUsizeSlice request.Check)
                                  plan.operation chosen = .ok check := by
                                apply Slice.index_usize_eq_ok_iff.mpr
                                exact ⟨hchosen, rfl⟩
                              have hc : check ∈ plan.operation.val := by
                                simp [check]
                              obtain ⟨shared, hshare, _⟩ :=
                                all_pending_share_target_exact method plan chosen
                                  rules srv.errors hchosen hprevPlan
                              cases haddr : check.address with
                              | Unbound =>
                                obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
                                  check_denial_ok (domainOf srv) check
                                    (hcheckCap check hc)
                                refine ⟨.Err st, ?_, trivial⟩
                                exact authorize_no_filter_pending_unbound srv
                                  caller call revision aliases method key rules
                                  plan chosen check st shared hvalidEq hlookupEq
                                  hdisp hkey hemptyReq hrev hgrantEq hbindEq
                                  hbatchEq hpartialEq hopEmpty hfilter hcredEq
                                  hstaticEq hpendingEq hcheckEq haddr hshare
                                  hden
                              | Concrete name1 =>
                                cases shared with
                                | false =>
                                  obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
                                    check_denial_ok (domainOf srv) check
                                      (hcheckCap check hc)
                                  refine ⟨.Err st, ?_, trivial⟩
                                  exact authorize_no_filter_pending_concrete_denial
                                    srv caller call revision aliases method key
                                    rules plan chosen check name1 st hvalidEq
                                    hlookupEq hdisp hkey hemptyReq hrev hgrantEq
                                    hbindEq hbatchEq hpartialEq hopEmpty hfilter
                                    hcredEq hstaticEq hpendingEq hcheckEq haddr
                                    hshare hden
                                | true =>
                                  obtain ⟨kind, hkind, _⟩ :=
                                    read_kind_for_maybe_custom_exact method
                                  obtain ⟨extra, exp, hextraEq, pkl, hExtraVal⟩ :=
                                    extra_pending_keys_exact method plan chosen
                                      rules srv.errors hchosen hprevPlan
                                  have pklExtra : PendingKeyList
                                      (ExtraPendingAt method chosen rules srv.errors
                                        (plan.operation.val[chosen.val]).address) 0
                                      plan.operation.val extra.val := by
                                    rw [hExtraVal]; exact pkl
                                  obtain ⟨denial, resource, hdenialEq, _, _, _,
                                    _, hresEq, hspec⟩ :=
                                    check_denial_ok (domainOf srv) check
                                      (hcheckCap check hc)
                                  have hspecD : CheckDenialResourceSpec check
                                      denial.resource := by
                                    rw [hresEq]; exact hspec
                                  obtain ⟨disclose, hdiscloseEq, _⟩ :=
                                    may_report_missing_exact srv rules check name1
                                  let read0 := readInput rules srv.errors kind plan
                                    name1 denial disclose extra revision.bytes
                                    caller.subject_context
                                  have hExtraLen : extra.val.length ≤
                                      plan.operation.val.length := by
                                    rw [hExtraVal]
                                    exact PendingKeyList.length_le pkl
                                  have hkeysCap : 1 + extra.val.length <
                                      UScalarTy.Usize.size := by omega
                                  have hpredCap : read0.predicates.val.length +
                                      rules.val.length < UScalarTy.Usize.size := by
                                    have hlen0 : read0.predicates.val.length = 0 := rfl
                                    have hbound := rules.bound
                                    omega
                                  have hevCap : read0.evaluations.val.length +
                                      rules.val.length < UScalarTy.Usize.size := by
                                    have hlen0 : read0.evaluations.val.length = 0 := rfl
                                    have hbound := rules.bound
                                    omega
                                  obtain ⟨breq, outP, outE, hreqEq, _, _, _⟩ :=
                                    require_facts_exact read0 srv.handlers
                                      hkeysCap hpredCap hevCap
                                  let readOut : server.Read :=
                                    { read0 with predicates := outP, evaluations := outE }
                                  have hroom0 : ReadRoom read0 :=
                                    readInput_room_of_pending rules srv.errors kind
                                      plan name1 denial disclose extra
                                      revision.bytes caller.subject_context method
                                      chosen check hchosen hc hspecD pklExtra hroom
                                  have hroomOut : ReadRoom readOut := hroom0
                                  cases breq with
                                  | false =>
                                    have hreqF : server.Read.require_facts read0
                                        srv.handlers = .ok (false, readOut) := by
                                      simpa [readOut] using hreqEq
                                    refine ⟨.Err readOut.denial, ?_, trivial⟩
                                    exact authorize_no_filter_pending_concrete_refuse
                                      srv caller call revision aliases method key
                                      rules plan chosen check name1 kind extra
                                      denial disclose readOut hvalidEq hlookupEq
                                      hdisp hkey hemptyReq hrev hgrantEq hbindEq
                                      hbatchEq hpartialEq hopEmpty hfilter
                                      hcredEq hstaticEq hpendingEq hcheckEq
                                      haddr hshare hkind hextraEq hdenialEq
                                      hdiscloseEq hreqF
                                  | true =>
                                    have hreqT : server.Read.require_facts read0
                                        srv.handlers = .ok (true, readOut) := by
                                      simpa [readOut] using hreqEq
                                    refine ⟨.Ok ⟨ServerFlow.vec1
                                        (.Predicate check.permission.key name1),
                                        .Read readOut⟩, ?_, ?_⟩
                                    · exact authorize_no_filter_pending_concrete_read
                                        srv caller call revision aliases method
                                        key rules plan chosen check name1 kind
                                        extra denial disclose readOut hvalidEq
                                        hlookupEq hdisp hkey hemptyReq hrev
                                        hgrantEq hbindEq hbatchEq hpartialEq
                                        hopEmpty hfilter hcredEq hstaticEq
                                        hpendingEq hcheckEq haddr hshare hkind
                                        hextraEq hdenialEq hdiscloseEq hreqT
                                    · exact answerRoom_read _ _ hroomOut
                              | Wildcard pattern =>
                                have hdispatch :=
                                  authorize_no_filter_pending_wildcard srv caller
                                    call revision aliases method key rules plan
                                    chosen check pattern hvalidEq hlookupEq hdisp
                                    hkey hemptyReq hrev hgrantEq hbindEq hbatchEq
                                    hpartialEq hopEmpty hfilter hcredEq hstaticEq
                                    hpendingEq hcheckEq haddr
                                obtain ⟨answer, hwild, hroomAns⟩ :=
                                  authorize_pending_wildcard_total srv method
                                    check chosen pattern (domainOf srv)
                                    (hcheckCap check hc)
                                refine ⟨answer, ?_, hroomAns⟩
                                rw [hdispatch]
                                exact hwild
                      | some filter =>
                        obtain ⟨bfilter, hfilterContains, _⟩ :=
                          AuthzProof.Rpc.contains_rpc_exact method
                            srv.handlers.item_filters
                        cases bfilter with
                        | false =>
                          obtain ⟨check0, hzeroIdx⟩ :=
                            index_zero_of_nonempty plan.operation hopEmpty
                          have hcheck0Mem : check0 ∈ plan.operation.val :=
                            mem_of_index_zero plan.operation check0 hzeroIdx
                          obtain ⟨st, _, hden0, _, _, _, _, _, _⟩ :=
                            check_denial_ok (domainOf srv) check0
                              (hcheckCap check0 hcheck0Mem)
                          refine ⟨.Err st, ?_, trivial⟩
                          exact authorize_filter_missing_handler srv caller call
                            revision aliases method key rules plan filter check0 st
                            hvalidEq hlookupEq hdisp hkey hemptyReq hrev hgrantEq
                            hbindEq hbatchEq hpartialEq hopEmpty hfilter
                            hfilterContains hzeroIdx hden0
                        | true =>
                          obtain ⟨credResult, hcredEq⟩ :=
                            first_bound_credential_denial_total plan caller
                              (domainOf srv) hdenAll
                          cases credResult with
                          | some st =>
                            refine ⟨.Err st, ?_, trivial⟩
                            exact authorize_filtered_credential_denial srv caller
                              call revision aliases method key rules plan st
                              hvalidEq hlookupEq hdisp hkey hemptyReq hrev
                              hgrantEq hbindEq hbatchEq hpartialEq hopEmpty
                              filter hfilter hfilterContains hcredEq
                          | none =>
                            obtain ⟨staticResult, hstaticEq⟩ :=
                              first_static_denial_total method plan rules
                                srv.errors (domainOf srv) hdenAll
                            cases staticResult with
                            | some st =>
                              refine ⟨.Err st, ?_, trivial⟩
                              exact authorize_filtered_static_denial srv caller
                                call revision aliases method key rules plan st
                                hvalidEq hlookupEq hdisp hkey hemptyReq hrev
                                hgrantEq hbindEq hbatchEq hpartialEq hopEmpty
                                filter hfilter hfilterContains hcredEq hstaticEq
                            | none =>
                              obtain ⟨pendingResult, hpendingEq,
                                hpendingBound⟩ :=
                                pending_index_total method plan rules srv.errors
                              rcases option_cases pendingResult with hnone | ⟨chosen, hsome⟩
                              · rw [hnone] at hpendingEq
                                have hdispatch :=
                                  authorize_filtered_pending_none srv caller call
                                    revision aliases method key rules plan
                                    hvalidEq hlookupEq hdisp hkey hemptyReq hrev
                                    hgrantEq hbindEq hbatchEq hpartialEq
                                    hopEmpty filter hfilter hfilterContains
                                    hcredEq hstaticEq hpendingEq
                                obtain ⟨answer, hwithout, hroomAns⟩ :=
                                  authorize_without_pending_total srv method plan
                                    rules caller revision (domainOf srv) hcheckCap
                                    hkeyCap hopEmpty
                                refine ⟨answer, ?_, hroomAns⟩
                                rw [hdispatch]
                                exact hwithout
                              · have hchosen : chosen.val <
                                    plan.operation.val.length :=
                                  hpendingBound chosen hsome
                                rw [hsome] at hpendingEq
                                let check : request.Check :=
                                  plan.operation.val[chosen.val]'hchosen
                                have hcheckEq : alloc.vec.Vec.index
                                    (core.slice.index.SliceIndexUsizeSlice
                                      request.Check) plan.operation chosen =
                                    .ok check := by
                                  apply Slice.index_usize_eq_ok_iff.mpr
                                  exact ⟨hchosen, rfl⟩
                                have hc : check ∈ plan.operation.val := by
                                  simp [check]
                                obtain ⟨shared, hshare, _⟩ :=
                                  all_pending_share_target_exact method plan
                                    chosen rules srv.errors hchosen hprevPlan
                                cases haddr : check.address with
                                | Unbound =>
                                  obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
                                    check_denial_ok (domainOf srv) check
                                      (hcheckCap check hc)
                                  refine ⟨.Err st, ?_, trivial⟩
                                  exact authorize_filtered_pending_unbound srv
                                    caller call revision aliases method key rules
                                    plan chosen check st shared hvalidEq
                                    hlookupEq hdisp hkey hemptyReq hrev
                                    hgrantEq hbindEq hbatchEq hpartialEq
                                    hopEmpty filter hfilter hfilterContains
                                    hcredEq hstaticEq hpendingEq hcheckEq haddr
                                    hshare hden
                                | Concrete name1 =>
                                  cases shared with
                                  | false =>
                                    obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
                                      check_denial_ok (domainOf srv) check
                                        (hcheckCap check hc)
                                    refine ⟨.Err st, ?_, trivial⟩
                                    exact authorize_filtered_pending_concrete_denial
                                      srv caller call revision aliases method
                                      key rules plan chosen check name1 st
                                      hvalidEq hlookupEq hdisp hkey hemptyReq
                                      hrev hgrantEq hbindEq hbatchEq
                                      hpartialEq hopEmpty filter hfilter
                                      hfilterContains hcredEq hstaticEq
                                      hpendingEq hcheckEq haddr hshare hden
                                  | true =>
                                    obtain ⟨kind, hkind, _⟩ :=
                                      read_kind_for_maybe_custom_exact method
                                    obtain ⟨extra, exp, hextraEq, pkl, hExtraVal⟩ :=
                                      extra_pending_keys_exact method plan chosen
                                        rules srv.errors hchosen hprevPlan
                                    have pklExtra : PendingKeyList
                                        (ExtraPendingAt method chosen rules srv.errors
                                          (plan.operation.val[chosen.val]).address) 0
                                        plan.operation.val extra.val := by
                                      rw [hExtraVal]; exact pkl
                                    obtain ⟨denial, resource, hdenialEq, _, _, _,
                                      _, hresEq, hspec⟩ :=
                                      check_denial_ok (domainOf srv) check
                                        (hcheckCap check hc)
                                    have hspecD : CheckDenialResourceSpec check
                                        denial.resource := by
                                      rw [hresEq]; exact hspec
                                    obtain ⟨disclose, hdiscloseEq, _⟩ :=
                                      may_report_missing_exact srv rules check name1
                                    let read0 := readInput rules srv.errors kind plan
                                      name1 denial disclose extra revision.bytes
                                      caller.subject_context
                                    have hExtraLen : extra.val.length ≤
                                        plan.operation.val.length := by
                                      rw [hExtraVal]
                                      exact PendingKeyList.length_le pkl
                                    have hkeysCap : 1 + extra.val.length <
                                        UScalarTy.Usize.size := by omega
                                    have hpredCap : read0.predicates.val.length +
                                        rules.val.length < UScalarTy.Usize.size := by
                                      have hlen0 : read0.predicates.val.length = 0 := rfl
                                      have hbound := rules.bound
                                      omega
                                    have hevCap : read0.evaluations.val.length +
                                        rules.val.length < UScalarTy.Usize.size := by
                                      have hlen0 : read0.evaluations.val.length = 0 := rfl
                                      have hbound := rules.bound
                                      omega
                                    obtain ⟨breq, outP, outE, hreqEq, _, _, _⟩ :=
                                      require_facts_exact read0 srv.handlers
                                        hkeysCap hpredCap hevCap
                                    let readOut : server.Read :=
                                      { read0 with predicates := outP, evaluations := outE }
                                    have hroom0 : ReadRoom read0 :=
                                      readInput_room_of_pending rules srv.errors kind
                                        plan name1 denial disclose extra
                                        revision.bytes caller.subject_context
                                        method chosen check hchosen hc hspecD pklExtra
                                        hroom
                                    have hroomOut : ReadRoom readOut := hroom0
                                    cases breq with
                                    | false =>
                                      have hreqF : server.Read.require_facts read0
                                          srv.handlers = .ok (false, readOut) := by
                                        simpa [readOut] using hreqEq
                                      refine ⟨.Err readOut.denial, ?_, trivial⟩
                                      exact authorize_filtered_pending_concrete_refuse
                                        srv caller call revision aliases method
                                        key rules plan chosen check name1 kind
                                        extra denial disclose readOut hvalidEq
                                        hlookupEq hdisp hkey hemptyReq hrev
                                        hgrantEq hbindEq hbatchEq hpartialEq
                                        hopEmpty filter hfilter hfilterContains
                                        hcredEq hstaticEq hpendingEq hcheckEq
                                        haddr hshare hkind hextraEq hdenialEq
                                        hdiscloseEq hreqF
                                    | true =>
                                      have hreqT : server.Read.require_facts read0
                                          srv.handlers = .ok (true, readOut) := by
                                        simpa [readOut] using hreqEq
                                      let obs0 := ServerFlow.vec1
                                        (server.Obligation.Predicate
                                          check.permission.key name1)
                                      have hroomObs : obs0.val.length + 1 <
                                          UScalarTy.Usize.size := by
                                        change (1 : Nat) + 1 < UScalarTy.Usize.size
                                        decide
                                      obtain ⟨obligations1, hmaybe⟩ :=
                                        maybe_push_item_filter_total obs0
                                          (some filter) hroomObs
                                      refine ⟨.Ok ⟨obligations1, .Read readOut⟩,
                                        ?_, ?_⟩
                                      · exact authorize_filtered_pending_concrete_read
                                          srv caller call revision aliases method
                                          key rules plan chosen check name1 kind
                                          extra obligations1 denial disclose readOut
                                          hvalidEq hlookupEq hdisp hkey hemptyReq
                                          hrev hgrantEq hbindEq hbatchEq
                                          hpartialEq hopEmpty filter hfilter
                                          hfilterContains hcredEq hstaticEq
                                          hpendingEq hcheckEq haddr hshare hkind
                                          hextraEq hdenialEq hdiscloseEq hmaybe
                                          hreqT
                                      · exact answerRoom_read _ _ hroomOut
                                | Wildcard pattern =>
                                  have hdispatch :=
                                    authorize_filtered_pending_wildcard srv caller
                                      call revision aliases method key rules plan
                                      chosen check pattern hvalidEq hlookupEq
                                      hdisp hkey hemptyReq hrev hgrantEq
                                      hbindEq hbatchEq hpartialEq hopEmpty
                                      filter hfilter hfilterContains hcredEq
                                      hstaticEq hpendingEq hcheckEq haddr
                                  obtain ⟨answer, hwild, hroomAns⟩ :=
                                    authorize_pending_wildcard_total srv method
                                      check chosen pattern (domainOf srv)
                                      (hcheckCap check hc)
                                  refine ⟨answer, ?_, hroomAns⟩
                                  rw [hdispatch]
                                  exact hwild


theorem answer_finish_total (answer : core.result.Result server.Proceed server.Status)
    (ansRoom : AnswerHasRoom answer) (o : server.Observation)
    (p : server.Proceed) (hAns : answer = .Ok p) (d : server.Read)
    (hstep : p.next = server.Step.Read d) :
    ∃ fin, server.Read.finish d o = .ok fin := by
  cases answer with
  | Err st => cases hAns
  | Ok p' =>
    injection hAns with hp
    subst p'
    have hroomD : ReadRoom d := ansRoom d hstep
    exact finish_total d o hroomD

theorem authorize_with_aliases_finish_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (o : server.Observation)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result) :
    ∃ answer,
      server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    authorize_with_aliases_total srv caller call revision aliases hKeyCap
      hFlowCap hGrantsTotal hBindTotal
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_total answer hroom o p hp d hd

theorem authorize_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  exact authorize_with_aliases_total srv caller call revision
    (⟨[], by decide⟩ : Slice alias.Alias) hKeyCap hFlowCap hGrantsTotal
    hBindTotal

theorem authorize_finish_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (o : server.Observation)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    authorize_total srv caller call revision hKeyCap hFlowCap hGrantsTotal
      hBindTotal
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_total answer hroom o p hp d hd

end AuthzProof.ServerComposition
