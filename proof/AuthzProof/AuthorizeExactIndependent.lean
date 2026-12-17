module
public import AuthzProof.AuthorizeBoundsExact
public import AuthzProof.BatchExact

/-! Independent formulation of the exact authorization characterization in
    which the batch dispatch branches use `BatchSuccessSpec` /
    `BatchRefusalSpec` from `BatchExact` instead of the generated
    `server.authorize_batch` equality.  All other branch structure is kept
    unchanged from `AuthorizeExact`. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.AuthorizeExactIndependent

open AuthzProof
open AuthzProof.AuthorizeExact
open AuthzProof.BatchExact
open AuthzProof.ServerComposition
open AuthzProof.ServerFlow
open AuthzProof.ServerCapacity
open AuthzProof.ServerHelpers

-- Generated batch dispatch results characterized by the independent specs.

theorem authorize_batch_success_iff
    (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain : name.Text)
    (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan (methodKeySpec method))
    (hitemCap : PlanItemCap plan (methodKeySpec method))
    (p : server.Proceed) :
    server.authorize_batch method plan caller rules errors handlers domain =
        .ok (.Ok p) ↔
      BatchSuccessSpec method plan caller rules errors handlers domain
        (methodKeySpec method) p := by
  have h := BatchExact.authorize_batch_exact method plan caller rules errors
    handlers domain hcheck hbatchCap hitemCap (.Ok p)
  simpa [BatchOutcomeSpec] using h

theorem authorize_batch_refusal_iff
    (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain : name.Text)
    (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan (methodKeySpec method))
    (hitemCap : PlanItemCap plan (methodKeySpec method))
    (st : server.Status) :
    server.authorize_batch method plan caller rules errors handlers domain =
        .ok (.Err st) ↔
      BatchRefusalSpec method plan caller rules errors handlers domain
        (methodKeySpec method) st := by
  have h := BatchExact.authorize_batch_exact method plan caller rules errors
    handlers domain hcheck hbatchCap hitemCap (.Err st)
  simpa [BatchOutcomeSpec] using h

theorem authorize_batch_success_iff_flowCap
    (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain : name.Text)
    (hcap : FlowCap plan (methodKeySpec method))
    (p : server.Proceed) :
    server.authorize_batch method plan caller rules errors handlers domain =
        .ok (.Ok p) ↔
      BatchSuccessSpec method plan caller rules errors handlers domain
        (methodKeySpec method) p :=
  authorize_batch_success_iff method plan caller rules errors handlers domain
    hcap.1 hcap.2.2.1 hcap.2.2.2.1 p

theorem authorize_batch_refusal_iff_flowCap
    (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain : name.Text)
    (hcap : FlowCap plan (methodKeySpec method))
    (st : server.Status) :
    server.authorize_batch method plan caller rules errors handlers domain =
        .ok (.Err st) ↔
      BatchRefusalSpec method plan caller rules errors handlers domain
        (methodKeySpec method) st :=
  authorize_batch_refusal_iff method plan caller rules errors handlers domain
    hcap.1 hcap.2.2.1 hcap.2.2.2.1 st

theorem authorize_batch_success_iff_planBound
    (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain : name.Text)
    (hbound : PlanBound plan (methodKeySpec method))
    (p : server.Proceed) :
    server.authorize_batch method plan caller rules errors handlers domain =
        .ok (.Ok p) ↔
      BatchSuccessSpec method plan caller rules errors handlers domain
        (methodKeySpec method) p :=
  authorize_batch_success_iff_flowCap method plan caller rules errors handlers
    domain (flowCap_of_planBound hbound) p

theorem authorize_batch_refusal_iff_planBound
    (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers)
    (domain : name.Text)
    (hbound : PlanBound plan (methodKeySpec method))
    (st : server.Status) :
    server.authorize_batch method plan caller rules errors handlers domain =
        .ok (.Err st) ↔
      BatchRefusalSpec method plan caller rules errors handlers domain
        (methodKeySpec method) st :=
  authorize_batch_refusal_iff_flowCap method plan caller rules errors handlers
    domain (flowCap_of_planBound hbound) st

-- Independent dispatch and authorization predicates.

def BatchDispatchSuccessIndependent (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : alloc.vec.Vec policy.Rule) (domain1 : name.Text)
    (p : server.Proceed) : Prop :=
  (IsBatchP method plan ∨ IsPartialP method plan) ∧
    BatchSuccessSpec method plan caller (alloc.vec.Vec.deref rules)
      srv.errors srv.handlers domain1 (methodKeySpec method) p

def BatchDispatchRefusalIndependent (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : alloc.vec.Vec policy.Rule) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  (IsBatchP method plan ∨ IsPartialP method plan) ∧
    BatchRefusalSpec method plan caller (alloc.vec.Vec.deref rules)
      srv.errors srv.handlers domain1 (methodKeySpec method) st

def RequirementsAfterBindRefusalIndependent (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (st : server.Status) : Prop :=
  BatchDispatchRefusalIndependent srv method plan caller rules domain1 st ∨
    RequirementsNonBatchRefusal srv method plan rules caller revision domain1 st

def RequirementsAfterGrantsRefusalIndependent (srv : server.Server)
    (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (rules : alloc.vec.Vec policy.Rule) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  ((∃ derr : request.DecodeError,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Err derr)) ∧
    DeniedKeyEmpty domain1 (methodKeySpec method) st) ∨
    ∃ plan : request.Plan,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) ∧
      RequirementsAfterBindRefusalIndependent srv method plan rules caller
        revision domain1 st

def RequirementsAfterRevisionRefusalIndependent (srv : server.Server)
    (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (domain1 : name.Text) (st : server.Status) : Prop :=
  (∃ err : policy.expand.PolicyError,
      policy.expand.effective_grants srv.catalog srv.policy caller
          srv.projection = .ok (.Err err) ∧
        UnavailableFields domain1 st) ∨
    ∃ rules : alloc.vec.Vec policy.Rule,
      policy.expand.effective_grants srv.catalog srv.policy caller
          srv.projection = .ok (.Ok rules) ∧
        RequirementsAfterGrantsRefusalIndependent srv method caller call
          revision aliases rules domain1 st

def RequirementsDispositionRefusalIndependent (srv : server.Server)
    (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (domain1 : name.Text) (st : server.Status) : Prop :=
  (alloc.vec.Vec.is_empty method.requirements = .ok true ∧
      DeniedKeyEmpty domain1 (methodKeySpec method) st) ∨
    (alloc.vec.Vec.is_empty method.requirements = .ok false ∧
      ((core.slice.Slice.is_empty revision.bytes = .ok true ∧
          UnavailableFields domain1 st) ∨
        (core.slice.Slice.is_empty revision.bytes = .ok false ∧
          RequirementsAfterRevisionRefusalIndependent srv method caller call
            revision aliases domain1 st)))

def AuthorizeRefusalIndependent (srv : server.Server)
    (caller : server.Caller) (call : request.Call) (revision : Str)
    (aliases : Slice alias.Alias) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  (¬ AliasesValid srv.catalog aliases ∧ UnavailableFields domain1 st) ∨
    (AliasesValid srv.catalog aliases ∧
      ((RpcAbsent srv.catalog call.rpc ∧ DeniedEmpty domain1 st) ∨
        ∃ method : descriptor.Method,
          RpcFirst srv.catalog call.rpc method ∧
            match method.disposition with
            | .Undeclared => DeniedEmpty domain1 st
            | .Unimplemented => UnimplementedFields domain1 st
            | .HandlerPolicy policyName =>
                ¬ ContainsText srv.handlers.policies policyName ∧
                  DeniedEmpty domain1 st
            | .Requirements =>
                RequirementsDispositionRefusalIndependent srv method caller
                  call revision aliases domain1 st))

def AuthorizeSuccessIndependent (srv : server.Server)
    (caller : server.Caller) (call : request.Call) (revision : Str)
    (aliases : Slice alias.Alias) (p : server.Proceed) : Prop :=
  AliasesValid srv.catalog aliases ∧
    ∃ method : descriptor.Method,
      RpcFirst srv.catalog call.rpc method ∧
        match method.disposition with
        | .HandlerPolicy policyName =>
            ContainsText srv.handlers.policies policyName ∧
              p = proceedComplete1 (.HandlerPolicy policyName) .NoChange
        | .Requirements =>
            ∃ rules : alloc.vec.Vec policy.Rule,
              policy.expand.effective_grants srv.catalog srv.policy caller
                  srv.projection = .ok (.Ok rules) ∧
                ∃ plan : request.Plan,
                  request.bind_with_aliases srv.catalog.schema method call.body
                      aliases = .ok (.Ok plan) ∧
                    alloc.vec.Vec.is_empty method.requirements = .ok false ∧
                    core.slice.Slice.is_empty revision.bytes = .ok false ∧
                    (BatchDispatchSuccessIndependent srv method plan caller
                        rules (ServerFlow.domainOf srv) p ∨
                      RequirementsNonBatchSuccess srv method plan rules caller
                        revision (ServerFlow.domainOf srv) p)
        | .Undeclared => False
        | .Unimplemented => False

-- Per-plan capacity bundle needed to rewrite a batch dispatch branch.

def BatchPlanCaps (method : descriptor.Method) (plan : request.Plan) : Prop :=
  PlanCheckCap plan ∧
    BatchDenialCap plan (methodKeySpec method) ∧
    PlanItemCap plan (methodKeySpec method)

def MethodBatchCaps (srv : server.Server) (call : request.Call)
    (aliases : Slice alias.Alias) (method : descriptor.Method) : Prop :=
  ∀ plan : request.Plan,
    request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan) →
    BatchPlanCaps method plan

-- Equivalences between original and independent predicates.

theorem batch_dispatch_success_iff
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : alloc.vec.Vec policy.Rule)
    (domain1 : name.Text)
    (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan (methodKeySpec method))
    (hitemCap : PlanItemCap plan (methodKeySpec method))
    (p : server.Proceed) :
    BatchDispatchSuccess srv method plan caller rules domain1 p ↔
      BatchDispatchSuccessIndependent srv method plan caller rules domain1 p := by
  unfold BatchDispatchSuccess BatchDispatchSuccessIndependent
  constructor
  · rintro ⟨his, hok⟩
    exact ⟨his, (authorize_batch_success_iff method plan caller
      (alloc.vec.Vec.deref rules) srv.errors srv.handlers domain1
      hcheck hbatchCap hitemCap p).mp hok⟩
  · rintro ⟨his, hspec⟩
    exact ⟨his, (authorize_batch_success_iff method plan caller
      (alloc.vec.Vec.deref rules) srv.errors srv.handlers domain1
      hcheck hbatchCap hitemCap p).mpr hspec⟩

theorem batch_dispatch_refusal_iff
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : alloc.vec.Vec policy.Rule)
    (domain1 : name.Text)
    (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan (methodKeySpec method))
    (hitemCap : PlanItemCap plan (methodKeySpec method))
    (st : server.Status) :
    BatchDispatchRefusal srv method plan caller rules domain1 st ↔
      BatchDispatchRefusalIndependent srv method plan caller rules domain1 st := by
  unfold BatchDispatchRefusal BatchDispatchRefusalIndependent
  constructor
  · rintro ⟨his, hok⟩
    exact ⟨his, (authorize_batch_refusal_iff method plan caller
      (alloc.vec.Vec.deref rules) srv.errors srv.handlers domain1
      hcheck hbatchCap hitemCap st).mp hok⟩
  · rintro ⟨his, hspec⟩
    exact ⟨his, (authorize_batch_refusal_iff method plan caller
      (alloc.vec.Vec.deref rules) srv.errors srv.handlers domain1
      hcheck hbatchCap hitemCap st).mpr hspec⟩

theorem requirements_after_bind_refusal_iff
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (st : server.Status)
    (hcheck : PlanCheckCap plan)
    (hbatchCap : BatchDenialCap plan (methodKeySpec method))
    (hitemCap : PlanItemCap plan (methodKeySpec method)) :
    RequirementsAfterBindRefusal srv method plan rules caller revision domain1 st ↔
      RequirementsAfterBindRefusalIndependent srv method plan rules caller
        revision domain1 st := by
  unfold RequirementsAfterBindRefusal RequirementsAfterBindRefusalIndependent
  constructor
  · rintro (h | h)
    · exact Or.inl ((batch_dispatch_refusal_iff srv method plan caller rules
        domain1 hcheck hbatchCap hitemCap st).mp h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ((batch_dispatch_refusal_iff srv method plan caller rules
        domain1 hcheck hbatchCap hitemCap st).mpr h)
    · exact Or.inr h

theorem requirements_after_grants_refusal_iff
    (srv : server.Server) (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (rules : alloc.vec.Vec policy.Rule) (domain1 : name.Text)
    (st : server.Status)
    (hPlanCaps : ∀ plan : request.Plan,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) →
      PlanCheckCap plan ∧
        BatchDenialCap plan (methodKeySpec method) ∧
        PlanItemCap plan (methodKeySpec method)) :
    RequirementsAfterGrantsRefusal srv method caller call revision aliases
        rules domain1 st ↔
      RequirementsAfterGrantsRefusalIndependent srv method caller call revision
        aliases rules domain1 st := by
  unfold RequirementsAfterGrantsRefusal RequirementsAfterGrantsRefusalIndependent
  constructor
  · rintro (⟨herr, hden⟩ | ⟨plan, hbind, hrel⟩)
    · exact Or.inl ⟨herr, hden⟩
    · rcases hPlanCaps plan hbind with ⟨hc, hb, hi⟩
      exact Or.inr ⟨plan, hbind,
        (requirements_after_bind_refusal_iff srv method plan rules caller
          revision domain1 st hc hb hi).mp hrel⟩
  · rintro (⟨herr, hden⟩ | ⟨plan, hbind, hrel⟩)
    · exact Or.inl ⟨herr, hden⟩
    · rcases hPlanCaps plan hbind with ⟨hc, hb, hi⟩
      exact Or.inr ⟨plan, hbind,
        (requirements_after_bind_refusal_iff srv method plan rules caller
          revision domain1 st hc hb hi).mpr hrel⟩

theorem requirements_after_revision_refusal_iff
    (srv : server.Server) (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (domain1 : name.Text) (st : server.Status)
    (hPlanCaps : ∀ plan : request.Plan,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) →
      PlanCheckCap plan ∧
        BatchDenialCap plan (methodKeySpec method) ∧
        PlanItemCap plan (methodKeySpec method)) :
    RequirementsAfterRevisionRefusal srv method caller call revision aliases
        domain1 st ↔
      RequirementsAfterRevisionRefusalIndependent srv method caller call
        revision aliases domain1 st := by
  unfold RequirementsAfterRevisionRefusal
    RequirementsAfterRevisionRefusalIndependent
  constructor
  · rintro (⟨err, hgrant, hunavail⟩ | ⟨rules, hgrant, hrel⟩)
    · exact Or.inl ⟨err, hgrant, hunavail⟩
    · exact Or.inr ⟨rules, hgrant,
        (requirements_after_grants_refusal_iff srv method caller call revision
          aliases rules domain1 st hPlanCaps).mp hrel⟩
  · rintro (⟨err, hgrant, hunavail⟩ | ⟨rules, hgrant, hrel⟩)
    · exact Or.inl ⟨err, hgrant, hunavail⟩
    · exact Or.inr ⟨rules, hgrant,
        (requirements_after_grants_refusal_iff srv method caller call revision
          aliases rules domain1 st hPlanCaps).mpr hrel⟩

theorem requirements_disposition_refusal_iff
    (srv : server.Server) (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (domain1 : name.Text) (st : server.Status)
    (hPlanCaps : ∀ plan : request.Plan,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) →
      PlanCheckCap plan ∧
        BatchDenialCap plan (methodKeySpec method) ∧
        PlanItemCap plan (methodKeySpec method)) :
    RequirementsDispositionRefusal srv method caller call revision aliases
        domain1 st ↔
      RequirementsDispositionRefusalIndependent srv method caller call revision
        aliases domain1 st := by
  unfold RequirementsDispositionRefusal
    RequirementsDispositionRefusalIndependent
  constructor
  · rintro (⟨hempty, hden⟩ | ⟨hempty, hrest⟩)
    · exact Or.inl ⟨hempty, hden⟩
    · refine Or.inr ⟨hempty, ?_⟩
      rcases hrest with ⟨hrev, hunavail⟩ | ⟨hrev, hrel⟩
      · exact Or.inl ⟨hrev, hunavail⟩
      · exact Or.inr ⟨hrev,
          (requirements_after_revision_refusal_iff srv method caller call
            revision aliases domain1 st hPlanCaps).mp hrel⟩
  · rintro (⟨hempty, hden⟩ | ⟨hempty, hrest⟩)
    · exact Or.inl ⟨hempty, hden⟩
    · refine Or.inr ⟨hempty, ?_⟩
      rcases hrest with ⟨hrev, hunavail⟩ | ⟨hrev, hrel⟩
      · exact Or.inl ⟨hrev, hunavail⟩
      · exact Or.inr ⟨hrev,
          (requirements_after_revision_refusal_iff srv method caller call
            revision aliases domain1 st hPlanCaps).mpr hrel⟩

theorem authorize_refusal_iff
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (domain1 : name.Text)
    (st : server.Status)
    (hMethodCaps : ∀ method : descriptor.Method,
      RpcFirst srv.catalog call.rpc method →
      MethodBatchCaps srv call aliases method) :
    AuthorizeRefusal srv caller call revision aliases domain1 st ↔
      AuthorizeRefusalIndependent srv caller call revision aliases domain1 st := by
  unfold AuthorizeRefusal AuthorizeRefusalIndependent
  constructor
  · rintro (hinvalid | ⟨hvalid, habsent | ⟨method, hmeth, hdisp⟩⟩)
    · exact Or.inl hinvalid
    · exact Or.inr ⟨hvalid, Or.inl habsent⟩
    · refine Or.inr ⟨hvalid, Or.inr ⟨method, hmeth, ?_⟩⟩
      cases hdis : method.disposition with
      | Undeclared => simpa [hdis] using hdisp
      | Unimplemented => simpa [hdis] using hdisp
      | HandlerPolicy policyName => simpa [hdis] using hdisp
      | Requirements =>
        simp only [hdis] at hdisp ⊢
        exact (requirements_disposition_refusal_iff srv method caller call
          revision aliases domain1 st (hMethodCaps method hmeth)).mp hdisp
  · rintro (hinvalid | ⟨hvalid, habsent | ⟨method, hmeth, hdisp⟩⟩)
    · exact Or.inl hinvalid
    · exact Or.inr ⟨hvalid, Or.inl habsent⟩
    · refine Or.inr ⟨hvalid, Or.inr ⟨method, hmeth, ?_⟩⟩
      cases hdis : method.disposition with
      | Undeclared => simpa [hdis] using hdisp
      | Unimplemented => simpa [hdis] using hdisp
      | HandlerPolicy policyName => simpa [hdis] using hdisp
      | Requirements =>
        simp only [hdis] at hdisp ⊢
        exact (requirements_disposition_refusal_iff srv method caller call
          revision aliases domain1 st (hMethodCaps method hmeth)).mpr hdisp

theorem authorize_success_iff
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (p : server.Proceed)
    (hMethodCaps : ∀ method : descriptor.Method,
      RpcFirst srv.catalog call.rpc method →
      MethodBatchCaps srv call aliases method) :
    AuthorizeSuccess srv caller call revision aliases p ↔
      AuthorizeSuccessIndependent srv caller call revision aliases p := by
  unfold AuthorizeSuccess AuthorizeSuccessIndependent
  constructor
  · rintro ⟨hvalid, method, hmeth, hdisp⟩
    refine ⟨hvalid, method, hmeth, ?_⟩
    cases hdis : method.disposition with
    | Undeclared => simp [hdis] at hdisp
    | Unimplemented => simp [hdis] at hdisp
    | HandlerPolicy policyName => simpa [hdis] using hdisp
    | Requirements =>
      simp only [hdis] at hdisp ⊢
      rcases hdisp with ⟨rules, hgrant, plan, hbind, hreq, hrev, hrel⟩
      refine ⟨rules, hgrant, plan, hbind, hreq, hrev, ?_⟩
      rcases hrel with hbatch | hnb
      · rcases hMethodCaps method hmeth plan hbind with ⟨hc, hb, hi⟩
        exact Or.inl ((batch_dispatch_success_iff srv method plan caller rules
          (ServerFlow.domainOf srv) hc hb hi p).mp hbatch)
      · exact Or.inr hnb
  · rintro ⟨hvalid, method, hmeth, hdisp⟩
    refine ⟨hvalid, method, hmeth, ?_⟩
    cases hdis : method.disposition with
    | Undeclared => simp [hdis] at hdisp
    | Unimplemented => simp [hdis] at hdisp
    | HandlerPolicy policyName => simpa [hdis] using hdisp
    | Requirements =>
      simp only [hdis] at hdisp ⊢
      rcases hdisp with ⟨rules, hgrant, plan, hbind, hreq, hrev, hrel⟩
      refine ⟨rules, hgrant, plan, hbind, hreq, hrev, ?_⟩
      rcases hrel with hbatch | hnb
      · rcases hMethodCaps method hmeth plan hbind with ⟨hc, hb, hi⟩
        exact Or.inl ((batch_dispatch_success_iff srv method plan caller rules
          (ServerFlow.domainOf srv) hc hb hi p).mpr hbatch)
      · exact Or.inr hnb

-- Capacity discharge for the per-method bind paths.

theorem method_batch_caps_of_flowCap
    (srv : server.Server) (call : request.Call) (aliases : Slice alias.Alias)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (method : descriptor.Method) (hmeth : RpcFirst srv.catalog call.rpc method) :
    MethodBatchCaps srv call aliases method := by
  intro plan hbind
  have hlookup : descriptor.Catalog.lookup srv.catalog call.rpc =
      .ok (some method) :=
    (lookup_some_iff srv.catalog call.rpc method).mpr hmeth
  have hkey : server.method_key method = .ok (methodKeySpec method) :=
    method_key_exact method
  have hflow := hFlowCap method (methodKeySpec method) plan hlookup hkey hbind
  exact ⟨hflow.1, hflow.2.2.1, hflow.2.2.2.1⟩

theorem method_batch_caps_of_planBound
    (srv : server.Server) (call : request.Call) (aliases : Slice alias.Alias)
    (hPlanBound : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → PlanBound plan key)
    (method : descriptor.Method) (hmeth : RpcFirst srv.catalog call.rpc method) :
    MethodBatchCaps srv call aliases method := by
  intro plan hbind
  have hlookup : descriptor.Catalog.lookup srv.catalog call.rpc =
      .ok (some method) :=
    (lookup_some_iff srv.catalog call.rpc method).mpr hmeth
  have hkey : server.method_key method = .ok (methodKeySpec method) :=
    method_key_exact method
  have hflow := ServerCapacity.flowCap_of_planBound
    (hPlanBound method (methodKeySpec method) plan hlookup hkey hbind)
  exact ⟨hflow.1, hflow.2.2.1, hflow.2.2.2.1⟩

-- Top-level independent exactness theorems.

theorem authorize_with_aliases_exact_independent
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
        aliases = .ok result)
    (r : core.result.Result server.Proceed server.Status) :
    (server.Server.authorize_with_aliases srv caller call revision aliases = .ok r) ↔
      match r with
      | .Err st =>
          AuthorizeRefusalIndependent srv caller call revision aliases
            (ServerFlow.domainOf srv) st
      | .Ok p => AuthorizeSuccessIndependent srv caller call revision aliases p := by
  have hMethodCaps := method_batch_caps_of_flowCap srv call aliases hFlowCap
  cases r with
  | Err st =>
    have hbase := AuthorizeExact.authorize_with_aliases_exact srv caller call
      revision aliases hKeyCap hFlowCap hGrantsTotal hBindTotal (.Err st)
    exact hbase.trans (authorize_refusal_iff srv caller call revision aliases
      (ServerFlow.domainOf srv) st hMethodCaps)
  | Ok p =>
    have hbase := AuthorizeExact.authorize_with_aliases_exact srv caller call
      revision aliases hKeyCap hFlowCap hGrantsTotal hBindTotal (.Ok p)
    exact hbase.trans (authorize_success_iff srv caller call revision aliases p
      hMethodCaps)

theorem authorize_with_aliases_exact_of_bounds_independent
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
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
        .ok (.Ok plan) → ServerCapacity.PlanBound plan key)
    (r : core.result.Result server.Proceed server.Status) :
    (server.Server.authorize_with_aliases srv caller call revision aliases = .ok r) ↔
      match r with
      | .Err st =>
          AuthorizeRefusalIndependent srv caller call revision aliases
            (ServerFlow.domainOf srv) st
      | .Ok p => AuthorizeSuccessIndependent srv caller call revision aliases p := by
  have hMethodCaps := method_batch_caps_of_planBound srv call aliases hPlanBound
  cases r with
  | Err st =>
    have hbase := AuthorizeBoundsExact.authorize_with_aliases_exact_of_bounds
      srv caller call revision aliases bound hGrantsTotal hBindTotal hPlanBound
      (.Err st)
    exact hbase.trans (authorize_refusal_iff srv caller call revision aliases
      (ServerFlow.domainOf srv) st hMethodCaps)
  | Ok p =>
    have hbase := AuthorizeBoundsExact.authorize_with_aliases_exact_of_bounds
      srv caller call revision aliases bound hGrantsTotal hBindTotal hPlanBound
      (.Ok p)
    exact hbase.trans (authorize_success_iff srv caller call revision aliases p
      hMethodCaps)

theorem authorize_with_aliases_exact_of_structural_independent
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (hstruct : CatalogSize.StructuralCatalogBound srv.catalog)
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
        .ok (.Ok plan) → ServerCapacity.PlanBound plan key)
    (r : core.result.Result server.Proceed server.Status) :
    (server.Server.authorize_with_aliases srv caller call revision aliases = .ok r) ↔
      match r with
      | .Err st =>
          AuthorizeRefusalIndependent srv caller call revision aliases
            (ServerFlow.domainOf srv) st
      | .Ok p => AuthorizeSuccessIndependent srv caller call revision aliases p :=
  authorize_with_aliases_exact_of_bounds_independent srv caller call revision
    aliases (CatalogSize.catalogBound_of_structural hstruct) hGrantsTotal
    hBindTotal hPlanBound r

theorem authorize_exact_independent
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
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result)
    (r : core.result.Result server.Proceed server.Status) :
    (server.Server.authorize srv caller call revision = .ok r) ↔
      match r with
      | .Err st =>
          AuthorizeRefusalIndependent srv caller call revision
            (⟨[], by decide⟩ : Slice alias.Alias) (ServerFlow.domainOf srv) st
      | .Ok p =>
          AuthorizeSuccessIndependent srv caller call revision
            (⟨[], by decide⟩ : Slice alias.Alias) p := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  exact authorize_with_aliases_exact_independent srv caller call revision
    (⟨[], by decide⟩ : Slice alias.Alias) hKeyCap hFlowCap hGrantsTotal
    hBindTotal r

theorem authorize_exact_of_bounds_independent
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str)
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
      ServerCapacity.PlanBound plan key)
    (r : core.result.Result server.Proceed server.Status) :
    (server.Server.authorize srv caller call revision = .ok r) ↔
      match r with
      | .Err st =>
          AuthorizeRefusalIndependent srv caller call revision
            (⟨[], by decide⟩ : Slice alias.Alias) (ServerFlow.domainOf srv) st
      | .Ok p =>
          AuthorizeSuccessIndependent srv caller call revision
            (⟨[], by decide⟩ : Slice alias.Alias) p := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  exact authorize_with_aliases_exact_of_bounds_independent srv caller call
    revision (⟨[], by decide⟩ : Slice alias.Alias) bound hGrantsTotal
    hBindTotal hPlanBound r

end AuthzProof.AuthorizeExactIndependent
