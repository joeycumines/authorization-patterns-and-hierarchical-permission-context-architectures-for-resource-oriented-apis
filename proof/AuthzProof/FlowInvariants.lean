module
public import AuthzProof.ServerComposition
public import AuthzProof.Resolver
public import AuthzProof.Ceiling
public import AuthzProof.Admission
public import AuthzProof.Authoring
public import AuthzProof.Expansion
public import AuthzProof.Assignments
public import AuthzProof.Storage
public import AuthzProof.Service
public import AuthzProof.ServerCapacity
public import AuthzProof.ResolverPrivacy

/-! Connect the characterized helper/flow laws to the policy-resolution
    invariants already proved for catalogs, ceilings and effective grants. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FlowInvariants

open AuthzProof
open AuthzProof.ServerComposition
open AuthzProof.ReadFinish
open AuthzProof.ServerHelpers

theorem admission_resourceLaw (c : descriptor.Catalog) :
    Admission.ResourceLaw c := by
  intro s
  obtain ⟨b, hb, hiff⟩ := AuthzProof.Hierarchy.catalog_is_resource c s
  refine ⟨b, hb, ?_⟩
  simpa [Admission.Resource, AuthzProof.Hierarchy.IsResource,
    AuthzProof.Hierarchy.HasResourceAt] using hiff

theorem expansion_reachability : Expansion.Reachability := by
  intro k s
  obtain ⟨b, hb, hiff⟩ := AuthzProof.Hierarchy.key_reaches k s
  exact ⟨b, hb, hiff⟩

theorem ceiling_limitLaw (dns : name.Text → Prop) (law : Ceiling.ServiceLaw dns)
    (bound : ∀ s, dns s → s.val.length ≤ 253)
    (valid : ∀ s, dns s → Utf8Valid s.val) :
    Admission.LimitLaw (Ceiling.Valid dns) := by
  intro limit
  obtain ⟨r, hvalidate, hok, herr⟩ :=
    Ceiling.validate dns law bound valid limit
  by_cases hv : Ceiling.Valid dns limit
  · have hr : r = .Ok () := hok.mpr hv
    rw [hr] at hvalidate
    refine Exact.of_result hvalidate ?_
    intro y
    cases y with
    | Ok u => cases u; simp [Check, hv]
    | Err e => simp [Check, hv]
  · have hr : r = .Err .InvalidResourceType := herr.mpr hv
    rw [hr] at hvalidate
    refine Exact.of_result hvalidate ?_
    intro y
    cases y with
    | Ok u => cases u; simp [Check, hv]
    | Err e => simp [Check, hv]

theorem effective_grants_exact (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c)
    (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability)
    (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection)
    (hpriv : Assignments.NoPrivacyMark c p caller)
    (hcaller : Resolver.NoCallerPrivacy c p caller mode)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    Exact (policy.expand.effective_grants c p caller mode)
      (Resolver.Meaning valid c p caller mode) := by
  exact Resolver.effective limit resource bound reach p caller mode hpriv hcaller stored provided

theorem effective_grants_total (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c)
    (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability)
    (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection)
    (hpriv : Assignments.NoPrivacyMark c p caller)
    (hcaller : Resolver.NoCallerPrivacy c p caller mode)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result, policy.expand.effective_grants c p caller mode = .ok result := by
  exact (effective_grants_exact valid limit resource bound reach p caller mode
    hpriv stored provided).total


private theorem intercalate_dot_ascii (parts : List (List Std.U8))
    (hparts : ∀ part ∈ parts, ∀ b ∈ part, b.val < 128) :
    ∀ b ∈ List.intercalate [Service.dot] parts, b.val < 128 := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    have hpart : ∀ b ∈ part, b.val < 128 := hparts part List.mem_cons_self
    have hrest : ∀ p ∈ rest, ∀ b ∈ p, b.val < 128 :=
      fun p hp => hparts p (List.mem_cons_of_mem part hp)
    cases rest with
    | nil =>
      simpa using hpart
    | cons next tail =>
      intro b hb
      rw [List.intercalate_cons_cons] at hb
      rcases List.mem_append.mp hb with hbpart | hbtail
      · rcases List.mem_append.mp hbpart with hp | hdot
        · exact hpart b hp
        · rw [List.mem_singleton] at hdot
          rw [hdot]
          decide
      · exact ih hrest b hbtail

theorem dns_utf8 (s : name.Text) (h : Service.Dns s) : Utf8Valid s.val := by
  apply Utf8Valid.of_ascii
  intro b hb
  have hparts : ∀ part ∈ s.val.splitOn Service.dot, ∀ x ∈ part, x.val < 128 := by
    intro part hp x hx
    have hlabel := h.2 part hp
    have hchar := hlabel.1.chars x hx
    rcases hchar with alnum | eq
    · unfold Service.AsciiAlnum at alnum
      rcases alnum with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega
    · rw [eq]; decide
  have hjoin : List.intercalate [Service.dot] (s.val.splitOn Service.dot) = s.val :=
    List.intercalate_splitOn Service.dot
  rw [← hjoin] at hb
  exact intercalate_dot_ascii _ hparts b hb

theorem dns_serviceLaw : Ceiling.ServiceLaw Service.Dns := fun s => Service.dns s

theorem dns_limitLaw : Admission.LimitLaw (Ceiling.Valid Service.Dns) :=
  ceiling_limitLaw Service.Dns dns_serviceLaw
    (fun _ h => Service.Dns.bound h) dns_utf8

theorem effective_grants_total_catalog
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection)
    (bound : Authoring.ServiceBound c)
    (hpriv : Assignments.NoPrivacyMark c p caller)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result, policy.expand.effective_grants c p caller mode = .ok result := by
  exact effective_grants_total (Ceiling.Valid Service.Dns) dns_limitLaw
    (admission_resourceLaw c) bound expansion_reachability p caller mode
    hpriv stored provided

theorem authorize_with_aliases_total_of_invariants
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid)
    (bound : Authoring.ServiceBound srv.catalog)
    (reach : Expansion.Reachability)
    (hpriv : Assignments.NoPrivacyMark srv.catalog srv.policy caller)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result) :
    ∃ answer,
      server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok answer ∧
      AnswerHasRoom answer := by
  apply authorize_with_aliases_total srv caller call revision aliases hKeyCap
    hFlowCap
  · intro method _
    exact effective_grants_total valid limit (admission_resourceLaw srv.catalog)
      bound reach srv.policy caller srv.projection hpriv stored provided
  · exact hBindTotal


theorem authorize_total_of_invariants
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str)
    (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid)
    (bound : Authoring.ServiceBound srv.catalog)
    (reach : Expansion.Reachability)
    (hpriv : Assignments.NoPrivacyMark srv.catalog srv.policy caller)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      FlowCap plan key)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  apply authorize_with_aliases_total_of_invariants srv caller call revision
    ⟨[], by decide⟩ valid limit bound reach hpriv stored provided hKeyCap
    hFlowCap hBindTotal

theorem authorize_finish_total_of_invariants
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (o : server.Observation)
    (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid)
    (bound : Authoring.ServiceBound srv.catalog)
    (reach : Expansion.Reachability)
    (hpriv : Assignments.NoPrivacyMark srv.catalog srv.policy caller)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      FlowCap plan key)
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
    authorize_total_of_invariants srv caller call revision valid limit bound
      reach hpriv stored provided hKeyCap hFlowCap hBindTotal
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_total answer hroom o p hp d hd


private theorem statusTable_for_failed_extra
    (d : server.Read) (facts : policy.Facts) (extra : Option name.Text)
    (hroom : ReadRoom d)
    (hfirst : ∀ k, extra = some k →
      Scan.First (fun k => ¬ AuthzProof.Decision.Allows
        (alloc.vec.Vec.deref d.rules).val k d.name facts d.errors)
        (alloc.vec.Vec.deref d.extra_keys).val k) :
    ∃ withStatus : name.Text → server.Status,
      ∀ k, extra = some k →
        server.Status.with_permission d.denial k = .ok (withStatus k) := by
  let withStatus : name.Text → server.Status := fun k =>
    if hk : extra = some k then
      Classical.choose (with_permission_exists_of_room d.denial k
        (hroom k (hfirst k hk).mem))
    else d.denial
  refine ⟨withStatus, ?_⟩
  intro k hk
  have hspec := Classical.choose_spec (with_permission_exists_of_room d.denial k
    (hroom k (hfirst k hk).mem))
  simp [withStatus, hk]
  exact hspec

theorem finish_exact_classified (d : server.Read) (o : server.Observation)
    (hroom : ReadRoom d) :
    ∃ answer, server.Read.finish d o = .ok answer ∧
      (¬ ReadFinish.Coherent d o →
        answer = .Err (AuthzProof.Handler.unavailable d.denial.domain)) ∧
      (ReadFinish.Coherent d o → ∀ facts, o.row = .Member facts →
        ∃ (decision : policy.Decision) (extra : Option name.Text)
          (withStatus : name.Text → server.Status),
          policy.decide (alloc.vec.Vec.deref d.rules) d.denial.permission
            d.name facts d.errors = .ok decision ∧
          server.failed_extra (alloc.vec.Vec.deref d.rules)
            (alloc.vec.Vec.deref d.extra_keys) d.name facts d.errors = .ok extra ∧
          (∀ k, extra = some k →
            server.Status.with_permission d.denial k = .ok (withStatus k)) ∧
          answer = ReadFinish.memberResult d decision extra withStatus) ∧
      (ReadFinish.Coherent d o →
        (o.row = .Absent ∨ o.row = .NonMember) →
        ∃ (decision : policy.Decision) (extra : Option name.Text)
          (withStatus : name.Text → server.Status),
          policy.decide (alloc.vec.Vec.deref d.rules) d.denial.permission
            d.name ReadFinish.emptyFacts d.errors = .ok decision ∧
          server.failed_extra (alloc.vec.Vec.deref d.rules)
            (alloc.vec.Vec.deref d.extra_keys) d.name ReadFinish.emptyFacts
            d.errors = .ok extra ∧
          (∀ k, extra = some k →
            server.Status.with_permission d.denial k = .ok (withStatus k)) ∧
          answer = ReadFinish.absentResult d decision extra withStatus) := by
  by_cases hc : ReadFinish.Coherent d o
  · obtain ⟨ans, hans⟩ := ReadFinish.finish_total d o hroom
    have hrows : ∀ facts, o.row = .Member facts →
        ∃ (decision : policy.Decision) (extra : Option name.Text)
          (withStatus : name.Text → server.Status),
          policy.decide (alloc.vec.Vec.deref d.rules) d.denial.permission
            d.name facts d.errors = .ok decision ∧
          server.failed_extra (alloc.vec.Vec.deref d.rules)
            (alloc.vec.Vec.deref d.extra_keys) d.name facts d.errors = .ok extra ∧
          (∀ k, extra = some k →
            server.Status.with_permission d.denial k = .ok (withStatus k)) ∧
          ans = ReadFinish.memberResult d decision extra withStatus := by
      intro facts hrow
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.denial.permission d.name facts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules)
          (alloc.vec.Vec.deref d.extra_keys) d.name facts d.errors
      obtain ⟨withStatus, hwith⟩ :=
        statusTable_for_failed_extra d facts opt hroom hfirst
      have heq := ReadFinish.finish_member d o facts decision opt withStatus hc hrow
        hdec hopt hwith
      refine ⟨decision, opt, withStatus, hdec, hopt, hwith, ?_⟩
      exact (Result.ok.inj (heq.symm.trans hans)).symm
    have hrowsA : (o.row = .Absent ∨ o.row = .NonMember) →
        ∃ (decision : policy.Decision) (extra : Option name.Text)
          (withStatus : name.Text → server.Status),
          policy.decide (alloc.vec.Vec.deref d.rules) d.denial.permission
            d.name ReadFinish.emptyFacts d.errors = .ok decision ∧
          server.failed_extra (alloc.vec.Vec.deref d.rules)
            (alloc.vec.Vec.deref d.extra_keys) d.name ReadFinish.emptyFacts
            d.errors = .ok extra ∧
          (∀ k, extra = some k →
            server.Status.with_permission d.denial k = .ok (withStatus k)) ∧
          ans = ReadFinish.absentResult d decision extra withStatus := by
      intro hrow
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.denial.permission d.name ReadFinish.emptyFacts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules)
          (alloc.vec.Vec.deref d.extra_keys) d.name ReadFinish.emptyFacts d.errors
      obtain ⟨withStatus, hwith⟩ :=
        statusTable_for_failed_extra d ReadFinish.emptyFacts opt hroom hfirst
      have heq := ReadFinish.finish_absentlike d o decision opt withStatus hc hrow
        hdec hopt hwith
      refine ⟨decision, opt, withStatus, hdec, hopt, hwith, ?_⟩
      exact (Result.ok.inj (heq.symm.trans hans)).symm
    exact ⟨ans, hans,
      by intro hnc; exact False.elim (hnc hc),
      by intro _ facts hrow; exact hrows facts hrow,
      by intro _ hrow; exact hrowsA hrow⟩
  · let ans := AuthzProof.Handler.unavailable d.denial.domain
    have heq : server.Read.finish d o = .ok (.Err ans) := by
      simpa [ans] using ReadFinish.finish_incoherent d o hc
    refine ⟨.Err ans, heq, ?_, ?_, ?_⟩
    · intro _; rfl
    · intro h; exact False.elim (hc h)
    · intro h; exact False.elim (hc h)


theorem key_status_cap_of_catalog
    (c : descriptor.Catalog) (bound : ServerCapacity.CatalogBound c)
    (method : descriptor.Method) (key : name.Text)
    (hmem : method ∈ c.methods.val)
    (hkey : server.method_key method = .ok key) :
    KeyStatusCap key := by
  have hmb := bound.2 method hmem
  have hspec := ServerCapacity.methodKeySpec_bound method hmb
  have hEq : methodKeySpec method = key :=
    Result.ok.inj ((method_key_exact method).symm.trans hkey)
  exact ServerCapacity.key_status_cap_of_bound (hEq ▸ hspec)

theorem authorize_with_aliases_total_of_bounds
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (hpriv : Assignments.NoPrivacyMark srv.catalog srv.policy caller)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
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
      AnswerHasRoom answer := by
  apply authorize_with_aliases_total srv caller call revision aliases
  · intro method key hlook hkey
    obtain ⟨found, hfound, spec⟩ := AuthzProof.Lookup.rpc srv.catalog call.rpc
    have hsome : found = some method := by
      have : Result.ok found = Result.ok (some method) := by rw [← hfound]; exact hlook
      exact Result.ok.inj this
    subst found
    have hfirst : AuthzProof.Scan.First
        (fun m : descriptor.Method => m.rpc.val = call.rpc.val)
        srv.catalog.methods.val method := spec
    have hmem : method ∈ srv.catalog.methods.val :=
      AuthzProof.Scan.First.mem hfirst
    have hkeySpec : server.method_key method = .ok (methodKeySpec method) :=
      method_key_exact method
    have hEq : methodKeySpec method = key :=
      Result.ok.inj (hkeySpec.symm.trans hkey)
    have hmb := bound.2 method hmem
    have hspec : (methodKeySpec method).val.length ≤ ServerCapacity.flowBound :=
      ServerCapacity.methodKeySpec_bound method hmb
    exact ServerCapacity.key_status_cap_of_bound (hEq ▸ hspec)
  · intro method key plan hlook hkey hbind
    exact ServerCapacity.flowCap_of_planBound (hPlanBound method key plan hlook hkey hbind)
  · intro method hlook
    exact effective_grants_total_catalog srv.catalog srv.policy caller
      srv.projection bound.1 hpriv stored provided
  · exact hBindTotal

theorem authorize_total_of_bounds
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str)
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
      AnswerHasRoom answer := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  exact authorize_with_aliases_total_of_bounds srv caller call revision
    (⟨[], by decide⟩ : Slice alias.Alias) bound hpriv stored provided
    hBindTotal hPlanBound


theorem authorize_finish_total_of_bounds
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
          ∃ fin, server.Read.finish d o = .ok fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    authorize_total_of_bounds srv caller call revision bound hpriv stored
      provided hBindTotal hPlanBound
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact ServerComposition.answer_finish_total answer hroom o p hp d hd

theorem authorize_with_aliases_finish_total_of_bounds
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (o : server.Observation)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (hpriv : Assignments.NoPrivacyMark srv.catalog srv.policy caller)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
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
          ∃ fin, server.Read.finish d o = .ok fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    authorize_with_aliases_total_of_bounds srv caller call revision aliases
      bound hpriv stored provided hBindTotal hPlanBound
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact ServerComposition.answer_finish_total answer hroom o p hp d hd


theorem authorize_with_aliases_total_of_catalog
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
        .ok (.Ok plan) → ServerCapacity.PlanBound plan key) :
    ∃ answer,
      server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok answer ∧
      AnswerHasRoom answer := by
  apply authorize_with_aliases_total srv caller call revision aliases
  · intro method key hlook hkey
    obtain ⟨found, hfound, spec⟩ := AuthzProof.Lookup.rpc srv.catalog call.rpc
    have hsome : found = some method := by
      have : Result.ok found = Result.ok (some method) := by rw [← hfound]; exact hlook
      exact Result.ok.inj this
    subst found
    have hfirst : AuthzProof.Scan.First
        (fun m : descriptor.Method => m.rpc.val = call.rpc.val)
        srv.catalog.methods.val method := spec
    have hmem : method ∈ srv.catalog.methods.val :=
      AuthzProof.Scan.First.mem hfirst
    have hkeySpec : server.method_key method = .ok (methodKeySpec method) :=
      method_key_exact method
    have hEq : methodKeySpec method = key :=
      Result.ok.inj (hkeySpec.symm.trans hkey)
    have hmb := bound.2 method hmem
    have hspec : (methodKeySpec method).val.length ≤ ServerCapacity.flowBound :=
      ServerCapacity.methodKeySpec_bound method hmb
    exact ServerCapacity.key_status_cap_of_bound (hEq ▸ hspec)
  · intro method key plan hlook hkey hbind
    exact ServerCapacity.flowCap_of_planBound (hPlanBound method key plan hlook hkey hbind)
  · exact hGrantsTotal
  · exact hBindTotal

theorem authorize_total_of_catalog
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
      ServerCapacity.PlanBound plan key) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  exact authorize_with_aliases_total_of_catalog srv caller call revision
    (⟨[], by decide⟩ : Slice alias.Alias) bound hGrantsTotal hBindTotal
    hPlanBound

theorem authorize_finish_total_of_catalog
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
          ∃ fin, server.Read.finish d o = .ok fin := by
  obtain ⟨answer, hAns, hroom⟩ := authorize_total_of_catalog srv caller call
    revision bound hGrantsTotal hBindTotal hPlanBound
  exact ⟨answer, hAns, hroom, fun p hp d hd =>
    ServerComposition.answer_finish_total answer hroom o p hp d hd⟩


theorem effective_grants_total_dns_bounds
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (bound : ServerCapacity.CatalogBound c)
    (privacy : AuthzProof.ResolverPrivacy.PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result, policy.expand.effective_grants c p caller mode = .ok result := by
  exact AuthzProof.ResolverPrivacy.effective_grants_total_of_bounds c p caller
    mode (Ceiling.Valid Service.Dns) dns_limitLaw bound privacy stored provided

theorem authorize_total_of_catalog_privacy
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str)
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
      AnswerHasRoom answer := by
  apply authorize_total_of_catalog srv caller call revision bound
  · intro method _
    exact effective_grants_total_dns_bounds srv.catalog srv.policy caller
      srv.projection bound privacy stored provided
  · exact hBindTotal
  · exact hPlanBound

theorem authorize_with_aliases_total_of_catalog_privacy
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (privacy : AuthzProof.ResolverPrivacy.PrivacyRoom srv.policy)
    (stored : Storage.Addressable 144 srv.policy.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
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
      AnswerHasRoom answer := by
  apply authorize_with_aliases_total_of_catalog srv caller call revision aliases bound
  · intro method _
    exact effective_grants_total_dns_bounds srv.catalog srv.policy caller
      srv.projection bound privacy stored provided
  · exact hBindTotal
  · exact hPlanBound

end AuthzProof.FlowInvariants
