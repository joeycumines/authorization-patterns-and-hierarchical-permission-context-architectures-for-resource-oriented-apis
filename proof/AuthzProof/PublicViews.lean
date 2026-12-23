module
public import AuthzProof.Cover
public import AuthzProof.Lookup
public import AuthzProof.ProjectionCache

/-! What the public accessors and builders return. A view has no failure path
    and hides nothing: it gives the stored value, or the stated default. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.PublicViews

/-! ## Descriptors -/

theorem permission (p : descriptor.Permission) :
    descriptor.Permission.impl.key p = Result.ok p.key ∧ descriptor.Permission.impl.resource_type p = Result.ok p.resource_type ∧ descriptor.Permission.impl.operation p = Result.ok p.operation ∧ descriptor.Permission.impl.class p = Result.ok p.class ∧
      p.is_explicit_grant_only = Result.ok p.explicit_only := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem binding (b : descriptor.Binding) :
    descriptor.Binding.impl.target b = Result.ok b.target ∧ descriptor.Binding.impl.patterns b = Result.ok b.patterns ∧ b.is_per_item = Result.ok b.per_item ∧
      descriptor.Binding.impl.wildcard_variables b = Result.ok b.wildcard_variables := ⟨rfl, rfl, rfl, rfl⟩

theorem requirement (r : descriptor.Requirement) :
    descriptor.Requirement.impl.permission r = Result.ok r.permission ∧ descriptor.Requirement.impl.binding r = Result.ok r.binding ∧ descriptor.Requirement.impl.condition r = Result.ok r.condition :=
  ⟨rfl, rfl, by unfold descriptor.Requirement.impl.condition; cases r.condition <;> rfl⟩

theorem write_field (f : descriptor.WriteField) :
    descriptor.WriteField.impl.name f = Result.ok f.name ∧ descriptor.WriteField.impl.child f = Result.ok f.child ∧ f.is_collection = Result.ok f.collection ∧ f.is_writable = Result.ok (!f.excluded) ∧
      descriptor.WriteField.impl.oneof f = Result.ok f.oneof ∧ descriptor.WriteField.impl.guard f = Result.ok f.guard :=
  ⟨rfl, rfl, rfl, rfl, by unfold descriptor.WriteField.impl.oneof; cases f.oneof <;> rfl, rfl⟩

theorem address (a : descriptor.Address) :
    descriptor.Address.impl.operation a = Result.ok a.operation ∧ descriptor.Address.impl.resource_type a = Result.ok a.resource_type ∧ descriptor.Address.impl.binding a = Result.ok a.binding := ⟨rfl, rfl, rfl⟩

theorem batch (b : descriptor.Batch) :
    b.items_field = Result.ok b.items ∧ descriptor.Batch.impl.parent b = Result.ok b.parent ∧ b.hoisted_fields = Result.ok b.hoisted ∧ b.partial_success = Result.ok b.partial := ⟨rfl, rfl, rfl, rfl⟩

theorem method (m : descriptor.Method) :
    descriptor.Method.impl.rpc m = Result.ok m.rpc ∧ m.input_type = Result.ok m.input ∧ descriptor.Method.impl.disposition m = Result.ok m.disposition ∧ descriptor.Method.impl.effect m = Result.ok m.effect ∧
      descriptor.Method.impl.requirements m = Result.ok m.requirements ∧ descriptor.Method.impl.address m = Result.ok m.address ∧ descriptor.Method.impl.batch m = Result.ok m.batch ∧
      descriptor.Method.impl.item_filter m = Result.ok m.item_filter ∧ m.is_server_streaming = Result.ok m.server_streaming := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only a standard writer has writable fields to show. -/
theorem writable_fields (m : descriptor.Method) :
    ∃ out, m.writable_fields = Result.ok out ∧ out.val = match m.writer with | none => [] | some w => w.shape.messages.val := by
  unfold descriptor.Method.writable_fields
  cases m.writer <;> exact ⟨_, rfl, rfl⟩

theorem resource (r : descriptor.Resource) :
    descriptor.Resource.impl.resource_type r = Result.ok r.resource_type ∧ descriptor.Resource.impl.plural r = Result.ok r.plural ∧ descriptor.Resource.impl.patterns r = Result.ok r.patterns := ⟨rfl, rfl, rfl⟩

theorem key (k : descriptor.Key) : descriptor.Key.impl.permission k = Result.ok k.permission ∧ descriptor.Key.impl.patterns k = Result.ok k.patterns := ⟨rfl, rfl⟩

theorem catalog (c : descriptor.Catalog) : c.service_symbol = Result.ok c.selected ∧ descriptor.Catalog.impl.resources c = Result.ok c.resources := ⟨rfl, rfl⟩

/-! ## Regions -/

/-- A region is accepted exactly when every hole lies strictly below its
    scope, and it is then kept as given. -/
theorem region (scope : name.Name) (holes : alloc.vec.Vec name.Name) :
    ((∀ h ∈ holes.val, Covers scope h ∧ scope.path ≠ h.path) ∧ domain.Region.new scope holes = Result.ok (.Ok ⟨scope, holes⟩)) ∨
    ((¬ ∀ h ∈ holes.val, Covers scope h ∧ scope.path ≠ h.path) ∧ domain.Region.new scope holes = Result.ok (.Err .InvalidHole)) := by
  suffices steps : ∀ (xs : List name.Name) (fuel : Nat), xs.length < fuel →
      ((∀ h ∈ xs, Covers scope h ∧ scope.path ≠ h.path) ∧ iterate (domain.Region.new_loop.body scope holes) fuel ⟨xs⟩ = Result.ok (.Ok ⟨scope, holes⟩)) ∨
      ((¬ ∀ h ∈ xs, Covers scope h ∧ scope.path ≠ h.path) ∧ iterate (domain.Region.new_loop.body scope holes) fuel ⟨xs⟩ = Result.ok (.Err .InvalidHole)) from
    steps holes.val (holes.val.length + 1) (Nat.lt_succ_self _)
  intro xs
  induction xs with
  | nil => intro fuel room; cases fuel with | zero => omega | succ n => exact .inl ⟨by simp, rfl⟩
  | cons h xs ih =>
    intro fuel room
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨b, run, law⟩ := prefixTest scope h
      simp only [iterate, domain.Region.new_loop.body, IteratorSliceIter.next_cons, bind_ok, run]
      cases b with
      | false => exact .inr ⟨fun all => Bool.false_ne_true (law.mpr (all h (by simp)).1), rfl⟩
      | true =>
        simp only [ite_true, nameEquality, bind_ok]
        by_cases same : scope.path = h.path
        · simp only [same, decide_true, ite_true]
          exact .inr ⟨fun all => (all h (by simp)).2 rfl, trivial⟩
        · simp only [same, decide_false, Bool.false_eq_true, ite_false]
          have good : Covers scope h ∧ scope.path ≠ h.path := ⟨law.mp rfl, same⟩
          rcases ih n (by simp at room; omega) with ⟨all, e⟩ | ⟨no, e⟩
          · exact .inl ⟨by simpa [good] using all, e⟩
          · exact .inr ⟨fun all => no fun x m => all x (by simp [m]), e⟩

theorem region_views (r : domain.Region) : domain.Region.impl.scope r = Result.ok r.scope ∧ domain.Region.impl.holes r = Result.ok r.holes := ⟨rfl, rfl⟩

/-! ## Policy -/

theorem alert (a : policy.Alert) : policy.Alert.impl.kind a = Result.ok a.kind ∧ policy.Alert.impl.key a = Result.ok a.key ∧ policy.Alert.impl.scope a = Result.ok a.scope := ⟨rfl, rfl, rfl⟩

theorem grant (g : policy.Grant) : policy.Grant.impl.scope g = Result.ok g.scope ∧ policy.Grant.impl.effect g = Result.ok g.effect ∧ policy.Grant.impl.selection g = Result.ok g.selection := ⟨rfl, rfl, rfl⟩

/-- Each builder changes its own part of a grant and nothing else. -/
theorem grant_builders (g : policy.Grant) (ceiling : policy.Ceiling) :
    g.fallible = Result.ok {g with may_error := true} ∧ policy.Grant.impl.private g = Result.ok {g with «private» := true} ∧
      g.with_ceiling ceiling = Result.ok {g with ceiling} := ⟨rfl, rfl, rfl⟩

/-- A condition needs a name. -/
theorem grant_when (g : policy.Grant) (predicate : Str) :
    g.when predicate = Result.ok (if predicate.bytes.val = [] then .Err .InvalidPredicate else .Ok {g with predicate := some predicate}) := by
  unfold policy.Grant.when
  rw [show core.str.Str.is_empty predicate = Result.ok (decide (predicate.bytes.val = [])) from textIsEmpty predicate, bind_ok]
  by_cases e : predicate.bytes.val = []
  · simp [e]
  · simp only [e, decide_false, Bool.false_eq_true, ite_false]; rfl

theorem evaluation (e : policy.Evaluation) :
    e.scope = Result.ok e.rule.scope ∧ e.predicate = Result.ok e.rule.predicate ∧ e.effect = Result.ok e.rule.effect ∧ e.keys = Result.ok e.rule.keys :=
  ⟨rfl, by unfold policy.Evaluation.predicate; cases e.rule.predicate <;> rfl, rfl, rfl⟩

/-! ## Requests -/

theorem check (c : request.Check) :
    request.Check.impl.permission c = Result.ok c.permission ∧ request.Check.impl.target c = Result.ok c.target ∧ request.Check.impl.address c = Result.ok c.address ∧ request.Check.impl.supplied c = Result.ok c.supplied ∧
      c.reported_key = Result.ok c.reported ∧ c.is_indirect = Result.ok c.indirect := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem write_selection (w : request.WriteSelection) :
    request.WriteSelection.impl.item w = Result.ok w.item ∧ request.WriteSelection.impl.body w = Result.ok w.body ∧ request.WriteSelection.impl.populated w = Result.ok w.populated ∧ request.WriteSelection.impl.masks w = Result.ok w.masks ∧
      request.WriteSelection.impl.upsert w = Result.ok w.upsert ∧ w.replaces = Result.ok w.replace ∧ request.WriteSelection.impl.fields w = Result.ok w.fields :=
  ⟨rfl, rfl, by unfold request.WriteSelection.impl.populated; cases w.populated <;> rfl, rfl, rfl, rfl, rfl⟩

theorem plan (p : request.Plan) :
    p.checks = Result.ok p.operation ∧ request.Plan.impl.target p = Result.ok p.target ∧ request.Plan.impl.writes p = Result.ok p.writes ∧ p.item_count = Result.ok p.items.len ∧
      request.Plan.impl.validate_only p = Result.ok p.validate_only ∧ request.Plan.impl.allow_missing p = Result.ok p.allow_missing := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An index past the last item has no checks, and neither view can panic. -/
theorem plan_items (p : request.Plan) (i : Std.Usize) :
    p.item_checks i = Result.ok (p.items.val[i.val]?.map fun item => alloc.vec.Vec.deref item.checks) ∧
    p.item_target i = Result.ok (p.items.val[i.val]?.bind fun item => item.address) := by
  have len : (alloc.vec.Vec.len p.items).val = p.items.val.length := Slice.len_val ..
  unfold request.Plan.item_checks request.Plan.item_target
  by_cases h : p.items.val.length ≤ i.val
  · have past : i ≥ alloc.vec.Vec.len p.items := by change (alloc.vec.Vec.len p.items).val ≤ i.val; omega
    simp only [past, ite_true, List.getElem?_eq_none h]; exact ⟨rfl, rfl⟩
  · have inside : ¬ i ≥ alloc.vec.Vec.len p.items := by change ¬ (alloc.vec.Vec.len p.items).val ≤ i.val; omega
    have lt : i.val < p.items.val.length := by omega
    have read : Slice.index_usize (alloc.vec.Vec.deref p.items) i = .ok p.items.val[i.val] := Slice.index_usize_of_lt _ _ lt
    simp only [inside, ite_false, alloc.vec.Vec.index_usize_eq, read, bind_ok, List.getElem?_eq_getElem lt]
    refine ⟨rfl, ?_⟩
    change core.option.Option.as_ref (p.items.val[i.val]).address = Result.ok (p.items.val[i.val]).address
    rfl

/-! ## Client -/

/-- Only an accepted reply can ask for new descriptors. Dropped contexts are
    counted for accepted and incomplete replies alike. -/
theorem receipt (r : client.Receipt) :
    r.accepted = Result.ok (match r with | .Accepted _ _ => true | _ => false) ∧
    r.refresh = Result.ok (match r with | .Accepted refresh _ => refresh | _ => .None) ∧
    ∃ n, r.discarded_contexts = Result.ok n ∧ n.val = match r with | .Accepted _ n => n.val | .Incomplete n => n.val | _ => 0 := by
  cases r <;> exact ⟨rfl, rfl, _, rfl, rfl⟩

theorem client (c : client.Client) (now : freshness.Timestamp) :
    client.Client.impl.catalog c = Result.ok c.catalog ∧ c.subject_context = Result.ok c.subject ∧ client.Client.impl.loaded_etag c = Result.ok c.loaded_etag ∧
      c.at now = Result.ok ⟨c.catalog, c.history, now, .ScopedClaims⟩ :=
  ⟨rfl, by unfold client.Client.subject_context; cases c.subject <;> rfl, by unfold client.Client.impl.loaded_etag; cases c.loaded_etag <;> rfl, rfl⟩

/-- Advice from a root reply carries that reply's evidence, clock and catalog,
    and claims no more than the Grant-Shaped profile. -/
theorem root_advice (s : client.RootSnapshot) :
    s.advice = Result.ok ⟨s.catalog, alloc.vec.Vec.deref s.history, s.now, .GrantShaped⟩ := rfl

/-- A stateless snapshot is accepted when it holds evidence, and only then
    does it know the server's descriptor tag. -/
theorem root_snapshot (s : client.RootSnapshot) :
    s.accepted = Result.ok (!s.history.val.isEmpty) ∧ client.RootSnapshot.impl.refresh s = Result.ok s.refresh ∧ s.discarded_contexts = Result.ok s.discarded ∧
      s.descriptor_etag = Result.ok (s.history.val.head?.map fun f => f.stamp.descriptor_etag) := by
  obtain ⟨c, h, now, r, d⟩ := s
  obtain @⟨xs, fits, view⟩ := h
  cases Subsingleton.elim view (instReverseView xs)
  cases xs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons f fs =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    have read : Slice.index_usize ({ val := f :: fs, bound := fits, view := instReverseView (f :: fs) } : Slice client.Frame) ⟨0, by decide⟩ = .ok f :=
      Slice.index_usize_of_lt _ _ (by simp)
    unfold client.RootSnapshot.descriptor_etag
    simp only [show alloc.vec.Vec.is_empty ({ val := f :: fs, bound := fits, view := instReverseView (f :: fs) } : alloc.vec.Vec client.Frame) = .ok false from rfl,
      bind_ok, Bool.false_eq_true, ite_false, alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq, read]
    rfl

theorem usable (u : client.UsableMethod) (v : client.Coverage) :
    client.UsableMethod.impl.rpc u = Result.ok u.rpc ∧ client.UsableMethod.impl.requirements u = Result.ok u.requirements ∧ client.Coverage.impl.key v = Result.ok v.key ∧ client.Coverage.impl.regions v = Result.ok v.regions := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Server -/

theorem pin (p : server.Pin) (call : request.Call) :
    server.point.Pin.alerts p = Result.ok p.authority.alerts ∧ server.point.Pin.revision p = Result.ok p.authority.revision ∧
      server.point.Pin.authorize p call = server.point.Pin.authorize_with_aliases p call (Array.to_slice (Std.Array.empty alias.Alias)) := ⟨rfl, rfl, rfl⟩

def KeyOf : core.result.Result (Option (Str × alloc.vec.Vec name.Name)) context.ContextError → Option Str
  | .Ok (some (key, _)) => some key
  | _ => none

/-- A failure of the cache lookup is a miss. A key is given only with the
    anchor it was made for. -/
theorem cache_key (p : server.Pin) (q : context.Query) (aliases : Slice alias.Alias) (deps : server.cache.Dependencies) {out}
    (h : server.cache.Pin.delivery p q aliases deps = Result.ok out) :
    server.cache.Pin.cache_key p q aliases deps = Result.ok (KeyOf out) := by
  unfold server.cache.Pin.cache_key
  simp only [h, bind_ok]
  rcases out with (_ | ⟨_, _⟩) | _ <;> rfl

theorem pending (p : server.flow.Pending) :
    p.selected_parents = Result.ok (p.parents.map alloc.vec.Vec.deref) ∧
      p.unavailable = Result.ok ⟨.Single .Unavailable, p.domain, p.alerts⟩ :=
  ⟨by unfold server.flow.Pending.selected_parents; cases p.parents <;> rfl, rfl⟩

/-- The statuses of a batch show only while the batch itself is asked for. -/
theorem batch_failures (p : server.flow.Pending) {o} (h : p.obligation = Result.ok o) :
    p.batch_failures = Result.ok (match (generalizing := false) o with | .PartialBatch => some (alloc.vec.Vec.deref p.statuses) | _ => none) := by
  unfold server.flow.Pending.batch_failures
  rw [h, bind_ok]
  cases o <;> rfl

theorem point_alerts (p : server.point.Point) :
    p.alerts = Result.ok (match p with | .UnknownKey a => a | .Denied s => s.alerts | .Allowed a => a | .NeedsFacts r => r.refusal.alerts) := by
  cases p <;> rfl

/-- Operators are alerted alike whether the call is ready or waits for facts. -/
theorem flow_alerts (p : server.flow.Pending) (r : server.flow.Ready) :
    server.flow.Pending.impl.alerts p = Result.ok (alloc.vec.Vec.deref p.alerts) ∧ server.flow.Ready.impl.alerts r = Result.ok (alloc.vec.Vec.deref r.alerts) ∧
      server.flow.Step.alerts (.Pending p) = server.flow.Pending.impl.alerts p ∧ server.flow.Step.alerts (.Ready r) = server.flow.Ready.impl.alerts r :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem point_read (r : server.point.PointRead) : server.point.PointRead.impl.revision r = Result.ok r.revision := rfl

theorem demand (d : server.point.Demand) (r : server.point.PointRead) :
    server.point.Demand.impl.target d = Result.ok d.target ∧ server.point.Demand.impl.predicates d = Result.ok (alloc.vec.Vec.deref d.predicates) ∧ server.point.Demand.impl.evaluations d = Result.ok d.evaluations ∧ server.point.PointRead.impl.demand r = Result.ok r.demand := ⟨rfl, rfl, rfl, rfl⟩

theorem query_output (o : server.QueryOutput) :
    server.QueryOutput.impl.response o = Result.ok o.response ∧ server.QueryOutput.impl.alerts o = Result.ok o.alerts ∧ o.into_parts = Result.ok (o.response, o.alerts) := ⟨rfl, rfl, rfl⟩

/-! ## Equality and messages -/

/-- Derived equality is equality of values and always answers. -/
def Same {α : Type} (eq : α → α → Result Bool) : Prop := ∀ a b, ∃ r, eq a b = Result.ok r ∧ (r = true ↔ a = b)

/-- A message is one non-empty write, and the writer's answer is returned. -/
def Tells {α : Type} (fmt : α → core.fmt.Formatter → Result (core.fmt.Response × core.fmt.Formatter)) : Prop :=
  ∀ a, ∃ s : Str, s.bytes.val ≠ [] ∧ ∀ f, fmt a f = core.fmt.Formatter.write_str f s

theorem client_Unavailable_same : Same client.Unavailable.Insts.CoreCmpPartialEqUnavailable.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [client.Unavailable.read_discriminant]⟩

theorem descriptor_RegistrationError_same : Same descriptor.RegistrationError.Insts.CoreCmpPartialEqRegistrationError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [descriptor.RegistrationError.read_discriminant]⟩

theorem client_RefreshAction_same : Same client.RefreshAction.Insts.CoreCmpPartialEqRefreshAction.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [client.RefreshAction.read_discriminant]⟩

theorem client_Rejection_same : Same client.Rejection.Insts.CoreCmpPartialEqRejection.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [client.Rejection.read_discriminant]⟩

theorem client_Features_same : Same client.Features.Insts.CoreCmpPartialEqFeatures.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [client.Features.read_discriminant]⟩

theorem context_ContextError_same : Same context.ContextError.Insts.CoreCmpPartialEqContextError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [context.ContextError.read_discriminant]⟩

theorem descriptor_PartialSuccess_same : Same descriptor.PartialSuccess.Insts.CoreCmpPartialEqPartialSuccess.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [descriptor.PartialSuccess.read_discriminant]⟩

theorem descriptor_Write_same : Same descriptor.Write.Insts.CoreCmpPartialEqWrite.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [descriptor.Write.read_discriminant]⟩

theorem domain_PatternError_same : Same domain.PatternError.Insts.CoreCmpPartialEqPatternError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [domain.PatternError.read_discriminant]⟩

theorem domain_RegionError_same : Same domain.RegionError.Insts.CoreCmpPartialEqRegionError.eq := fun a b => by
  cases a ; cases b ; exact ⟨_, rfl, by simp⟩

theorem freshness_SourceError_same : Same freshness.SourceError.Insts.CoreCmpPartialEqSourceError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [freshness.SourceError.read_discriminant]⟩

theorem name_NameError_same : Same name.NameError.Insts.CoreCmpPartialEqNameError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [name.NameError.read_discriminant]⟩

theorem policy_expand_PolicyError_same : Same policy.expand.PolicyError.Insts.CoreCmpPartialEqPolicyError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [policy.expand.PolicyError.read_discriminant]⟩

theorem policy_AlertKind_same : Same policy.AlertKind.Insts.CoreCmpPartialEqAlertKind.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [policy.AlertKind.read_discriminant]⟩

theorem policy_Fault_same : Same policy.Fault.Insts.CoreCmpPartialEqFault.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [policy.Fault.read_discriminant]⟩

theorem policy_Evidence_same : Same policy.Evidence.Insts.CoreCmpPartialEqEvidence.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [policy.Evidence.read_discriminant]⟩

theorem request_gateway_HttpMethod_same : Same request.gateway.HttpMethod.Insts.CoreCmpPartialEqHttpMethod.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [request.gateway.HttpMethod.read_discriminant]⟩

theorem request_gateway_GatewayError_same : Same request.gateway.GatewayError.Insts.CoreCmpPartialEqGatewayError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [request.gateway.GatewayError.read_discriminant]⟩

theorem request_Encoding_same : Same request.Encoding.Insts.CoreCmpPartialEqEncoding.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [request.Encoding.read_discriminant]⟩

theorem wire_DecodeError_same : Same wire.DecodeError.Insts.CoreCmpPartialEqDecodeError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [wire.DecodeError.read_discriminant]⟩

theorem wire_Error_same : Same wire.Error.Insts.CoreCmpPartialEqError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [wire.Error.read_discriminant]⟩

theorem json_Error_same : Same json.Error.Insts.CoreCmpPartialEqError.eq := fun a b => by
  cases a <;> cases b <;> exact ⟨_, rfl, by simp [json.Error.read_discriminant]⟩

theorem client_ClientError_same : Same client.ClientError.Insts.CoreCmpPartialEqClientError.eq := fun a b => by
  cases a with
  | Descriptors x =>
    cases b with
    | Descriptors y =>
      obtain ⟨r, run, law⟩ := descriptor_RegistrationError_same x y
      exact ⟨r, run, law.trans ⟨congrArg _, client.ClientError.Descriptors.inj⟩⟩
    | _ => exact ⟨_, rfl, by simp⟩
  | _ => cases b <;> exact ⟨_, rfl, by simp⟩

theorem client_Unavailable_tells : Tells client.Unavailable.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem client_ClientError_tells : Tells client.ClientError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem context_ContextError_tells : Tells context.ContextError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem descriptor_RegistrationError_tells : Tells descriptor.RegistrationError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem domain_PatternError_tells : Tells domain.PatternError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem domain_RegionError_tells : Tells domain.RegionError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a ; exact ⟨_, by decide, fun _ => rfl⟩

theorem freshness_SourceError_tells : Tells freshness.SourceError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem freshness_FenceError_tells : Tells freshness.FenceError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem name_NameError_tells : Tells name.NameError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem policy_expand_PolicyError_tells : Tells policy.expand.PolicyError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

theorem request_gateway_GatewayError_tells : Tells request.gateway.GatewayError.Insts.CoreFmtDisplay.fmt := fun a => by
  cases a <;> exact ⟨_, by decide, fun _ => rfl⟩

/-- An alert's message names its kind only, never the rule or the resource. -/
theorem alert_tells (a : policy.Alert) :
    ∃ s : Str, s.bytes.val ≠ [] ∧ ∀ key scope f, policy.Alert.Insts.CoreFmtDisplay.fmt ⟨key, scope, a.kind⟩ f = core.fmt.Formatter.write_str f s := by
  cases a.kind <;> exact ⟨_, by decide, fun _ _ _ => rfl⟩

theorem name_tells (n : name.Name) (f : core.fmt.Formatter) : name.Name.Insts.CoreFmtDisplay.fmt n f = core.fmt.Formatter.write_str f n.path := rfl

theorem query_error_tells (e : server.QueryError) : server.QueryError.Insts.CoreFmtDisplay.fmt e = context.ContextError.Insts.CoreFmtDisplay.fmt e.kind := rfl

theorem status_tells (s : server.Status) {text} (h : server.Status.message s = Result.ok text) (f : core.fmt.Formatter) :
    server.Status.Insts.CoreFmtDisplay.fmt s f = core.fmt.Formatter.write_str f text := by
  unfold server.Status.Insts.CoreFmtDisplay.fmt
  rw [h, bind_ok]

#print axioms region
#print axioms client_ClientError_same
#print axioms policy_expand_PolicyError_tells
#print axioms wire_DecodeError_same
#print axioms plan_items
#print axioms cache_key
end AuthzProof.PublicViews
