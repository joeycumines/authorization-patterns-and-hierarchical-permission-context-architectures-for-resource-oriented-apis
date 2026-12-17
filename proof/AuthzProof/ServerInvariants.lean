module
public import AuthzProof.FlowInvariants
public import AuthzProof.Registration

/-! Registration-side invariants: successful construction fixes the server's
    catalog/policy/projection fields exactly, and a structural catalog bound
    plus privacy-free validation is preserved by all three constructors. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ServerInvariants
open AuthzProof
open AuthzProof.FlowInvariants
open AuthzProof.ServerCapacity
open AuthzProof.Registration

def ServerBound (srv : server.Server) : Prop :=
  CatalogBound srv.catalog

def ServerPrivacy (srv : server.Server) : Prop :=
  PrivacyFree srv.catalog srv.policy srv.projection

def ServerRoom (srv : server.Server) : Prop :=
  CatalogRoom srv.catalog

def ServerWellFormed (srv : server.Server) : Prop :=
  ServerBound srv ∧ ServerPrivacy srv

private theorem validate_limit :
    Admission.LimitLaw (Ceiling.Valid Service.Dns) := dns_limitLaw

private theorem priv_free (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (h : PrivacyFree c p mode) : PrivacyFree c p mode := h

theorem register_success_fields (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (handlers : server.Handlers)
    (errors : policy.ErrorPolicy) (srv : server.Server)
    (bound : Authoring.ServiceBound c)
    (hpf : PrivacyFree c p mode)
    (h : server.Server.register c p mode handlers errors = .ok (.Ok srv)) :
    srv = ⟨c, p, mode, handlers, errors⟩ := by
  have exactReg := Registration.register
    dns_limitLaw (admission_resourceLaw c)
    bound expansion_reachability p mode hpf handlers errors
  have meaning : RegisterMeaning (Ceiling.Valid Service.Dns) c p mode handlers
      errors (.Ok srv) := (exactReg.iff _).mp h
  exact (Registration.register_accepted_iff.mp meaning).2.1

theorem new_success_fields (c : descriptor.Catalog) (p : store.Policy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hpf : PrivacyFree c p .Direct)
    (h : server.Server.new c p = .ok (.Ok srv)) :
    srv = ⟨c, p, .Direct, Registration.NoHandlers, .FailClosed⟩ := by
  have exactNew := Registration.new
    dns_limitLaw (admission_resourceLaw c)
    bound expansion_reachability p hpf
  have meaning : NewMeaning (Ceiling.Valid Service.Dns) c p (.Ok srv) :=
    (exactNew.iff _).mp h
  exact (Registration.new_accepted_iff.mp meaning).2.1

theorem register_with_handlers_ok_register (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection)
    (handlers : server.Handlers) (errors : policy.ErrorPolicy)
    (srv : server.Server)
    (h : server.Server.register_with_handlers c p mode handlers errors =
      .ok (.Ok srv)) :
    server.Server.register c p mode handlers errors = .ok (.Ok srv) := by
  unfold server.Server.register_with_handlers at h
  cases hr : server.Server.register c p mode handlers errors with
  | ok r =>
    cases r with
    | Ok s =>
      cases hd : server.Server.deployable s with
      | ok r1 =>
        cases r1 with
        | Ok u =>
          cases u
          simpa [hr, hd] using h
        | Err e => simp [hr, hd] at h
      | fail e => simp [hr, hd] at h
      | exhausted => simp [hr, hd] at h
    | Err e => simp [hr] at h
  | fail e => simp [hr] at h
  | exhausted => simp [hr] at h

theorem register_preserves_bound (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (handlers : server.Handlers)
    (errors : policy.ErrorPolicy) (srv : server.Server)
    (bound : Authoring.ServiceBound c) (hcb : CatalogBound c)
    (hpf : PrivacyFree c p mode)
    (h : server.Server.register c p mode handlers errors = .ok (.Ok srv)) :
    ServerBound srv := by
  have hsrv := register_success_fields c p mode handlers errors srv bound hpf h
  subst hsrv
  exact hcb

theorem new_preserves_bound (c : descriptor.Catalog) (p : store.Policy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hcb : CatalogBound c) (hpf : PrivacyFree c p .Direct)
    (h : server.Server.new c p = .ok (.Ok srv)) :
    ServerBound srv := by
  have hsrv := new_success_fields c p srv bound hpf h
  subst hsrv
  exact hcb

theorem register_with_handlers_preserves_bound (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection)
    (handlers : server.Handlers) (errors : policy.ErrorPolicy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hcb : CatalogBound c) (hpf : PrivacyFree c p mode)
    (h : server.Server.register_with_handlers c p mode handlers errors =
      .ok (.Ok srv)) :
    ServerBound srv :=
  register_preserves_bound c p mode handlers errors srv bound hcb hpf
    (register_with_handlers_ok_register c p mode handlers errors srv h)


theorem register_preserves_privacy (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (handlers : server.Handlers)
    (errors : policy.ErrorPolicy) (srv : server.Server)
    (bound : Authoring.ServiceBound c) (hpf : PrivacyFree c p mode)
    (h : server.Server.register c p mode handlers errors = .ok (.Ok srv)) :
    ServerPrivacy srv := by
  have hsrv := register_success_fields c p mode handlers errors srv bound hpf h
  subst hsrv
  exact hpf

theorem new_preserves_privacy (c : descriptor.Catalog) (p : store.Policy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hpf : PrivacyFree c p .Direct)
    (h : server.Server.new c p = .ok (.Ok srv)) :
    ServerPrivacy srv := by
  have hsrv := new_success_fields c p srv bound hpf h
  subst hsrv
  exact hpf

theorem register_with_handlers_preserves_privacy (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection)
    (handlers : server.Handlers) (errors : policy.ErrorPolicy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hpf : PrivacyFree c p mode)
    (h : server.Server.register_with_handlers c p mode handlers errors =
      .ok (.Ok srv)) :
    ServerPrivacy srv :=
  register_preserves_privacy c p mode handlers errors srv bound hpf
    (register_with_handlers_ok_register c p mode handlers errors srv h)

theorem register_wellFormed (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (handlers : server.Handlers)
    (errors : policy.ErrorPolicy) (srv : server.Server)
    (bound : Authoring.ServiceBound c) (hcb : CatalogBound c)
    (hpf : PrivacyFree c p mode)
    (h : server.Server.register c p mode handlers errors = .ok (.Ok srv)) :
    ServerWellFormed srv :=
  ⟨register_preserves_bound c p mode handlers errors srv bound hcb hpf h,
    register_preserves_privacy c p mode handlers errors srv bound hpf h⟩

theorem new_wellFormed (c : descriptor.Catalog) (p : store.Policy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hcb : CatalogBound c) (hpf : PrivacyFree c p .Direct)
    (h : server.Server.new c p = .ok (.Ok srv)) :
    ServerWellFormed srv :=
  ⟨new_preserves_bound c p srv bound hcb hpf h,
    new_preserves_privacy c p srv bound hpf h⟩

theorem register_with_handlers_wellFormed (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection)
    (handlers : server.Handlers) (errors : policy.ErrorPolicy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hcb : CatalogBound c) (hpf : PrivacyFree c p mode)
    (h : server.Server.register_with_handlers c p mode handlers errors =
      .ok (.Ok srv)) :
    ServerWellFormed srv :=
  ⟨register_with_handlers_preserves_bound c p mode handlers errors srv
      bound hcb hpf h,
    register_with_handlers_preserves_privacy c p mode handlers errors srv
      bound hpf h⟩


theorem authorize_total_of_wellFormed
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (hwell : ServerWellFormed srv)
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
      ServerComposition.AnswerHasRoom answer :=
  FlowInvariants.authorize_total_of_catalog srv caller call revision
    hwell.1 hGrantsTotal hBindTotal hPlanBound


theorem register_preserves_room (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (handlers : server.Handlers)
    (errors : policy.ErrorPolicy) (srv : server.Server)
    (bound : Authoring.ServiceBound c) (hroom : CatalogRoom c)
    (hpf : PrivacyFree c p mode)
    (h : server.Server.register c p mode handlers errors = .ok (.Ok srv)) :
    ServerRoom srv := by
  have hsrv := register_success_fields c p mode handlers errors srv bound hpf h
  subst hsrv
  exact hroom

theorem new_preserves_room (c : descriptor.Catalog) (p : store.Policy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hroom : CatalogRoom c) (hpf : PrivacyFree c p .Direct)
    (h : server.Server.new c p = .ok (.Ok srv)) :
    ServerRoom srv := by
  have hsrv := new_success_fields c p srv bound hpf h
  subst hsrv
  exact hroom

theorem register_with_handlers_preserves_room (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection)
    (handlers : server.Handlers) (errors : policy.ErrorPolicy)
    (srv : server.Server) (bound : Authoring.ServiceBound c)
    (hroom : CatalogRoom c) (hpf : PrivacyFree c p mode)
    (h : server.Server.register_with_handlers c p mode handlers errors =
      .ok (.Ok srv)) :
    ServerRoom srv :=
  register_preserves_room c p mode handlers errors srv bound hroom hpf
    (register_with_handlers_ok_register c p mode handlers errors srv h)

end AuthzProof.ServerInvariants
