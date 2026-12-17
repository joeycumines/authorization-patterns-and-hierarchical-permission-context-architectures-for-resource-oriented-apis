module
public import AuthzProof.AuthorizeExact
public import AuthzProof.FlowInvariants
public import AuthzProof.ReadFinishExact
public import AuthzProof.CatalogSize

/-! Combine catalog/plan capacity bounds with the exact authorization branch
    matrix and exact Read.finish specification. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.AuthorizeBoundsExact
open AuthzProof
open AuthzProof.FlowInvariants
open AuthzProof.AuthorizeExact
open AuthzProof.ReadFinishExact
open AuthzProof.ServerCapacity
open AuthzProof.ServerComposition

private theorem key_cap_from_lookup
    (srv : server.Server) (call : request.Call)
    (bound : ServerCapacity.CatalogBound srv.catalog)
    (method : descriptor.Method) (key : name.Text)
    (hlook : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hkey : server.method_key method = .ok key) :
    KeyStatusCap key := by
  obtain ⟨found, hfound, spec⟩ := AuthzProof.Lookup.rpc srv.catalog call.rpc
  have hsome : found = some method := by
    have : Result.ok found = Result.ok (some method) := by rw [← hfound]; exact hlook
    exact Result.ok.inj this
  subst found
  have hfirst : AuthzProof.Scan.First
      (fun m : descriptor.Method => m.rpc.val = call.rpc.val)
      srv.catalog.methods.val method := spec
  have hmem : method ∈ srv.catalog.methods.val := AuthzProof.Scan.First.mem hfirst
  exact key_status_cap_of_catalog srv.catalog bound method key hmem hkey

theorem authorize_with_aliases_exact_of_bounds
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
          AuthorizeRefusal srv caller call revision aliases
            (ServerFlow.domainOf srv) st
      | .Ok p => AuthorizeSuccess srv caller call revision aliases p := by
  apply authorize_with_aliases_exact srv caller call revision aliases
  · exact key_cap_from_lookup srv call bound
  · intro method key plan hlook hkey hbind
    exact ServerCapacity.flowCap_of_planBound (hPlanBound method key plan hlook hkey hbind)
  · exact hGrantsTotal
  · exact hBindTotal

theorem authorize_exact_of_bounds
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
          AuthorizeRefusal srv caller call revision (⟨[], by decide⟩ : Slice alias.Alias)
            (ServerFlow.domainOf srv) st
      | .Ok p =>
          AuthorizeSuccess srv caller call revision (⟨[], by decide⟩ : Slice alias.Alias) p := by
  apply authorize_exact srv caller call revision
  · exact key_cap_from_lookup srv call bound
  · intro method key plan hlook hkey hbind
    exact ServerCapacity.flowCap_of_planBound (hPlanBound method key plan hlook hkey hbind)
  · exact hGrantsTotal
  · exact hBindTotal

theorem authorize_with_aliases_success_finish_exact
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
        .ok (.Ok plan) → ServerCapacity.PlanBound plan key)
    (p : server.Proceed)
    (hp : server.Server.authorize_with_aliases srv caller call revision aliases = .ok (.Ok p))
    (d : server.Read) (hd : p.next = server.Step.Read d) :
    ∃ fin, server.Read.finish d o = .ok fin ∧ FinishSpec d o fin := by
  have hP : AnswerHasRoom (.Ok p) := by
    obtain ⟨answer, hAns, hroom⟩ :=
      FlowInvariants.authorize_with_aliases_total_of_catalog srv caller call
        revision aliases bound hGrantsTotal hBindTotal hPlanBound
    have heq : answer = .Ok p := Result.ok.inj (hAns.symm.trans hp)
    rw [heq] at hroom
    exact hroom
  exact answer_finish_exact (.Ok p) hP o p rfl d hd


theorem authorize_with_aliases_exact_of_structural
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
          AuthorizeRefusal srv caller call revision aliases
            (ServerFlow.domainOf srv) st
      | .Ok p => AuthorizeSuccess srv caller call revision aliases p :=
  authorize_with_aliases_exact_of_bounds srv caller call revision aliases
    (CatalogSize.catalogBound_of_structural hstruct) hGrantsTotal hBindTotal
    hPlanBound r

end AuthzProof.AuthorizeBoundsExact
