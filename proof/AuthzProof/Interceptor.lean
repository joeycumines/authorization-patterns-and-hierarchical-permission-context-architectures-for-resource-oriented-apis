module
public import AuthzProof.FlowState

/-! The same interceptor serves synchronous calls and calls on a pin.
    Its two local proof interfaces concern only the declaration that was
    selected, and only on the branches that need it. In particular a bad
    descriptor or policy must not force us to manufacture a request plan. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives Grants Publication FromDescriptors

abbrev AliasesOK := descriptor.Catalog → Mappings → Prop
abbrev Binding := descriptor.Catalog → descriptor.Method → request.Call → Mappings →
  Option request.Plan → Prop
abbrev Preparation := server.Server → server.Authority → descriptor.Method → request.Plan → Reply → Prop

def Intercept (valid : AliasesOK) (bind : Binding) (prepare : Preparation)
    (s : server.Server) (a : server.Authority) (call : request.Call) (aliases : Mappings) :=
  Enforced a (Dispatch s a call (valid s.store.catalog aliases) fun m k =>
    Body (Domain s) k (bind s.store.catalog m call aliases) (prepare s a m))

structure Routing (valid : AliasesOK) (bind : Binding) (prepare : Preparation)
    (s : server.Server) (a : server.Authority) (call : request.Call) (aliases : Mappings) : Prop where
  mappings : Tests (alias.Aliases.valid_for_catalog (.Verified aliases) s.store.catalog)
    (valid s.store.catalog aliases)
  interpret : valid s.store.catalog aliases → ∀ m ∈ s.store.catalog.methods.val, m.rpc = call.rpc →
    m.disposition = .Requirements → m.requirements.val ≠ [] →
    Gives Decoded (request.bind_with_aliases s.store.catalog m call (.Verified aliases))
      (bind s.store.catalog m call aliases)
  enforce : valid s.store.catalog aliases → ∀ m ∈ s.store.catalog.methods.val, m.rpc = call.rpc →
    m.disposition = .Requirements → m.requirements.val ≠ [] → ∀ p,
    bind s.store.catalog m call aliases (some p) →
      Gives Eq (Pending.prepare s a m p none) (prepare s a m p)

section
variable {valid : AliasesOK} {bind : Binding} {prepare : Preparation}

theorem intercept {s a call aliases} (ready : Serving s)
    (rules : Routing valid bind prepare s a call aliases) :
    Gives Eq (server.Server.enforce s a call aliases false) (Intercept valid bind prepare s a call aliases) :=
  Enforcement.enforce (dispatch s ready.store.live a call aliases false rules.mappings
    (fun m => bind s.store.catalog m call aliases) (prepare s a) rules.interpret rules.enforce)

theorem immediate {s caller} (ready : Serving s) (inv : Invocation s caller)
    (call : request.Call)
    (route : ∀ a, AuthorityFor s caller pb%"" (.Ok a) →
      Routing valid bind prepare s a call (alloc.vec.Vec.new _)) :
    Gives Eq (server.Server.authorize s caller call)
      (Then (AuthorityFor s caller pb%"") fun a =>
        Intercept valid bind prepare s a call (alloc.vec.Vec.new _)) := by
  unfold server.Server.authorize
  exact tries (compile ready inv _) (fun a h => intercept ready (route a h)) (fun _ => ⟨_,rfl,rfl⟩)

theorem connect {i caller} (inputs : Inputs i caller) (revision : Str) (call : request.Call)
    (aliases : Mappings)
    (route : ∀ s, Interpreted i (.Ok s.store.catalog) → Serving s → Invocation s caller →
      ∀ pin, Pinned s caller revision (.Ok pin) →
      Routing valid bind prepare pin.server pin.authority call aliases) :
    Gives Eq (run i caller revision (fun pin => server.point.Pin.authorize_with_aliases pin call aliases))
      (Served i caller revision (fun pin =>
        Intercept valid bind prepare pin.server pin.authority call aliases)) := by
  refine through_pin inputs revision _ _ (fun s desc ready inv pin pinned => ?_)
  have ready' : Serving pin.server := (pinned_fields pinned).2.1.symm ▸ ready
  exact intercept ready' (route s desc ready inv pin pinned)

end
end AuthzProof.Enforcement
