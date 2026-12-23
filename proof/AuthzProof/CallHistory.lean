module
public import AuthzProof.Interceptor
public import AuthzProof.Preparation
public import AuthzProof.ResumeHistory
public import AuthzProof.Alias

/-! A pending first response, whether for a named handler or a bound
    RPC, is a safe entry to the evidence protocol. Terminal replies
    consume no further evidence. The result exposes the unconsumed
    suffix, so an observation can never migrate to another call. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives Grants Publication FromDescriptors

def ValidMappings (c : descriptor.Catalog) (aliases : Mappings) :=
  Alias.ValidForCatalog c aliases.val

def Answer (bind : Binding) (call : request.Call) (aliases : Mappings) (pin : server.Pin) :=
  Intercept ValidMappings bind Prepare pin.server pin.authority call aliases

/-- The decoder and binder are used only on the declarative branch.
    In particular an alias refusal never requires a decodable request. -/
structure BindingLaw (bind : Binding) (c : descriptor.Catalog) (call : request.Call)
    (aliases : Mappings) : Prop where
  read : ValidMappings c aliases → ∀ m ∈ c.methods.val, m.rpc = call.rpc →
    m.disposition = .Requirements → m.requirements.val ≠ [] →
    Gives Decoded (request.bind_with_aliases c m call (.Verified aliases)) (bind c m call aliases)
  fields : ValidMappings c aliases → ∀ m ∈ c.methods.val, m.rpc = call.rpc →
    m.disposition = .Requirements → m.requirements.val ≠ [] → ∀ p, bind c m call aliases (some p) →
    (∀ x ∈ p.operation.val, CheckInput x) ∧
      (∀ it ∈ p.items.val, ∀ x ∈ it.checks.val, CheckInput x) ∧
      (∀ x, p.parent = some x → CheckInput x) ∧ (∀ n, p.target = some (.Concrete n) → Canonical n) ∧
      (∀ it ∈ p.items.val, ∀ n, it.address = some (.Concrete n) → Canonical n) ∧ PlanResident p

theorem BindingLaw.inputs {bind call aliases a} {s : server.Server}
    (law : BindingLaw bind s.store.catalog call aliases) (ready : Serving s) (fit : AuthorityFits a)
    (valid : ValidMappings s.store.catalog aliases) {m} (mem : m ∈ s.store.catalog.methods.val)
    (path : m.rpc = call.rpc) (declared : m.disposition = .Requirements) (ne : m.requirements.val ≠ [])
    {plan} (bound : bind s.store.catalog m call aliases (some plan)) : PreparedInputs a m plan := by
  obtain ⟨op,items,parent,target,rows,live⟩ := law.fields valid _ mem path declared ne _ bound
  exact ⟨fit,fun _ => primary_live ready.store.live mem,op,items,parent,target,rows,live⟩

theorem Named.live {a domain work reply} (h : Named a domain work reply) (fit : AuthorityFits a)
    (named : ∃ id, work = .HandlerPolicy id ∨ work = .DeploymentPolicy id) : LiveReply reply := by
  obtain ⟨status,_,rfl⟩ := h
  simp only [LiveReply,PolicyWork,LiveStep]
  refine ⟨⟨rfl,.inl rfl,?_⟩,Nat.zero_lt_succ _,
    fun _ _ _ _ _ _ => Nat.zero_lt_succ _,fun _ _ _ _ _ _ _ => Nat.zero_lt_succ _,
    fun _ _ _ _ _ => fit.alerts⟩
  simp only [List.mem_singleton,forall_eq]
  obtain ⟨_,rfl | rfl⟩ := named <;> exact ⟨by simp [TaskFor],by simp [TaskFor],by simp [TaskFor]⟩

theorem Answer.live {bind call aliases pin reply}
    (answer : Answer bind call aliases pin reply)
    (law : BindingLaw bind pin.server.store.catalog call aliases)
    (ready : Serving pin.server) (fit : AuthorityFits pin.authority) : LiveReply reply := by
  obtain ⟨raw,dispatch,rfl⟩ := answer
  suffices live : LiveReply raw by cases raw <;> exact live
  rcases dispatch with ⟨valid,method,lookup,route⟩ | ⟨_,rfl⟩
  case inr => trivial
  cases method with
  | none =>
    obtain ⟨_,_,rfl⟩ := route
    trivial
  | some m =>
    have found : Scan.First (fun d => d.rpc = call.rpc) pin.server.store.catalog.methods.val m := lookup
    dsimp only [Route] at route
    cases declared : m.disposition <;> rw [declared] at route <;> dsimp only at route
    case Undeclared => exact route.live fit ⟨_,.inr rfl⟩
    case HandlerPolicy => exact route.live fit ⟨_,.inl rfl⟩
    case Unimplemented => subst raw;trivial
    obtain ⟨_,_,⟨_,_,_,rfl⟩ | ⟨ne,result,decoded,h⟩⟩ := route
    · trivial
    cases result with
    | none =>
      obtain ⟨_,_,rfl⟩ := h
      trivial
    | some p =>
      have data := law.inputs ready fit valid found.mem found.1 declared ne decoded
      cases raw with
      | Err _ => trivial
      | Ok step =>
        cases step with
        | Ready _ => trivial
        | Pending _ => exact Prepare.resumable h data

def Consume (via : Pending → Evidence → Reply → Prop) (evidence : List Evidence)
    (initial final : Reply) (remaining : List Evidence) :=
  match initial with
  | .Ok (.Pending p) => HistoryThrough via p evidence final remaining
  | _ => final = initial ∧ remaining = evidence

abbrev ObservationCalls :=
  Consume (fun p e r => Pending.resume p e = .ok r)

theorem consume {initial evidence} (live : LiveReply initial) (rep : HistoryRepresentation evidence) :
    ∃ final remaining, ObservationCalls evidence initial final remaining ∧ LiveReply final ∧
      remaining <:+ evidence ∧
      ∀ r rest, Consume Resumes evidence initial r rest ↔ r = final ∧ rest = remaining := by
  cases initial with
  | Err _ => exact ⟨_,_,⟨rfl,rfl⟩,live,List.suffix_rfl,fun _ _ => Iff.rfl⟩
  | Ok step =>
    cases step with
    | Ready _ => exact ⟨_,_,⟨rfl,rfl⟩,live,List.suffix_rfl,fun _ _ => Iff.rfl⟩
    | Pending p =>
      obtain ⟨final,rest,run,only⟩ := history (p := p) live rep
      obtain ⟨safe,suffix,_⟩ := ((only _ _).mpr ⟨rfl,rfl⟩).bounds live
      exact ⟨_,_,run,safe,suffix,only⟩

theorem after_reply {bind call aliases pin initial evidence}
    (answer : Answer bind call aliases pin initial)
    (law : BindingLaw bind pin.server.store.catalog call aliases)
    (ready : Serving pin.server) (fit : AuthorityFits pin.authority) (rep : HistoryRepresentation evidence) :
    ∃ final remaining, ObservationCalls evidence initial final remaining ∧ LiveReply final ∧
      remaining <:+ evidence ∧
      ∀ r rest, Consume Resumes evidence initial r rest ↔ r = final ∧ rest = remaining :=
  consume (answer.live law ready fit) rep

#print axioms after_reply
end AuthzProof.Enforcement
