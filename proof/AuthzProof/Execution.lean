module
public import AuthzProof.CallHistory
public import AuthzProof.Prepare

/-! §§3.2–3.8 and 4.2–4.3. From arbitrary descriptor bytes through
    interpretation, registration, compilation, dispatch, and the last
    supplied observation. The remaining input interface is solely the
    meaning and representation of a bound request, not a premise about
    any authorization check, the policy, or registration success. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives Grants Publication FromDescriptors

theorem BindingLaw.routing {s : server.Server} {bind call aliases a}
    (h : BindingLaw bind s.store.catalog call aliases) (ready : Serving s) (fit : AuthorityFits a) :
    Routing ValidMappings bind Prepare s a call aliases := by
  refine ⟨Alias.valid_for_catalog_iff _ _,h.read,?_⟩
  intro valid m mem path declared ne p bound
  exact prepare s a m p (h.inputs ready fit valid mem path declared ne bound)

theorem checked_pin {bind call aliases pin}
    (h : BindingLaw bind pin.server.store.catalog call aliases)
    (ready : Serving pin.server) (fit : AuthorityFits pin.authority) :
    Gives Eq (server.point.Pin.authorize_with_aliases pin call aliases) (Answer bind call aliases pin) :=
  intercept ready (h.routing ready fit)

theorem checked_immediate {s caller} (ready : Serving s) (inv : Invocation s caller)
    {bind call} (h : BindingLaw bind s.store.catalog call (alloc.vec.Vec.new _)) :
    Gives Eq (server.Server.authorize s caller call)
      (Then (AuthorityFor s caller pb%"") fun a =>
        Intercept ValidMappings bind Prepare s a call (alloc.vec.Vec.new _)) := by
  refine immediate ready inv call ?_
  rintro a ⟨⟨_ | _,_⟩,resolution,eq⟩
  · obtain ⟨_,_,eq⟩ := eq
    cases eq
    exact h.routing ready (resolution_fits ready inv resolution)
  cases eq

def PublicCall (i : Installation) (caller : server.Caller) (revision : Str)
    (call : request.Call) (aliases : Mappings) :=
  run i caller revision (fun pin => server.point.Pin.authorize_with_aliases pin call aliases)

def BoundOn (i : Installation) (bind : Binding) (call : request.Call) (aliases : Mappings) :=
  ∀ c, Interpreted i (.Ok c) → Resident c → BindingLaw bind c call aliases

theorem from_descriptors {i caller bind call aliases} (inputs : Inputs i caller)
    (revision : Str) (read : BoundOn i bind call aliases) :
    Gives Eq (PublicCall i caller revision call aliases)
      (Served i caller revision (Answer bind call aliases)) := by
  refine connect inputs revision _ _ ?_
  intro s desc ready inv pin checked
  have srv : Serving pin.server := (pinned_fields checked).2.1.symm ▸ ready
  have source : Interpreted i (.Ok pin.server.store.catalog) := by rw [(pinned_fields checked).2.1];exact desc
  exact (read _ source srv.store.live).routing srv (pinned_fits ready inv checked)

theorem served_live {i caller bind call aliases revision pin reply}
    (inputs : Inputs i caller) (read : BoundOn i bind call aliases)
    (answer : Served i caller revision (Answer bind call aliases) (.served pin reply)) : LiveReply reply := by
  rcases answer with ⟨_,_,bad⟩ | ⟨c,desc,stage⟩
  · cases bad
  rcases stage with ⟨_,_,bad⟩ | ⟨db,created,stage⟩
  · cases bad
  rcases stage with ⟨_,_,bad⟩ | ⟨s,installed,stage⟩
  · cases bad
  rcases stage with ⟨_,_,bad⟩ | ⟨p,checked,_,answer,eq⟩
  · cases bad
  cases eq
  have valid := started (SchemaRules.catalog_facts desc).2.2.2 (inputs.live c desc) inputs.policy created
  have ready := serving valid installed
  obtain ⟨origin,inv⟩ := invocation inputs desc created installed
  have fit := pinned_fits ready inv checked
  have srv : Serving pin.server := (pinned_fields checked).2.1.symm ▸ ready
  have source : Interpreted i (.Ok pin.server.store.catalog) := by
    rw [(pinned_fields checked).2.1]
    exact origin
  exact answer.live (read _ source srv.store.live) srv fit

/-- The evidence is a list of host observations, not proof that any of
    them corresponds to the current demand. A rejection stops the trace.
    Even a trace ending in another pending step leaves a live cursor. -/
theorem from_descriptors_history {i caller bind call aliases} (inputs : Inputs i caller)
    (revision : Str) (read : BoundOn i bind call aliases)
    {observations} (rep : HistoryRepresentation observations) :
    ∃ initial, PublicCall i caller revision call aliases = .ok initial ∧
      (∀ result, Served i caller revision (Answer bind call aliases) result ↔ result = initial) ∧
      ∀ pin reply, initial = .served pin reply →
        ∃ final remaining, ObservationCalls observations reply final remaining ∧ LiveReply final ∧
          remaining <:+ observations ∧
          ∀ r rest, Consume Resumes observations reply r rest ↔ r = final ∧ rest = remaining := by
  obtain ⟨initial,_,run,rfl,only⟩ := from_descriptors inputs revision read
  refine ⟨initial,run,only,?_⟩
  intro pin reply same
  exact consume (served_live inputs read ((only _).mpr same.symm)) rep

#print axioms checked_immediate
#print axioms from_descriptors_history
end AuthzProof.Enforcement
