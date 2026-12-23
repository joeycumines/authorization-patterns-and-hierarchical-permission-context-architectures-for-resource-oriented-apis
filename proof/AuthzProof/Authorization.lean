module
public import AuthzProof.BinderJson
public import AuthzProof.ServerHistory

/-! §§3–4, end to end. From arbitrary descriptor bytes, policy, callers, request bodies in either encoding,
    aliases, policy edits and evidence, to the one answer each public call gives. Refusals at every stage are
    part of the statements. The hypotheses are only that Rust values are represented as their types promise
    and that owned values fit in memory. -/
@[expose] public section
open Aeneas.Bounded authz server.flow

namespace AuthzProof.Authorization
open Gives Publication Grants FromDescriptors Enforcement Binder ServerHistory

/-- How a call's body is bound: the published meaning of both encodings and of the message's plan. -/
abbrev Bound : Binding := FullBody JsonBody

/-- **One call, from descriptor bytes to a finished decision.** The service answers in exactly one way, and any
    evidence the host later supplies resumes that answer in exactly one way. -/
theorem authorize_exact {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) (revision : Str)
    {call : request.Call} {aliases : Mappings} (input : CallInput i call aliases) :
    ∃ initial, PublicCall i caller revision call aliases = .ok initial ∧
      (∀ result, Served i caller revision (Answer Bound call aliases) result ↔ result = initial) ∧
      ∀ observations, HistoryRepresentation observations → ∀ pin reply, initial = .served pin reply →
        ∃ final remaining, ObservationCalls observations reply final remaining ∧ LiveReply final ∧
          remaining <:+ observations ∧
          ∀ r rest, Consume Resumes observations reply r rest ↔ r = final ∧ rest = remaining := by
  obtain ⟨initial, _, run, rfl, only⟩ := from_descriptors inputs revision (call_binding input)
  refine ⟨initial, run, only, fun observations rep pin reply same => ?_⟩
  exact consume (served_live inputs (call_binding input) ((only _).mpr same.symm)) rep

/-! ## A service's whole life -/

inductive Boot where
  | invalidDescriptor (error : descriptor.RegistrationError)
  | invalidPolicy (error : policy.expand.PolicyError)
  | running (server : server.Server)

/-- Start a service with the public constructors. -/
def boot (i : Installation) : Result Boot := do
  match ← descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions with
  | .Err e => return .invalidDescriptor e
  | .Ok c =>
    match ← store.Store.new c i.policy i.mode with
    | .Err e => return .invalidPolicy e
    | .Ok db =>
      match ← server.Server.register db i.handlers i.errors with
      | .Err e => return .invalidPolicy e
      | .Ok s => return .running s

def Boots (i : Installation) : Boot → Prop :=
  Stage (Interpreted i) .invalidDescriptor fun c =>
  Stage (Starts c i.policy i.mode) .invalidPolicy fun db =>
  Stage (Deployment.Registration db i.handlers i.errors) .invalidPolicy fun s out => out = .running s

theorem boot_exact {i : Installation} (policy : PolicyInput i.policy)
    (live : ∀ c, Interpreted i (.Ok c) → Resident c) : Gives Eq (boot i) (Boots i) := by
  unfold boot Boots
  have catalog : Gives Eq (descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions)
      (Interpreted i) := SchemaRules.catalog_gives i.bytes i.service i.extensions false false
  refine stage catalog (fun _ => rfl) (fun c desc => ?_)
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  refine stage (new_store facts policy i.mode) (fun _ => rfl) (fun db created => ?_)
  have valid := started facts (live c desc) policy created
  exact stage (Deployment.register_exact db i.handlers i.errors valid.catalog valid.live)
    (fun _ => rfl) (fun s _ => ret rfl)

/-- A service that starts serves the catalog its descriptor describes. -/
theorem Boots.current {i : Installation} (policy : PolicyInput i.policy)
    (live : ∀ c, Interpreted i (.Ok c) → Resident c) {s} (boots : Boots i (.running s)) : Current i s := by
  rcases boots with ⟨_, _, bad⟩ | ⟨c, desc, boots⟩
  · cases bad
  rcases boots with ⟨_, _, bad⟩ | ⟨db, created, boots⟩
  · cases bad
  rcases boots with ⟨_, _, bad⟩ | ⟨s', installed, same⟩
  · cases bad
  cases same
  refine ⟨?_, serving (started (SchemaRules.catalog_facts desc).2.2.2 (live c desc) policy created) installed⟩
  obtain ⟨_, _, same⟩ := SchemaRules.Then.ok created
  cases same
  obtain ⟨_, _, ⟨_, same⟩ | ⟨_, bad⟩⟩ := installed
  · cases same; exact desc
  · cases bad

/-- What each event supplies in the state it meets: a representable caller held in memory with the current
    policy, canonical alias targets, and memory for the plan. -/
def Fits (i : Installation) (s : server.Server) : Input → Prop
  | .replace _ => True
  | .immediate caller call => Invocation s caller ∧ CallInput i call (alloc.vec.Vec.new _)
  | .rpc caller _ call aliases => Invocation s caller ∧ CallInput i call aliases
  | .point caller _ _ target => Invocation s caller ∧ ∀ n, target = some n → Canonical n

theorem Fits.admissible {i s input} (h : Fits i s input) : Admissible i Bound s input := by
  cases input with
  | replace => trivial
  | immediate => exact ⟨h.1, call_binding h.2⟩
  | rpc => exact ⟨h.1, call_binding h.2⟩
  | point => exact h

def Supplied (i : Installation) : server.Server → List Input → Prop
  | _, [] => True
  | s, x :: xs => Fits i s x ∧ ∀ out, Rule Bound s x out → Supplied i out.2 xs

theorem Supplied.presented {i} : ∀ {events s}, Supplied i s events → Presented i Bound s events
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1.admissible, fun out step => (h.2 out step).presented⟩

/-- **Every service life has one outcome.** Start-up gives one result. If the service starts, any interleaving
    of policy edits, calls by any principals, and point checks runs to completion. Each event's answer and the
    state it leaves are exactly those the rules give, and every pending answer can be resumed by any evidence
    in exactly one way. -/
theorem service_exact {i : Installation} (policy : PolicyInput i.policy)
    (live : ∀ c, Interpreted i (.Ok c) → Resident c) :
    ∃ start, boot i = .ok start ∧ (∀ r, Boots i r ↔ r = start) ∧
      ∀ s, start = .running s → Current i s ∧ ∀ events, Supplied i s events →
        ∃ results last, History.Trace (History.Executes invoke) s events results last ∧
          (∀ ys t, History.Trace (Rule Bound) s events ys t ↔ ys = results ∧ t = last) ∧
          Current i last ∧
          ∀ out ∈ results, Current i out.2 ∧ ∀ reply, (out.1 = .immediate reply ∨ ∃ pin, out.1 = .rpc pin reply) →
            ∀ observations, HistoryRepresentation observations →
              ∃ final remaining, ObservationCalls observations reply final remaining ∧ LiveReply final ∧
                remaining <:+ observations ∧
                ∀ r rest, Consume Resumes observations reply r rest ↔ r = final ∧ rest = remaining := by
  obtain ⟨start, _, run, rfl, only⟩ := boot_exact policy live
  refine ⟨start, run, only, fun s same => ?_⟩
  have current := Boots.current policy live ((only _).mpr same.symm)
  refine ⟨current, fun events supplied => ?_⟩
  obtain ⟨results, last, exec, ends, all, law⟩ := history current events supplied.presented
  refine ⟨results, last, exec, fun ys t => (law ys t).2, ends, fun out mem => ⟨(all out mem).1, ?_⟩⟩
  intro reply shape observations rep
  have ready := (all out mem).2
  refine consume (initial := reply) ?_ rep
  rcases shape with h | ⟨_, h⟩ <;> rw [h] at ready <;> exact ready

#print axioms authorize_exact
#print axioms service_exact
end AuthzProof.Authorization
