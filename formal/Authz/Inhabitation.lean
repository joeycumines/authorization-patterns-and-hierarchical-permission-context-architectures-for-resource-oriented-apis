import Authz.EndpointExample
import Authz.ClientSoundness
import Authz.SingleSnapshot
import Authz.Direct
import Authz.ListingOrder
import Authz.PolicyStore
import Authz.Lookup
import Authz.AliasSoundness

/-! Inhabitation witnesses.

Every major theorem in this development is conditional: it assumes its
preconditions (a well-formed descriptor, an admissible policy store, valid key
domains, a conforming snapshot reply, ...). A conditional theorem says nothing
about a system in which its preconditions cannot hold. This module gives the
load-bearing preconditions concrete, non-trivial inhabitants wherever the
kernel can check them.

Constructive witnesses are ordinary theorems below. `Descriptor.WellFormed` and
`PolicyStore.admissible` are proved in the kernel for the minimal descriptor in
this module. The larger endpoint-scale descriptor is recorded with an executable
`#guard`, because the kernel leaves its `declared_methods` loop stuck.
`decodeSnapshotToken` is kernel-reducible since the structural splitter replaced
`String.splitOnAux`, so decoded-token premises are kernel theorems. `native_decide` would
discharge the stuck cases, but the repository's axiom audit forbids it (only
`propext`, `Classical.choice` and `Quot.sound` are allowed). -/

namespace Authz.Inhabitation

open Authz

/-! ## Key domains (§4.4)

A one-key domain with a single binding pattern. -/

def demoKeys : KeyDomains :=
  ⟨[("widgets.get", [[.lit "widgets", .var "w"]])], [[.lit "widgets", .var "w"]]⟩

theorem demoKeys_valid : ValidKeyDomains demoKeys := by
  intro k d known p hp
  have kd : k = "widgets.get" ∧ d = [[.lit "widgets", .var "w"]] := by
    simp only [demoKeys, KeyDomains.lookup, List.lookup] at known
    split at known
    · rename_i hk
      exact ⟨by simpa using hk, Option.some.inj known.symm⟩
    · contradiction
  obtain ⟨rfl, rfl⟩ := kd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  subst hp
  decide

/-! ## Descriptor well-formedness (§4.2)

The endpoint example declares two resource types and two standard methods.
`Descriptor.valid` is executable but its `declared_methods` loop is stuck for
the kernel, so the equality is recorded as an executable check. -/

def demoDescriptor : Descriptor := EndpointExample.descriptor (.var "config")

#guard demoDescriptor.valid

/-! ## Admissible policy store (§3.6, §5)

One root binding for a permit whose key reaches a served binding domain. -/

def demoStore : PolicyStore := {
  descriptor := some demoDescriptor,
  bindings := [{ scope := .serviceRoot, recipient := .subject "alice", keys := ["configs.get"] }] }

#guard demoStore.admissible

/-! ## Kernel witnesses for well-formedness and admissibility

A minimal service: one resource type and one read-only handler-policy RPC. Its
`valid` predicate reduces in the kernel, so `WellFormed` is a theorem, not a
`#guard`. An admissible store under it places a real binding at a resource
scope (the binding carries no keys, since the handler policy declares none). -/

namespace Minimal

def source : PartialSource :=
  { standard := some false, handlerPolicy := some "p", failedRequests := some false,
    clientStreaming := some false, serverStreaming := some false, explicitRequirements := some false,
    imported := some false }

def method : MethodDecl :=
  { name := "M", disposition := .handlerPolicy, effect := .readOnly, requirements := [],
    partialSource := some source, handlerPolicy := some "p", requestFields := some [], noSideEffects := true }

def sourceMethod : SourceMethod :=
  { serviceIndex := 0, required := false, imported := false, hasAuthorization := true, unimplemented := false,
    standard := false, requirements := none, handlerPolicy := some "p", response := none, importSignature := none }

def pattern : Pattern := [.lit "things", .var "t"]

def resource : ResourceDecl :=
  { resourceType := "min.example/Thing", plural := some "things", patterns := [pattern], protoMessage := none }

def descriptor : Descriptor :=
  { service := "min.example", resources := [resource], methods := [method],
    resourceSources := some [("min.example/Thing", false)],
    guardSources := some [], fieldGuardsEnabled := false, rejectUnhandledFieldGuards := false,
    declaredMethods := some [("M", MethodDeclarations.sources [sourceMethod])] }

theorem descriptor_wellFormed : descriptor.WellFormed := by
  unfold Descriptor.WellFormed
  decide

def binding : PolicyBinding :=
  { scope := .resource ["things", "t1"], recipient := .subject "alice", keys := [] }

def store : PolicyStore := { descriptor := some descriptor, bindings := [binding] }

theorem store_admissible : store.admissible = true := by decide

end Minimal

/-! ## Instances of the descriptor theorems

The minimal descriptor satisfies each theorem's premises, so their conclusions
hold on a real descriptor rather than being vacuous. -/

theorem demoRegisteredServiceDerived :
    Minimal.descriptor.derivedService? = some "min.example" :=
  Descriptor.registered_service_derived Minimal.descriptor_wellFormed

theorem demoRegisteredSourceSignature :
    Minimal.descriptor.guardSources.isSome ∧ Minimal.descriptor.declaredMethods.isSome ∧
      Minimal.method.hasSourceSignature :=
  Descriptor.registered_source_signature Minimal.descriptor_wellFormed (by simp [Minimal.descriptor])

theorem demoProjectContextValid :
    let ctx := projectContext [] Minimal.descriptor.keyDomains.entries
      Minimal.descriptor.resourcePatterns [] .scopedClaims (fun _ => {})
    contextValid Minimal.descriptor.keyDomains .scopedClaims
      ⟨ctx.anchor, ctx.claims, none, some [[]]⟩ :=
  Descriptor.projectContext_valid Minimal.descriptor_wellFormed [] [] .scopedClaims (fun _ => {})
    (by decide) (by rfl)

/-! ## Instances of the policy-store theorems -/

theorem demoPolicyTraceAdmissible : (Minimal.store.run []).admissible = true :=
  policy_trace_admissible Minimal.store_admissible []

theorem demoReachableGrantSites :
    Minimal.store.validSite Minimal.binding.scope = true :=
  reachable_grant_sites Minimal.store_admissible [] Minimal.binding (by simp [PolicyStore.run, Minimal.store])

theorem demoCanNameResourceSound : Nameable Minimal.store "alice" [] :=
  canName_resource_sound Minimal.store "alice" [] (by decide)

theorem demoAdmissibleNoPrivateObstruction (subject key : String) (anchor : Path) (opts : ProjectOptions) :
    (Minimal.store.rulesFor subject).any
      (privateObstruction (Minimal.store.projectionOptions subject anchor key opts) key anchor) = false :=
  admissible_no_private_obstruction Minimal.store_admissible subject key anchor opts
    (by simp [PolicyStore.nonprojecting, Minimal.store])

/-! ## Claims and regions (§3.6) -/

def demoClaim : Claim :=
  ⟨"widgets.get", .allow, ["companies", "A"], [["companies", "A", "teams", "C"]]⟩

theorem demoClaim_wellFormed : demoClaim.WellFormed := by
  unfold Claim.WellFormed
  change (∀ h ∈ demoClaim.holes, demoClaim.path <+: h ∧ demoClaim.path ≠ h) ∧
    (∀ x ∈ demoClaim.holes, ∀ y ∈ demoClaim.holes, x <+: y → x = y)
  simp [demoClaim]

/-! ## Accepted contexts and complete root snapshots (§4.1, §4.4) -/

def demoContext : ClientContext := ⟨[], [], none, some [[]]⟩

theorem demoContext_valid : contextValid demoKeys .grantShaped demoContext = true := by
  decide

def demoRootReply : RootReply :=
  ⟨⟨"widgets.example", "etag", "alice", "v1:auth:1:5", 1000, .grantShaped, [demoContext]⟩, false, 1⟩

theorem demoRootReply_complete : demoRootReply.complete demoKeys "widgets.example" 0 = true := by
  decide

/-! ## Snapshot revisions (§3.8)

The reference v1 codec is `v1:{authority}:{epoch}:{counter}`. Its decoding is a
kernel-checked property through the structural splitter. -/

def demoRevision : Revision := ⟨"auth", 1, 5⟩
def demoFloorRevision : Revision := ⟨"auth", 1, 3⟩
def demoServer : RevisionServer := ⟨demoRevision, 0⟩

theorem demoDecode : decodeSnapshotToken "v1:auth:1:5" = some demoRevision := by decide

theorem demoFloorDecode : decodeSnapshotToken "v1:auth:1:3" = some demoFloorRevision := by decide

theorem demoServer_serves : demoServer.serves demoFloorRevision = true := by
  simp [RevisionServer.serves, demoServer, demoRevision, demoFloorRevision]

/-- The preconditions of `served_later` are satisfied and its conclusion holds. -/
theorem demoServedLater : demoFloorRevision.le (fun _ => 0) demoRevision := by
  have h := served_later (rank := fun _ => 0) (s := demoServer) (floor := demoFloorRevision) demoServer_serves
    (by simp [demoServer, demoRevision, demoFloorRevision])
  simpa [demoServer, demoRevision] using h

/-! ## Canonical wire fields (§4.1, §4.2)

A one-context, one-claim response with a single one-entry key set. -/

def demoResponse : Query.Response :=
  ⟨⟨"widgets.example", "alice", "etag", "v1:auth:1:5", 1000000⟩, .scopedClaims,
   [⟨1, ["widgets.get"]⟩],
   [⟨["companies", "A"], [["companies", "A"]],
     [⟨⟨.allow, .resource ["companies", "A"], []⟩, 1⟩], false⟩]⟩

theorem demoCanonicalFields : GroupedReply.CanonicalFields demoResponse := by
  apply GroupedReply.canonical_fields_of_lexical
  · intro ks hks
    simp [demoResponse] at hks
    subst hks
    decide
  · intro c hc
    simp [demoResponse] at hc
    subst hc
    decide
  · intro c hc g hg
    simp [demoResponse] at hc
    subst hc
    rcases List.mem_cons.mp hg with rfl | hg
    · decide
    · simp at hg
  · intro c hc g hg s hs
    simp [demoResponse] at hc
    subst hc
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      subst hs
      decide
    · simp at hg

/-! ## Policy-indexed client state (§4.4)

A single accepted projected frame is a produced state: every claim in it came
from the projector at the identity the frame names. -/

def demoPolicy : PolicyHistory := fun _ => []

def demoProducedState : ClientState :=
  { service := "widgets.example", session := "s", subject := some "alice",
    history := [⟨1, projectedReply demoPolicy demoKeys
      ⟨"widgets.example", "etag", "alice", "v1:auth:1:5", 1000, .grantShaped, []⟩
      [[]] (fun _ _ => {})⟩] }

theorem demoProducedState_origin : ProducedState demoPolicy demoKeys demoProducedState := by
  intro f hf
  simp [demoProducedState] at hf
  subst hf
  exact ⟨rfl, rfl, projectedReply_origin demoPolicy demoKeys _ [[]] (fun _ _ => {}) demoKeys_valid⟩

/-! ## Query views and worlds (§4.4) -/

def demoView : Query.View :=
  { keys := [], resources := [[.lit "widgets", .var "w"]], profile := .scopedClaims,
    options := fun _ _ => {}, indirect := fun _ => false }

def demoWorld : Query.World :=
  { rules := [], resolve := fun _ => none, ownsAlias := fun _ _ _ => false, canReadNow := fun _ _ => false }

theorem demoValidMappings : Query.ValidMappings demoView demoWorld := by
  intro p hp
  simp [Query.View.indirectAt, demoView] at hp

/-! ## Policy-store query agreement (§3.6, §4.4)

Two identical stores with an empty asked list agree on every public input. -/

theorem demoQueryAgreement :
    demoStore.QueryAgreement demoStore "alice" demoView demoWorld demoWorld [] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp [Query.View.indirectAt, PolicyStore.queryView, demoView] at hp
  · intro p site target mapping
    simp [Query.View.indirectAt, PolicyStore.queryView, demoView] at site
  · intro p site target mapping
    simp [Query.View.indirectAt, PolicyStore.queryView, demoView] at site
  · intro anchor member k d known projecting
    simp [Query.resolveNames] at member

/-! ## Fact completions, authorization results and selector floors -/

theorem demoFactsExtends (f : Facts) : Facts.Extends f f :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem demoAuthorization_complete :
    (⟨"PROCEED", none, none, [], none⟩ : Authorization).complete = true := by
  decide

theorem demoSelectionFloor (keys : KeyDomains) (q : Path) (s : ClientState) :
    SelectionFloor 0 keys q s :=
  ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem demoSerialsBounded : SerialsBounded ({ service := "svc", session := "s" } : ClientState) := by
  intro f hf
  simp at hf

def freshBase : RootClient := { service := "svc", session := "sess" }
def freshNext : RootClient := { freshBase with generation := 1, pending := some 1 }

theorem demoRootFresh : RootFresh freshBase freshNext := by
  refine ⟨by simp [freshBase, freshNext], ?_, Or.inl rfl⟩
  intro p hp
  simp [freshNext] at hp
  subst hp
  simp [freshBase]

/-! ## Concrete pattern matches and paths (§3.4, §4.2)

The same witnesses satisfy the `matches` / `contains` / `pathOk` premises the
binding theorems take. -/

theorem demoPathOk : pathOk ["companies", "A"] = true := by decide

theorem demoPatternMatches :
    Pattern.matches [.lit "widgets", .var "w"] ["widgets", "w1"] = true := by decide

theorem demoDomainContains :
    Domain.contains [[.lit "widgets", .var "w"]] ["widgets", "w1"] = true := by decide

/-! ## Durable naming (§3.6) -/

theorem demoNameable (s : PolicyStore) (holder : String) : Nameable s holder [] := .root

/-! ## Downward monotonicity (§1.4)

The additive grant policy is downward-monotone; this is the hypothesis of the
forward direction of Theorem 1.1(1). -/

theorem demoDownwardMonotone :
    DownwardMonotone [[.lit "widgets", .var "w"]] (AdditiveAllow [GrantSite.serviceRoot]) := by
  intro s _ here
  exact ancestor_permit_universal here

/-! ## Request offers (§4.4)

One concrete request reaches ALLOW and another reaches DENY through the
executable offer function, so neither verdict is vacuous. -/

def offerKeys : KeyDomains := demoKeys

def offerState : ClientState :=
  { service := "widgets.example", session := "s", subject := some "alice", token := some "tok", serial := 1,
    history := [⟨1, ⟨"widgets.example", "etag", "alice", "tok", 100, .scopedClaims,
      [⟨[], [⟨"widgets.get", .allow, [], []⟩], none, some [[]]⟩]⟩⟩] }

def offerReq : ActiveRequirement :=
  ⟨⟨"widgets.example/Widget", "get", .read, false⟩,
   [⟨"widgets.get", ["widgets", "w1"], [[.lit "widgets", .var "w"]], 2, some []⟩], false⟩

theorem demoOffer_allow : offer offerState offerKeys none [offerReq] 0 = .allow := by
  decide

def denyState : ClientState :=
  { offerState with history := [⟨1, ⟨"widgets.example", "etag", "alice", "tok", 100, .scopedClaims,
      [⟨[], [⟨"widgets.get", .deny, [], []⟩], none, some [[]]⟩]⟩⟩] }

theorem demoOffer_deny : offer denyState offerKeys none [offerReq] 0 = .deny := by
  decide

/-! ## Request evidence (§4.4)

The ALLOW and DENY offer verdicts above are carried into the `RequestAllowed`
and `RequestDenied` predicates that the T2 offer theorems conclude. -/

def demoFacts : Path → Facts := fun _ => {}

def demoPermitRule : Rule := { path := [], keys := ["widgets.get"], effect := .permit }
def demoAllowPolicy : PolicyHistory := fun _ => [demoPermitRule]

theorem demoRequestAllowed :
    RequestAllowed offerState offerKeys none [offerReq] 0 demoAllowPolicy .failClosed demoFacts := by
  refine ⟨"tok", ⟨by simp, ?_⟩, ?_⟩
  · intro r hr
    simp at hr
    subst hr
    rfl
  · intro r hr
    simp at hr
    subst hr
    refine ⟨by decide, by simp [offerReq], ?_⟩
    intro b hb
    simp [offerReq] at hb
    subst hb
    refine ⟨["widgets", "w1"], [[.lit "widgets", .var "w"]], ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · simp [offerKeys, demoKeys, KeyDomains.lookup]
    · decide
    · exact ⟨["widgets", "w1"], by decide, by decide⟩
    · intro x hx hq
      have ok : pathOk x = true := Domain.contains_pathOk hx
      have empty : pathOk ([] : Path) = true := rfl
      have app : applies "widgets.get" x
          { path := [], keys := ["widgets.get"], effect := GrantEffect.permit } = true := by simp [applies]
      simp [decide, decideApplied, Rule.blocks, Rule.grants, Rule.evaluate, ok, empty, app,
        demoPermitRule, ClientState.policyAt, demoAllowPolicy, offerState, demoFacts]

theorem demoRequestDenied :
    RequestDenied offerState offerKeys (some []) [offerReq] 0 demoAllowPolicy .failClosed demoFacts :=
  Or.inl ⟨offerReq, by simp, by simp [Ceiling.permits]⟩

/-! ## Applying the ordering theorems

Both are instantiated on concrete states, so their hypotheses are inhabited and
their conclusions are not vacuous. -/

theorem demoNoResurrection (keys : KeyDomains) (q : Path) (s : ClientState) (events : List ClientEvent) :
    SelectionFloor 0 keys q (runTrace s events) :=
  no_resurrection (demoSelectionFloor keys q s) events

theorem demoTraceSerialsBounded (events : List ClientEvent) :
    SerialsBounded (runTrace { service := "svc", session := "s" } events) :=
  trace_serials_bounded (by
    intro f hf
    simp at hf) events

/-! ## Direct additive projection (§3.5) -/

def demoGrant : Grant :=
  { site := .resource "companies" [], effect := .permit,
    selectors := [{ resourceType := some "widgets.example/Widget", kind := .accessClass .read }] }

theorem demoDirectGrants_accepts : directGrants demoDescriptor [] [demoGrant] = some [demoGrant] := by
  decide

/-! ## Premise witnesses for named theorems

Each theorem below is an instance of a major theorem with every premise
supplied, so the row is witnessed rather than merely listed. -/

def demoKeyInfo : KeyInfo := ⟨"a.example/A", "get", .read, false⟩

def emptyDescriptor : Descriptor := { service := "x.example", resources := [], methods := [] }

def demoPermitGrant : Grant :=
  { site := .serviceRoot, effect := .permit, selectors := [{ resourceType := none, kind := .accessClass .read }] }

theorem demoAncestorPermit :
    UniversalAt [] (AdditiveAllow [GrantSite.serviceRoot]) [] :=
  ancestor_permit_universal ⟨GrantSite.serviceRoot, List.mem_singleton_self _, List.nil_prefix⟩

theorem demoFreshIdFresh : freshId ["x"] ≠ "x" :=
  freshId_fresh (List.mem_singleton_self "x")

theorem demoForbidIgnoresCeiling :
    ({( { site := GrantSite.serviceRoot, effect := GrantEffect.forbid, selectors := [] } : Grant) with ceiling := some []}).selects demoKeyInfo =
      ({ site := GrantSite.serviceRoot, effect := GrantEffect.forbid, selectors := [] } : Grant).selects demoKeyInfo :=
  Grant.forbid_ignores_ceiling _ rfl _ _

theorem demoNarrowGrantSelects :
    (narrowGrant [] demoPermitGrant).selects demoKeyInfo =
      (demoPermitGrant.selects demoKeyInfo &&
        (ceilingsAt [] demoPermitGrant.site.path).all (·.ceiling.permits demoKeyInfo)) :=
  narrowGrant_selects [] rfl _

theorem demoDirectRulesRejects :
    directRules [{ path := [], keys := [], effect := .forbid }] = none :=
  directRules_rejects (r := { path := [], keys := [], effect := .forbid })
    (List.mem_singleton_self _) (by simp)

theorem demoDirectGrantsRejectsNonadditive :
    directGrants emptyDescriptor [] [{ site := .serviceRoot, effect := .forbid, selectors := [] }] = none :=
  directGrants_rejects_nonadditive (g := { site := .serviceRoot, effect := .forbid, selectors := [] })
    (List.mem_singleton_self _) (by decide)

theorem demoDirectGrantsRejectsInvalidCeilingSite :
    directGrants emptyDescriptor [{ site := .resource "bad" [], ceiling := none }] [] = none :=
  directGrants_rejects_invalid_ceiling_site (d := emptyDescriptor) (c := { site := .resource "bad" [], ceiling := none })
    (List.mem_singleton_self _) (by decide)

def badCeiling : Ceiling := some [{ resourceType := some "bad", accessClass := .read }]

theorem demoDirectGrantsRejectsInvalidCeiling :
    directGrants emptyDescriptor [{ site := .serviceRoot, ceiling := badCeiling }] [] = none :=
  directGrants_rejects_invalid_ceiling
    (bad := Or.inl ⟨_, List.mem_singleton_self _, by decide⟩)

theorem demoBlockingRuleDenies :
    decide .failClosed {} [{ path := [], keys := ["k"], effect := .forbid }] "k" [] = .deny :=
  blocking_rule_denies (r := { path := [], keys := ["k"], effect := .forbid })
    (List.mem_singleton_self _) (by decide) (by decide)

theorem demoDecideAllowOfMoreFacts :
    decide .failClosed {} [{ path := [], keys := ["k"], effect := .permit }] "k" [] = .allow :=
  decide_allow_of_more_facts (more := ⟨fun _ _ h => h, fun _ _ h => h⟩) (by decide)

theorem demoNonemptyRegion :
    Domain.nonemptyRegion [[.lit "a", .var "x"]] [] [] = true := by
  apply (Domain.nonemptyRegion_iff (d := [[.lit "a", .var "x"]]) (by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp
    decide)).mpr
  exact ⟨["a", "b"], by decide, List.nil_prefix, by simp⟩

theorem demoHiddenRead :
    Disclosure.errorPayload (Disclosure.read .needsRow false (some ⟨[], "w1", false⟩)) "svc" "widgets.get" "w1" =
      Disclosure.errorPayload (Disclosure.read .needsRow false none) "svc" "widgets.get" "w1" :=
  Disclosure.hidden_read ⟨[], "w1", false⟩ rfl _ _ _

theorem demoOtherCollection :
    Disclosure.lookup ["c"] "w" [⟨["other"], "w", true⟩] = Disclosure.lookup ["c"] "w" [] :=
  Disclosure.other_collection ⟨["other"], "w", true⟩ [] ["c"] "w" (by simp)

theorem demoStaleGenerationDiscard :
    acceptSnapshot { service := "svc", session := "s" } { session := "s", generation := 1, minToken := none }
      ⟨"svc", "etag", "alice", "tok", 100, .grantShaped, []⟩ 0 .grantShaped =
    { service := "svc", session := "s" } :=
  stale_generation_discard (by decide) _ _ _

theorem demoForeignOrExpiredDiscard :
    acceptSnapshot { service := "svc", session := "s" } { session := "s", generation := 0, minToken := none }
      ⟨"svc", "etag", "alice", "tok", 0, .grantShaped, []⟩ 0 .grantShaped =
    { service := "svc", session := "s" } :=
  foreign_or_expired_reply_discard
    (s := { service := "svc", session := "s" })
    (r := ⟨"svc", "etag", "alice", "tok", 0, .grantShaped, []⟩) (now := 0)
    (h := Or.inr (Nat.le_refl 0)) ({ session := "s", generation := 0, minToken := none } : SnapshotTicket) .grantShaped none

theorem demoRootClearedUnloaded (keys : KeyDomains) (key : String) (q : Path) (now : Nat) :
    (RootClient.evaluate { service := "svc", session := "s" } keys key q now) = .unloaded :=
  root_cleared_unloaded rfl keys key q now

def expiredFrame : Frame :=
  ⟨1, ⟨"svc", "etag", "alice", "tok", 0, .grantShaped, []⟩⟩

theorem demoRootExpiredUnloaded (keys : KeyDomains) (key : String) (q : Path) :
    (RootClient.evaluate { service := "svc", session := "s", active := some expiredFrame } keys key q 0) =
      .unloaded :=
  root_expired_unloaded rfl (Nat.le_refl 0) keys key q

theorem demoTraceBounds (events : List ClientEvent) :
    ∀ f ∈ (runTrace { service := "svc", session := "s" } events).history,
      f.serial ≤ (runTrace { service := "svc", session := "s" } events).serial :=
  trace_bounds_frame_serial _ events (by intro f hf; simp at hf)

theorem demoScopedClaimsCannotProveGrantShaped (key : String) (q : Path) (d : Domain) (now : Nat) :
    targetVerdict key q d [] now (some .grantShaped) = .unloaded ∧
      scopeVerdict key q d [] now (some .grantShaped) = .unloaded :=
  scoped_claims_cannot_prove_grant_shaped (contexts := []) (by intro c hc; simp at hc) key q d now

theorem demoOldSessionDiscard :
    acceptSnapshot { service := "svc", session := "s" }
      { session := "other", generation := 0, minToken := none }
      ⟨"svc", "etag", "alice", "tok", 100, .grantShaped, []⟩ 0 .grantShaped =
    { service := "svc", session := "s" } :=
  old_session_discard (by simp)

theorem demoDispatchServiceDiscard :
    acceptSnapshot { service := "svc", session := "s" }
      { session := "s", generation := 0, minToken := none, service := some "other" }
      ⟨"svc", "etag", "alice", "tok", 100, .grantShaped, []⟩ 0 .grantShaped =
    { service := "svc", session := "s" } :=
  dispatch_service_or_ceiling_discard (Or.inl ⟨"other", rfl, by simp⟩) _ _ _ _

def demoCtxA : ClientContext := ⟨["x"], [], none, some [["x"]]⟩

theorem demoDuplicateContextDiscard :
    acceptSnapshot { service := "svc", session := "s" }
      { session := "s", generation := 0, minToken := none }
      ⟨"svc", "etag", "alice", "tok", 100, .scopedClaims, [demoCtxA, demoCtxA]⟩ 0 .scopedClaims =
    { service := "svc", session := "s" } := by
  apply duplicate_context_identity_discard (name := ["x"])
  decide

def rootAllowFrame : Frame :=
  ⟨1, ⟨"widgets.example", "etag", "alice", "tok", 100, .grantShaped,
    [⟨[], [⟨"widgets.get", .allow, [], []⟩], none, some [[]]⟩]⟩⟩

def rootAllowState : RootClient :=
  { service := "widgets.example", session := "s", active := some rootAllowFrame }

theorem demoRootAllow :
    (RootClient.evaluate rootAllowState demoKeys "widgets.get" ["widgets", "w1"] 0) = .allow := by
  decide

theorem demoRootAllowProvenance :
    ∃ f, rootAllowState.active = some f ∧ 0 < f.reply.expires ∧
      winner [f] demoKeys ["widgets", "w1"] = some f :=
  root_allow_provenance demoRootAllow

theorem demoRootOffers : RootClient.offer rootAllowState demoKeys none [offerReq] 0 = .allow := by
  decide

theorem demoRootOfferProvenance :
    ∃ f, rootAllowState.active = some f ∧ 0 < f.reply.expires :=
  root_offer_provenance demoRootOffers

theorem demoDirectGrantsAdditive : ([demoGrant] : List Grant).all Grant.additive = true :=
  directGrants_additive demoDirectGrants_accepts

theorem demoDirectClaimWithin :
    ([] : Path) <+: (⟨"widgets.get", .allow, [], []⟩ : Claim).path :=
  direct_claim_within (rules := [{ path := [], keys := ["widgets.get"], effect := .permit }])
    (key := "widgets.get") (anchor := []) (d := [[.lit "widgets", .var "w"]])
    (c := ⟨"widgets.get", .allow, [], []⟩) (by
      simp [directClaims, directScope, Pattern.reach, Pattern.consume])

theorem demoUniversalPermitFixedResource :
    ∃ g ∈ [GrantSite.resource "a" []], FixedResourceBelow [.lit "a", .var "x"] [] g ∧
      g.path <+: ["a", "b"] :=
  universal_permit_fixed_resource (d := [[.lit "a", .var "x"]]) (s := [])
    (sites := [GrantSite.resource "a" []])
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; decide)
    (by
      intro y hy hpre
      obtain ⟨p, hp, hm⟩ := List.any_eq_true.mp hy
      simp only [List.mem_singleton] at hp
      subst hp
      cases y with
      | nil => simp [Pattern.matches] at hm
      | cons hd tl =>
        simp only [Pattern.matches, Atom.accepts, Bool.and_eq_true] at hm
        refine ⟨GrantSite.resource "a" [], List.mem_singleton_self _, ?_⟩
        have same := beq_iff_eq.mp hm.1.2
        subst same
        exact ⟨tl, rfl⟩)
    (by intro h
        rcases h with ⟨g, hg, hit⟩
        simp only [List.mem_singleton] at hg
        subst hg
        simp [GrantSite.path] at hit)
    (p := [.lit "a", .var "x"]) (hp := List.mem_singleton_self _)
    (x := ["a", "b"]) (hm := by decide) (hbelow := List.nil_prefix)

def demoDirectRequirement : Requirement :=
  { key := "configs.get", info := ⟨"demo.example/Config", "get", .read, false⟩,
    patterns := [[.lit "configs", .var "config"]], field := some "name" }

theorem demoDirectRequirement_member : demoDirectRequirement ∈ demoDescriptor.requirements := by
  decide

theorem demoConfigDomainContains :
    Domain.contains (demoDescriptor.domain "configs.get") ["configs", "c1"] = true := by
  decide

theorem demoDirectGrantsExact :
    decideGrants demoDescriptor [demoGrant] demoDirectRequirement ["configs", "c1"] =
      scopedDecision demoDescriptor [] [demoGrant] demoDirectRequirement ["configs", "c1"] :=
  directGrants_exact demoDirectRequirement_member demoConfigDomainContains demoDirectGrants_accepts

theorem demoDirectGrantsExactUnderCeiling :
    decideGrants demoDescriptor [demoGrant] demoDirectRequirement ["configs", "c1"] =
      (Ceiling.permits (none : Ceiling) demoDirectRequirement.info &&
        scopedDecision demoDescriptor [] [demoGrant] demoDirectRequirement ["configs", "c1"]) :=
  directGrants_exact_under_ceiling demoDirectRequirement_member demoConfigDomainContains
    (by simpa [Grant.underCeiling, Ceiling.intersect, demoGrant] using demoDirectGrants_accepts)

def conflictKeys : KeyDomains :=
  ⟨[("widgets.get", [[.lit "widgets", .var "w"]])], [[.lit "widgets", .var "w"]]⟩

def conflictAllow : Claim := ⟨"widgets.get", .allow, [], []⟩
def conflictDeny : Claim := ⟨"widgets.get", .deny, ["widgets", "w2"], []⟩

def conflictCtxAllow : ClientContext := ⟨[], [conflictAllow], none, some [[]]⟩
def conflictCtxDeny : ClientContext := ⟨["widgets", "w2"], [conflictDeny], none, some [["widgets", "w2"]]⟩

def conflictFrame : Frame :=
  ⟨1, ⟨"widgets.example", "etag", "alice", "tok", 100, .scopedClaims,
    [conflictCtxAllow, conflictCtxDeny]⟩⟩

def conflictState : ClientState :=
  { service := "widgets.example", session := "s", subject := some "alice", token := some "tok",
    serial := 1, history := [conflictFrame] }

theorem demoConflictAtName :
    (evaluate conflictState conflictKeys "widgets.get" ["widgets", "w2"] 0).result = .unloaded :=
  conflict_at_name (s := conflictState) (keys := conflictKeys) (key := "widgets.get")
    (q := ["widgets", "w2"]) (d := [[.lit "widgets", .var "w"]]) (f := conflictFrame)
    (a := conflictAllow) (b := conflictDeny) (x := ["widgets", "w2"])
    (known := rfl) (wf := by decide) (wins := by decide)
    (ca := by decide) (cb := by decide) (allow := rfl) (deny := rfl)
    (hx := by decide) (hq := by decide) (ha := by decide) (hb := by decide) (now := 0)

theorem demoHiddenIndirectRead :
    Disclosure.errorPayload (Disclosure.zeroMatchStatus { region := .needsRow, nonprojectingKey := true })
        "svc" "k" "n" =
      Disclosure.errorPayload (Disclosure.readStatus true .deny false) "svc" "k" "n" :=
  Disclosure.hidden_indirect_read { region := .needsRow, nonprojectingKey := true }
    rfl (hk := Or.inl rfl) (hl := Or.inr (by decide)) (hg := Or.inr (by decide)) _ _ _

def subjectState : ClientState :=
  { service := "svc", session := "s", subject := some "alice", token := some "v1:auth:1:3" }

def subjectTicket : SnapshotTicket :=
  { session := "s", generation := 0, minToken := some "v1:auth:1:3" }

def subjectReply : SnapshotReply :=
  { service := "svc", descriptorEtag := "e", subject := "bob", token := "v1:auth:1:5", expires := 100,
    profile := .grantShaped }

theorem demoAcceptedSubjectChangeFloor :
    subjectTicket.minToken = some "v1:auth:1:3" ∧ ("v1:auth:1:3" : String) ≠ "" :=
  accepted_subject_change_floor (s := subjectState) (t := subjectTicket) (r := subjectReply) (n := 0)
    (p := .grantShaped) (token := "v1:auth:1:3") (who := "alice")
    (by decide) rfl rfl (by simp [subjectReply])

theorem demoUnmaskedUpdateWritesAll (request : Lean.Json) (i : Nat) (upsert : Bool) :
    FieldGuards.written
        { name := "U", disposition := .requirements, effect := .mutating, requirements := [],
          writes := some "update" } request i upsert =
      some (FieldGuards.effectiveMask [] (some ["*"]) none upsert) :=
  FieldGuards.unmasked_update_writes_all (m :=
    { name := "U", disposition := .requirements, effect := .mutating, requirements := [],
      writes := some "update" }) rfl (by simp) request i upsert

def ceilingGrant : Grant :=
  { site := .serviceRoot, effect := .permit,
    selectors := [{ resourceType := some "demo.example/Config", kind := .accessClass .read }] }

def scopedCeiling : ScopedCeiling := { site := .resource "configs" ["c"], ceiling := some [] }

def nmPattern : Pattern := [.lit "things", .var "t"]

def nmResource : ResourceDecl :=
  { resourceType := "nm.example/Thing", plural := some "things", patterns := [nmPattern] }

def nmMethod : MethodDecl :=
  { name := "GetThing", disposition := .requirements, effect := .readOnly, requirements := [] }

def nmPrimary : Requirement :=
  { key := "things.get", info := ⟨"nm.example/Thing", "get", .read, false⟩, patterns := [nmPattern] }

def nmPlan : ResourceLookupPlan :=
  { method := nmMethod, primary := nmPrimary, field := "name", supplied := [],
    requirements := [], resource := nmResource, catalog := [nmPattern], pairs := [],
    indirect := false, upsert := false }

def nmRow : ResourceRow := { name := ["things", "t1"] }
def nmStore : LookupStore := {}

def nmPlanAt : ResourceLookupPlan :=
  { nmPlan with supplied := ["things", "t1"], pairs := [(nmPattern, [.lit "things"])] }

def nmRowAt : ResourceRow := { name := ["things", "t1"] }
def nmStoreAt : LookupStore := { rows := [nmRowAt] }

theorem demoLookupChecksPrimaryResolution :
    (candidates nmResource.patterns ["things", "t1"]).isEmpty = false :=
  (lookup_checks_primary_resolution (p := nmPlanAt) (opts := {}) (store := nmStoreAt)
    (rows := [nmRowAt]) (q := ["things", "t1"]) rfl (by decide)).1

theorem demoLookupNonmember :
    selectResourceRows nmPlan {} { nmStore with rows := [nmRow] } =
      selectResourceRows nmPlan {} nmStore :=
  lookup_nonmember (p := nmPlan) (opts := {}) (s := nmStore) (row := nmRow) (q := [])
    rfl (by simp [candidates, Pattern.restrictTarget, nmPlan, nmResource, nmPattern])
    (by simp [storedAsWritten, nmPlan, nmResource, nmRow])

theorem demoConsistentKeys : demoDescriptor.consistentKeys = true := by
  decide

theorem demoRequirementPatternContains :
    Domain.contains demoDirectRequirement.patterns ["configs", "c1"] = true := by
  decide

theorem demoCompiledGrantCeiling (mode : Authority) (facts : Facts) :
    (rulesFromGrants demoDescriptor [] none).any
        (fun rs => decide mode facts rs demoDirectRequirement.key ["configs", "c1"] == .allow) =
      (Ceiling.permits (none : Ceiling) demoDirectRequirement.info &&
        (rulesFromGrants demoDescriptor []).any
          (fun rs => decide mode facts rs demoDirectRequirement.key ["configs", "c1"] == .allow)) :=
  compiled_grant_ceiling demoConsistentKeys demoDirectRequirement_member demoRequirementPatternContains
    [] none mode facts

theorem demoExpandedPolicyUnderCeiling (mode : Authority) (facts : Facts) :
    (unconditionalRulesFromGrants demoDescriptor
        (([] : List Grant).map (·.underCeiling (none : Ceiling)))).any
        (fun rs => decide mode facts rs demoDirectRequirement.key ["configs", "c1"] == .allow) =
      (Ceiling.permits (none : Ceiling) demoDirectRequirement.info &&
        (unconditionalRulesFromGrants demoDescriptor []).any
          (fun rs => decide mode facts rs demoDirectRequirement.key ["configs", "c1"] == .allow)) :=
  expanded_policy_under_ceiling demoConsistentKeys demoDirectRequirement_member demoRequirementPatternContains
    (by decide) [] none mode facts

theorem demoExpandedPolicyExact (mode : Authority) (facts : Facts) :
    (rulesFromGrants demoDescriptor [] none).map
        (fun rs => decide mode facts rs demoDirectRequirement.key ["configs", "c1"]) =
      some (decideApplied mode facts (selectorRulesAt [] demoDirectRequirement.info ["configs", "c1"] none)) :=
  expanded_policy_exact demoConsistentKeys demoDirectRequirement_member demoConfigDomainContains
    (by decide) [] none mode facts (by decide)

theorem demoExpandedProjectionExact :
    (rulesFromGrants demoDescriptor [] none).map
        (fun rs => classify (rs.filter (applies demoDirectRequirement.key ["configs", "c1"]))) =
      some (classify (selectorRulesAt [] demoDirectRequirement.info ["configs", "c1"] none)) :=
  expanded_projection_exact demoConsistentKeys demoDirectRequirement_member demoConfigDomainContains
    [] none (by decide)

theorem demoAdditivePolicyAllowsIff (mode : Authority) (facts : Facts) :
    (rulesFromGrants demoDescriptor [] none).map
        (fun rs => decide mode facts rs demoDirectRequirement.key ["configs", "c1"]) = some .allow ↔
      AdditiveAllow (selectedPermitSites [] none demoDirectRequirement.info) ["configs", "c1"] :=
  additive_policy_allows_iff demoConsistentKeys demoDirectRequirement_member demoConfigDomainContains
    [] (by decide) (by decide) none mode facts

theorem demoDirectGrantsRulesAdditive :
    (rulesFromGrants demoDescriptor [demoGrant] none).all (fun rules => rules.all Rule.additive) = true := by
  cases h : rulesFromGrants demoDescriptor [demoGrant] none with
  | none => rfl
  | some rules => exact directGrants_rules_additive demoDirectGrants_accepts h

theorem demoDirectClaimsExact (mode : Authority) (facts : Facts) :
    decide mode facts [{ path := [], keys := ["widgets.get"], effect := .permit }]
        "widgets.get" ["widgets", "w1"] = .allow ↔
      ∃ c ∈ directClaims [{ path := [], keys := ["widgets.get"], effect := .permit }]
        "widgets.get" [] [[.lit "widgets", .var "w"]], c.path <+: ["widgets", "w1"] :=
  direct_claims_exact (by decide) (by decide) (by decide) List.nil_prefix mode facts

def pubRules : List Rule := [{ path := [], keys := ["widgets.get"], effect := .permit }]
def pubKey : String := "widgets.get"
def pubDomain : Domain := [[.lit "widgets", .var "w"]]
def pubCell : Claim := ⟨pubKey, .allow, [], []⟩

theorem demoGrantShapedPublishesChild :
    Supports (regionClaims pubRules pubKey [] pubDomain { profile := .grantShaped })
      pubKey .allow ["widgets", "w1"] :=
  grantShaped_publishes_child pubRules pubKey [] pubDomain { profile := .grantShaped }
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (c := pubCell) (by decide) rfl rfl (by decide) List.nil_prefix

theorem demoScopedProjectionTotal :
    Supports (regionClaims pubRules pubKey [] pubDomain { profile := .scopedClaims })
      pubKey (classify (pubRules.filter (applies pubKey ["widgets", "w1"]))) ["widgets", "w1"] :=
  scoped_projection_total pubRules pubKey [] pubDomain { profile := .scopedClaims }
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (t := ["widgets", "w1"]) (by decide) List.nil_prefix

theorem demoContextPrivateTwins (profile : Profile) (options : String → ProjectOptions) :
    projectContext [] [] [] [] profile options = projectContext [] [] [] [] profile options :=
  context_private_twins [] [] [] [] [] profile options rfl rfl
    (by intro k d hk; simp at hk)

def oneofArm : FieldMeta := { path := "plan.personal", oneof := some "kind" }
def oneofSibling : FieldMeta := { path := "plan.business", oneof := some "kind" }
def oneofFields : List FieldMeta := [{ path := "plan" }, oneofArm, oneofSibling]

theorem mergeSort_singleton {α : Type} (le : α → α → Bool) (x : α) :
    [x].mergeSort le = [x] :=
  List.mergeSort_of_pairwise (by simp)

theorem mergeCells_single_free (profile : Profile) (c : Claim) (h : c.holes = []) :
    mergeCells profile [c] = [c] := by
  have paths : (([c] : List Claim).map (·.path)).mergeSort (fun p q => p.length >= q.length) = [c.path] := by
    rw [show ([c] : List Claim).map (·.path) = [c.path] from rfl, mergeSort_singleton]
  have kids : (Claim.sameKindChildren c [c]).isEmpty = true := by
    unfold Claim.sameKindChildren
    change (List.filter (fun x => x.key == c.key && x.kind == c.kind && c.holes.contains x.path) [c]).isEmpty = true
    simp [h]
  unfold mergeCells
  dsimp only
  rw [paths]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold mergeAt
  rw [show List.find? (fun x : Claim => x.path == c.path) [c] = some c from by simp]
  dsimp only
  simp only [kids]
  simp

theorem demoNoItemsStaysAtomic (request : Lean.Json) :
    partialFor { name := "M", disposition := .handlerPolicy, effect := .readOnly, requirements := [] } request = false :=
  no_items_stays_atomic rfl rfl request

theorem demoStructuralDenialBeforeRow (k : String) (p : Path) (opts : ServerOptions) :
    policyDeniesBeforeRow [] k p opts = true :=
  structural_denial_before_row (Or.inl (by intro r hr; simp at hr))

theorem demoRequirementsForCongrResolver (d : Descriptor) (m : MethodDecl)
    (unresolved : Path → Option (List Nat)) (guards : GuardBindings) (phase : Option Bool) :
    requirementsFor d m Lean.Json.null unresolved guards (fun _ => .ok (some [])) phase =
      requirementsFor d m Lean.Json.null unresolved guards (fun _ => .ok (some [])) phase :=
  requirementsFor_congr_resolver d m Lean.Json.null unresolved guards phase
    (left := fun _ => .ok (some [])) (right := fun _ => .ok (some [])) (by intro p _; rfl)

theorem demoEffectiveMaskStripsOutputOnly (mask pop : Option (List String)) (upsert : Bool) :
    "owner" ∉ FieldGuards.effectiveMask [{ path := "owner", outputOnly := true }] mask pop upsert :=
  FieldGuards.effectiveMask_strips_output_only (i := 0) (f := { path := "owner", outputOnly := true })
    (by decide) (by decide) rfl

theorem demoEffectiveMaskUnknownPopulation (upsert : Bool) :
    "owner" ∈ FieldGuards.effectiveMask [{ path := "owner" }] none none upsert :=
  FieldGuards.effectiveMask_unknown_population (f := { path := "owner" })
    (by simp) (by decide) (Or.inl rfl)

def searchRule (key : String) : Rule := { path := [], keys := [key], effect := .forbid }

def searchReq (key : String) : Requirement :=
  { key := key, info := ⟨"a.example/A", "search", .read, false⟩, patterns := [[]] }

def searchOpts : ServerOptions := { nonprojecting := fun _ _ => true }

theorem demoSearchRefusalPublic :
    ∃ rule ∈ [searchRule "widgets.get"],
      rule.keys.contains "widgets.get" ∧ rule.finalForbid ∧ rule.hidden = false ∧
        searchOpts.canName rule.path ∧ rule.path.isPrefixOf (wildcardAnchor ["-"]) :=
  search_refusal_public (d := emptyDescriptor) (rules := [searchRule "widgets.get"])
    (r := searchReq "widgets.get") (parent := ["-"]) (opts := searchOpts)
    (refused := by decide) (credential := by decide) (privateRules := by decide)

theorem demoProjectAnchorValidSite :
    Domain.validSite [[.lit "widgets", .var "w"]] [] = true ∧
      ([] : List Rule).all (Domain.validSite [[.lit "widgets", .var "w"]] ·.path) = true ∧
        (⟨"widgets.get", .deny, [], []⟩ : Claim) ∈
          regionClaims [] "widgets.get" [] [[.lit "widgets", .var "w"]] {} :=
  projectAnchor_valid_site (by
    unfold projectAnchor projectResourceKey projectKey
    dsimp only
    rw [show mergeCells .scopedClaims
        (partition [] "widgets.get" (bounds [] "widgets.get" [] [[.lit "widgets", .var "w"]])) =
        [⟨"widgets.get", .deny, [], []⟩] from by
      rw [show partition [] "widgets.get" (bounds [] "widgets.get" [] [[.lit "widgets", .var "w"]]) =
          [⟨"widgets.get", .deny, [], []⟩] from by decide]
      exact mergeCells_single_free _ _ rfl]
    decide)

def configRequest : Lean.Json := Lean.Json.mkObj [("name", Lean.toJson (["configs", "c1"] : Path))]

def predRule : Rule := { path := [], keys := ["configs.get"], effect := .permit, pred := some "owner" }

theorem demoAuthorizeRequestUnhandled :
    let out := authorizeRequest demoDescriptor "GetConfig" configRequest [predRule] {}
    out.residuals ≠ [] → out.decision = "DENY" ∧ out.reason = some "UNHANDLED_RESIDUAL" :=
  authorizeRequest_unhandled (d := demoDescriptor) (name := "GetConfig") (request := configRequest)
    (rules := [predRule]) (opts := {}) rfl

theorem demoDistinctStamps :
    Query.answer demoView demoWorld ⟨"widgets.example", "alice", "etag", "T1", 100⟩ [] ≠
      Query.answer demoView demoWorld ⟨"widgets.example", "alice", "etag", "T2", 100⟩ [] :=
  Query.distinct_stamps demoView demoWorld demoWorld ⟨"widgets.example", "alice", "etag", "T1", 100⟩
    ⟨"widgets.example", "alice", "etag", "T2", 100⟩ [] [] (by simp)

def denyBatchItem : Requirement :=
  { key := "widgets.get", info := ⟨"w.example/Widget", "get", .read, false⟩,
    patterns := [[.lit "configs", .var "c", .lit "items", .var "i"]] }

def denyBatchMethod : MethodDecl :=
  { name := "BatchGetWidgets", disposition := .requirements, effect := .readOnly,
    requirements := [], batchItemBinding := some denyBatchItem,
    batchParentType := some "w.example/Widget", batchLevel := ["parent"],
    requestFields := some [("parent", "childType:w.example/Widget")] }

def denyParentRequest : Lean.Json :=
  Lean.Json.mkObj [("parent", Lean.Json.arr #[.str "configs", .str "c1"])]

def denyOpts : ServerOptions := { names := { failed := fun _ => true } }

def denyBatchDescriptor : Descriptor := { demoDescriptor with methods := [denyBatchMethod] }

theorem denyResolved :
    (resolvedBatchParent denyBatchDescriptor denyBatchMethod denyParentRequest denyOpts).isOk = false := by
  decide

theorem demoBatchRequestStatusParentDenied (rules : List Rule) :
    batchRequestStatus denyBatchDescriptor "BatchGetWidgets" denyParentRequest rules denyOpts = .denied :=
  batchRequestStatus_parent_denied rfl denyResolved rules

theorem demoCanonicalOfferBindings (d : Descriptor) (m : MethodDecl) :
    offerBindings d m (Lean.Json.mkObj []) (fun _ => some []) ({} : ServerOptions).guards =
      serverBindings d m (Lean.Json.mkObj []) {} false ++
        serverBindings d m (Lean.Json.mkObj []) {} true :=
  canonical_offer_bindings d m (Lean.Json.mkObj []) {} (fun p hp => by
    rcases hp with rfl | ⟨v, src, hv⟩
    · rfl
    · cases src with
      | root => cases hv; rfl
      | field name => cases hv
      | item name i => cases hv)

def asWrittenStore : PolicyStore :=
  { descriptor := some demoDescriptor, asWrittenTypes := ["demo.example/Config"] }

theorem demoAsWrittenQueryUsesSuppliedName (subject : String) (v : Query.View) :
    (asWrittenStore.queryView subject v).indirectAt ["configs", "A"] = false :=
  as_written_query_uses_supplied_name (s := asWrittenStore) (p := ["configs", "A"]) (by decide) subject v

def guardDecl : GuardDecl :=
  { field := "owner", key := "widgets.setOwner", info := ⟨"w.example/Widget", "setOwner", .admin, false⟩ }

def writerReq : Requirement :=
  { key := "widgets.update", info := ⟨"w.example/Widget", "update", .update, false⟩,
    patterns := [[.lit "widgets", .var "w"]], field := some "widget.name" }

def upsertReq : Requirement :=
  { key := "widgets.create", info := ⟨"w.example/Widget", "create", .create, false⟩,
    patterns := [[.lit "widgets", .var "w"]], kind := .parent, parentOf := true,
    field := some "widget.name", condition := some "allow_missing" }

def guardedMethod : MethodDecl :=
  { name := "UpdateWidget", disposition := .requirements, effect := .mutating,
    requirements := [writerReq], writerBinding := some writerReq, upsertBinding := some upsertReq,
    fieldGuards := [guardDecl] }

theorem demoGuardCoversUpsertParent :
    ∃ r, (guardDecl, r) ∈ guardedMethod.guardRequirements ∧
      [.lit "widgets", .var "w"] ∈ r.patterns ∧ r.field = writerReq.field ∧ r.key = guardDecl.key :=
  MethodDecl.guard_covers_upsert_parent (m := guardedMethod) (w := writerReq) (u := upsertReq)
    (g := guardDecl) (parent := [.lit "widgets", .var "w"])
    rfl rfl (List.mem_singleton_self _) (by simp [upsertReq])

def listingOldClaim : Claim := ⟨"widgets.get", .allow, [], []⟩
def listingOldCtx : ClientContext := ⟨[], [listingOldClaim], none, some [[]]⟩

def listingOldFrame : Frame :=
  ⟨1, ⟨"widgets.example", "etag", "alice", "old", 100, .scopedClaims, [listingOldCtx]⟩⟩

def listingNewCtx : ClientContext := ⟨[], [], none, some [[]]⟩

def listingNewReply : SnapshotReply :=
  ⟨"widgets.example", "etag", "alice", "new", 100, .scopedClaims, [listingNewCtx]⟩

def listingState : ClientState :=
  { service := "widgets.example", session := "s", serial := 1, history := [listingOldFrame] }

def listingTicket : SnapshotTicket :=
  { session := "s", generation := 0, minToken := none, maxProfile := .scopedClaims }

def listingOldRegion : ListedRegion := ⟨listingOldClaim, "old"⟩

theorem listingAccept :
    snapshotAction listingState listingTicket listingNewReply 0 .scopedClaims ≠ .discard := by
  rw [show snapshotAction listingState listingTicket listingNewReply 0 .scopedClaims = .reset from by
    simp [snapshotAction, listingState, listingTicket, listingNewReply, SnapshotReply.uniqueContexts]
    decide]
  intro h
  cases h

theorem listingCtx :
    listingNewCtx ∈ (Frame.mk (listingState.serial + 1) listingNewReply).selectContexts
      demoKeys (fun _ => true) := by
  decide

theorem demoUsableRegionsNoResurrection :
    listingOldRegion ∉ usableRegions
      (runTrace (acceptSnapshot listingState listingTicket listingNewReply 0 .scopedClaims) [])
      demoKeys "widgets.get" 0 (some .scopedClaims) :=
  usableRegions_no_resurrection listingState listingTicket listingNewReply 0 .scopedClaims demoKeys
    "widgets.get" [[.lit "widgets", .var "w"]] rfl "old" (by decide)
    (by intro f hf; simp [listingState] at hf; subst hf; decide)
    listingAccept listingNewCtx listingCtx [] trivial 0 (some .scopedClaims) listingOldRegion rfl
    (by decide)

theorem demoRootSupersededDiscard (keys : KeyDomains) (r : RootReply) (now : Nat) :
    ({ service := "svc", session := "s" } : RootClient).receive keys
      { session := "other", generation := 0, minToken := none } r now =
    ({ service := "svc", session := "s" } : RootClient) :=
  root_superseded_discard (Or.inl (by simp)) keys r now

def activeStateA : RootClient :=
  { service := "svc", session := "s", generation := 5, lastToken := some "x", active := some rootAllowFrame }

def activeStateB : RootClient :=
  { service := "svc", session := "s", active := some rootAllowFrame }

theorem demoEvaluateActive (keys : KeyDomains) (key : String) (q : Path) (now : Nat) :
    RootClient.evaluate activeStateA keys key q now = RootClient.evaluate activeStateB keys key q now :=
  RootClient.evaluate_active rfl keys key q now

theorem demoRootFloorRetainedOnIncomplete :
    let s : RootClient := { service := "svc", session := "s", pending := some 0, lastToken := some "tok" }
    let t : RootTicket := { session := "s", generation := 0, minToken := none }
    let r : RootReply := ⟨⟨"other", "e", "alice", "tok", 100, .grantShaped, []⟩, false, 1⟩
    (s.receive demoKeys t r 0).lastToken = s.lastToken :=
  root_floor_retained_on_incomplete ⟨rfl, rfl⟩ (by decide)

theorem demoRootIncompleteClears :
    let s : RootClient := { service := "svc", session := "s", pending := some 0 }
    let t : RootTicket := { session := "s", generation := 0, minToken := none }
    let r : RootReply := ⟨⟨"other", "e", "alice", "tok", 100, .grantShaped, []⟩, false, 1⟩
    (s.receive demoKeys t r 0).active = none ∧ (s.receive demoKeys t r 0).pending = none :=
  root_incomplete_clears ⟨rfl, rfl⟩ (by decide)

theorem demoStaleSubjectChange :
    acceptSnapshot { service := "svc", session := "s", subject := some "alice", token := some "t0" }
      { session := "s", generation := 0, minToken := none }
      ⟨"svc", "e", "bob", "t1", 100, .grantShaped, []⟩ 0 .grantShaped =
    { service := "svc", session := "s", subject := some "alice", token := some "t0" } :=
  stale_subject_change_preserves_state rfl rfl (by simp) (by simp)

theorem demoDuplicateAnchorsRejected :
    Query.queryPermissionContexts demoView demoWorld ⟨"widgets.example", "alice", "etag", "tok", 100⟩
      [["a"], ["a"]] = .error .invalidArgument :=
  Query.duplicate_anchors_rejected demoView demoWorld _ [["a"], ["a"]] (by decide)

theorem demoAnchorOpacity (base rest : Disclosure.NamePath) :
    Disclosure.resolveAnchor (fun _ => false) (fun _ => some ["x"]) (fun _ _ => true) base rest =
      Disclosure.resolveAnchor (fun _ => false) (fun _ => some ["y"]) (fun _ _ => true) base rest :=
  Disclosure.anchor_opacity (fun _ => false) (fun _ => some ["x"]) (fun _ => some ["y"])
    (fun _ _ => true) (fun _ _ => true) (by intro p hp; simp at hp) rest base

theorem demoWidenNameOutsidePatterns :
    widenName ⟨"k", ["different"], [[.lit "widgets", .var "w"]], 1, some []⟩ = none :=
  widenName_outside_patterns ⟨"k", ["different"], [[.lit "widgets", .var "w"]], 1, some []⟩
    (by intro p hp; simp at hp; subst hp; decide)

theorem demoInvalidSelectorFailsClosed :
    rulesFromGrants demoDescriptor [{ site := .serviceRoot, effect := .permit, selectors := [] }] = none :=
  invalid_selector_fails_closed (g := { site := .serviceRoot, effect := .permit, selectors := [] })
    (List.mem_singleton_self _) (by decide)

theorem demoUnknownFaultFailsClosed (mode : Authority) :
    ({ path := [], keys := ["k"], effect := .forbid, mayError := true } : Rule).grants {} = false ∧
      ({ path := [], keys := ["k"], effect := .forbid, mayError := true } : Rule).blocks mode {} =
        (({ path := [], keys := ["k"], effect := .forbid, mayError := true } : Rule).effect == .forbid) :=
  Rule.unknown_fault_fails_closed mode rfl rfl

theorem demoReadMethodsEffectIndependent :
    let revised : Descriptor :=
      { demoDescriptor with methods := demoDescriptor.methods.map fun m => { m with effect := MethodEffect.readOnly } }
    (revised.readMethods "demo.example/Config" "get").map (fun (m, target) => (m.name, target)) =
      (demoDescriptor.readMethods "demo.example/Config" "get").map (fun (m, target) => (m.name, target)) :=
  readMethods_effect_independent demoDescriptor (fun _ => MethodEffect.readOnly) "demo.example/Config" "get"

theorem demoGrantPolicyMonotoneIff (facts : Path → Facts) :
    let allowed := fun x => (rulesFromGrants demoDescriptor [] none).map
      (fun rs => decide .failClosed (facts x) rs "configs.get" x) = some .allow
    DownwardMonotone (demoDescriptor.domain "configs.get") allowed ↔
      ∀ s, Domain.contains (demoDescriptor.domain "configs.get") s →
        (allowed s ↔ UniversalAt (demoDescriptor.domain "configs.get") allowed s) :=
  grant_policy_monotone_iff_universal demoDescriptor [] none "configs.get" .failClosed facts

theorem demoEffectiveMaskOneofSibling :
    oneofSibling.path ∈ FieldGuards.effectiveMask oneofFields (some ["plan.personal"]) none false :=
  FieldGuards.effectiveMask_oneof_sibling (fs := oneofFields) (arm := oneofArm) (sibling := oneofSibling)
    (mask := some ["plan.personal"]) (pop := none) (upsert := false)
    (by simp [oneofFields]) (by simp [oneofFields]) rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem demoUniformPolicyDenial :
    decide .failClosed ({} : Facts) [{ path := [], keys := ["a.get"], effect := .forbid }]
      "a.get" ["a", "b"] = .deny :=
  uniform_policy_denial_sound (resources := [[.lit "a", .var "x"]])
    (rules := [{ path := [], keys := ["a.get"], effect := .forbid }]) (key := "a.get")
    (domain := [[.lit "a", .var "x"]]) (opts := { mode := .failClosed }) (x := ["a", "b"])
    (by decide) (by decide) (row := {})

theorem demoUniformPolicyAllow :
    decide .failClosed ({} : Facts) [{ path := [], keys := ["a.get"], effect := .permit }]
      "a.get" ["a", "b"] = .allow :=
  uniform_policy_allow_sound (resources := [[.lit "a", .var "x"]])
    (rules := [{ path := [], keys := ["a.get"], effect := .permit }]) (key := "a.get")
    (domain := [[.lit "a", .var "x"]]) (opts := { mode := .failClosed }) (x := ["a", "b"])
    (by decide) (by decide) (by decide) (row := {})

def allowReply : SnapshotReply :=
  ⟨"widgets.example", "etag", "alice", "tok", 100, .grantShaped,
    [⟨[], [⟨"widgets.get", .allow, [], []⟩], none, some [[]]⟩]⟩

def scopeStart : ClientState := { service := "widgets.example", session := "s" }
def scopeTicket : SnapshotTicket := { session := "s", generation := 0, minToken := none }

theorem scopeAccept : snapshotAction scopeStart scopeTicket allowReply 0 .grantShaped ≠ .discard := by
  rw [show snapshotAction scopeStart scopeTicket allowReply 0 .grantShaped = .reset from by
    simp [snapshotAction, scopeStart, scopeTicket, allowReply, SnapshotReply.uniqueContexts]
    decide]
  intro h
  cases h

theorem scopeCovers :
    ((Frame.mk (scopeStart.serial + 1) allowReply).selectContexts demoKeys
      (reachesScope [[.lit "widgets", .var "w"]] ["widgets"])).isEmpty = false := by
  decide

theorem demoScopeNoResurrection :
    ∀ f, scopeWinner (acceptSnapshot scopeStart scopeTicket allowReply 0 .grantShaped).history
        demoKeys [[.lit "widgets", .var "w"]] ["widgets"] = some f →
      0 + 1 ≤ f.serial :=
  scope_no_resurrection scopeStart scopeTicket allowReply 0 .grantShaped demoKeys
    [[.lit "widgets", .var "w"]] ["widgets"] scopeAccept scopeCovers []

/-! ## Instances of the projection and query theorems -/

def absorbParent : Claim := ⟨"widgets.get", .allow, [], [["widgets", "w1"]]⟩
def absorbChild : Claim := ⟨"widgets.get", .allow, ["widgets", "w1"], []⟩
def absorbCells : List Claim := [absorbParent, absorbChild]

theorem absorbParent_wellFormed : absorbParent.WellFormed := by
  unfold Claim.WellFormed
  change (∀ h ∈ absorbParent.holes, absorbParent.path <+: h ∧ absorbParent.path ≠ h) ∧
    (∀ x ∈ absorbParent.holes, ∀ y ∈ absorbParent.holes, x <+: y → x = y)
  simp [absorbParent]

theorem demoSameKindChildrenAbsorbed :
    ∀ c ∈ absorbCells, c.key = absorbParent.key → c.kind = absorbParent.kind →
      c.path ∈ absorbParent.holes → c ∉ mergeAt .scopedClaims absorbParent.path absorbCells :=
  (all_same_kind_children_absorbed .scopedClaims absorbParent.path absorbCells absorbParent
    (by simp [absorbCells]) absorbParent_wellFormed (by decide) (Or.inl rfl)).2

theorem demoResponsePrivateForbidAbsent (stamp : Query.Stamp) :
    Query.queryPermissionContexts demoView demoWorld stamp [] =
      Query.queryPermissionContexts demoView { demoWorld with rules := demoWorld.rules ++
        [{ path := [], keys := ["widgets.get"], effect := .forbid, hidden := true }] } stamp [] :=
  Query.response_private_forbid_absent demoView demoWorld stamp [] "widgets.get" []
    demoValidMappings rfl (by decide)
    (by intro anchor member; simp [Query.resolveNames] at member)

/-! ## A two-resource descriptor

The minimal descriptor extended with a second, disjoint resource type. -/

def gadgetResource : ResourceDecl :=
  { resourceType := "min.example/Gadget", plural := some "gadgets", patterns := [[.lit "gadgets", .var "g"]], protoMessage := none }

def twoResourceDescriptor : Descriptor :=
  { Minimal.descriptor with
    resources := Minimal.descriptor.resources ++ [gadgetResource],
    resourceSources := some [("min.example/Thing", false), ("min.example/Gadget", false)] }

theorem twoResourceDescriptor_wellFormed : twoResourceDescriptor.WellFormed := by
  unfold Descriptor.WellFormed
  decide

theorem demoDistinctResourcesDisjoint :
    Pattern.overlaps [.lit "things", .var "t"] [.lit "gadgets", .var "g"] = false :=
  Descriptor.distinct_resources_disjoint twoResourceDescriptor_wellFormed
    (r := ⟨"min.example/Thing", some "things", [[.lit "things", .var "t"]], none⟩)
    (s := gadgetResource) (a := [.lit "things", .var "t"]) (b := [.lit "gadgets", .var "g"])
    (left := by simp [twoResourceDescriptor, Minimal.descriptor, Minimal.resource, Minimal.pattern, gadgetResource])
    (right := by simp [twoResourceDescriptor])
    (distinct := by decide)
    (fromLeft := by simp) (fromRight := by simp [gadgetResource])

/-! ## A singleton-bearing resource catalog

Four resource types: a collection, a sibling collection, a singleton under the
first collection, and a longer collection pattern that shares the singleton's
prefix. The descriptor is still valid. -/

namespace Single

def thingPattern : Pattern := [.lit "things", .var "t"]
def gadgetPattern : Pattern := [.lit "gadgets", .var "g"]
def settingPattern : Pattern := [.lit "things", .var "t", .lit "settings"]
def collectorPattern : Pattern := [.lit "things", .var "t", .lit "gadgets", .var "c"]

def thingRes : ResourceDecl := { resourceType := "min.example/Thing", plural := some "things", patterns := [thingPattern] }
def gadgetRes : ResourceDecl := { resourceType := "min.example/Gadget", plural := some "gadgets", patterns := [gadgetPattern] }
def settingRes : ResourceDecl := { resourceType := "min.example/Setting", plural := some "settings", patterns := [settingPattern] }
def collectorRes : ResourceDecl := { resourceType := "min.example/Collector", plural := some "collectors", patterns := [collectorPattern] }

def source : PartialSource :=
  { standard := some false, handlerPolicy := some "p", failedRequests := some false,
    clientStreaming := some false, serverStreaming := some false, explicitRequirements := some false,
    imported := some false }

def method : MethodDecl :=
  { name := "M", disposition := .handlerPolicy, effect := .readOnly, requirements := [],
    partialSource := some source, handlerPolicy := some "p", requestFields := some [], noSideEffects := true }

def sourceMethod : SourceMethod :=
  { serviceIndex := 0, required := false, imported := false, hasAuthorization := true, unimplemented := false,
    standard := false, requirements := none, handlerPolicy := some "p", response := none, importSignature := none }

def descriptor : Descriptor :=
  { service := "min.example", resources := [thingRes, gadgetRes, settingRes, collectorRes],
    methods := [method],
    resourceSources := some [("min.example/Thing", false), ("min.example/Gadget", false),
      ("min.example/Setting", false), ("min.example/Collector", false)],
    guardSources := some [], fieldGuardsEnabled := false, rejectUnhandledFieldGuards := false,
    declaredMethods := some [("M", MethodDeclarations.sources [sourceMethod])] }

theorem descriptor_wellFormed : descriptor.WellFormed := by
  unfold Descriptor.WellFormed
  decide

theorem demoSingletonNotCollection :
    Pattern.reach collectorPattern ["things", "t1", "settings"] = false :=
  Descriptor.singleton_not_collection descriptor_wellFormed
    (p := settingPattern) (q := collectorPattern) (last := "settings")
    (hp := List.mem_flatMap.mpr ⟨settingRes, by simp [descriptor], by simp [settingRes]⟩)
    (hq := List.mem_flatMap.mpr ⟨collectorRes, by simp [descriptor], by simp [collectorRes]⟩)
    (singleton := rfl) (hm := by decide) (longer := by decide)

end Single

/-! ## More theorem instances

Each applies a major theorem to a concrete, inhabited premise bundle. -/

theorem demoEvaluateScopeSound (mode : Authority) (facts : Path → Facts) :
    let e := evaluateScope demoProducedState demoKeys "widgets.get" ["widgets"] 0
    (e.result = .allow → ∃ token, e.token = some token ∧
      ∀ x, Domain.contains [[.lit "widgets", .var "w"]] x → ["widgets"] <+: x →
        decide mode (facts x) (demoProducedState.policyAt demoPolicy token) "widgets.get" x = .allow) ∧
    (e.result = .deny → ∃ token x, e.token = some token ∧
      Domain.contains [[.lit "widgets", .var "w"]] x ∧ ["widgets"] <+: x ∧
        decide mode (facts x) (demoProducedState.policyAt demoPolicy token) "widgets.get" x = .deny) :=
  evaluateScope_sound demoPolicy demoProducedState_origin
    (known := by simp [demoKeys, KeyDomains.lookup])
    (valid := by
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      subst hp
      decide) mode facts

def pureDescriptor : Descriptor :=
  { service := "", resources := [], methods := [Minimal.method],
    resourceSources := some [], guardSources := some [], fieldGuardsEnabled := false,
    rejectUnhandledFieldGuards := false,
    declaredMethods := some [("M", MethodDeclarations.sources [Minimal.sourceMethod])] }

theorem pureDescriptor_wellFormed : pureDescriptor.WellFormed := by
  unfold Descriptor.WellFormed
  decide

theorem demoNamelessPureHandlerPolicy :
    pureDescriptor.pureHandlerPolicy = true ∧ pureDescriptor.requirements = [] :=
  Descriptor.nameless_pure_handler_policy pureDescriptor_wellFormed rfl

/-! ## Placeholder

Each applies a major theorem to a concrete, inhabited premise bundle. -/

theorem demoCompleteRoot :
    demoRootReply.reply.service.isEmpty = false ∧ demoRootReply.descendantsOmitted = false ∧
      demoRootReply.contextsSent = 1 ∧ demoRootReply.reply.profile = .grantShaped ∧
      0 < demoRootReply.reply.expires ∧
      ∃ c, demoRootReply.reply.contexts = [c] ∧ c.anchor = [] :=
  RootReply.complete_root demoRootReply_complete

def refreshState : RootClient :=
  { service := "widgets.example", session := "s", pending := some 1, loadedEtag := some "old" }
def refreshTicket : RootTicket := ⟨"s", 1, none⟩

theorem demoRefreshOnEtagChange :
    refreshState.refreshDescriptors demoKeys refreshTicket demoRootReply 0 = true ∧
      (refreshState.receive demoKeys refreshTicket demoRootReply 0).lastEtag = some "etag" :=
  root_refresh_on_etag_change (s := refreshState) (t := refreshTicket) (r := demoRootReply) (now := 0)
    (etag := "old") ⟨rfl, rfl⟩ demoRootReply_complete rfl (by simp [demoRootReply])

theorem demoRootTraceFresh (keys : KeyDomains) (events : List RootEvent) :
    RootFresh { service := "svc", session := "s" }
      (runRoot keys { service := "svc", session := "s" } events) :=
  root_trace_fresh rfl keys events

def badBinding : PolicyBinding :=
  { scope := .collection [], recipient := .subject "alice", keys := [] }

theorem demoRejectedCommitRetainsStore :
    Minimal.store.commit [PolicyEdit.rules [badBinding]] = Minimal.store :=
  rejected_commit_retains_store Minimal.store [PolicyEdit.rules [badBinding]] (by decide)

theorem demoReachableAsWrittenRules (subject : String) :
    let current := Minimal.store.run []
    current.nameResolver.rulesAllowed (current.catalog.flatMap (·.patterns))
      (current.rulesFor subject) = true :=
  reachable_as_written_rules Minimal.store_admissible [] subject

theorem demoReachableNoPrivateObstruction (subject key : String) (anchor : Path) (opts : ProjectOptions) :
    ((Minimal.store.run []).rulesFor subject).any
      (privateObstruction ((Minimal.store.run []).projectionOptions subject anchor key opts) key anchor) = false :=
  reachable_no_private_obstruction Minimal.store_admissible [] subject key anchor opts
    (by simp [PolicyStore.nonprojecting, PolicyStore.run, Minimal.store])

theorem demoMonotoneIff :
    DownwardMonotone [[.lit "widgets", .var "w"]] (AdditiveAllow [GrantSite.serviceRoot]) ↔
      ∀ s, Domain.contains [[.lit "widgets", .var "w"]] s = true →
        (AdditiveAllow [GrantSite.serviceRoot] s ↔
          UniversalAt [[.lit "widgets", .var "w"]] (AdditiveAllow [GrantSite.serviceRoot]) s) :=
  monotone_iff_pointwise_universal _ _

theorem demoScopedDecisionMonotone :
    DownwardMonotone (demoDescriptor.domain demoDirectRequirement.key)
      (fun x => scopedDecision demoDescriptor [] [demoGrant] demoDirectRequirement x = true) :=
  scoped_decision_monotone demoDirectRequirement_member demoDirectGrants_accepts

theorem demoProjectedOfferSound (service session : String) (policy : PolicyHistory)
    (events : List ProjectionEvent) (ceiling : Ceiling) (rs : List ActiveRequirement) (now : Nat)
    (mode : Authority) (facts : Path → Facts) :
    let s := projectedTrace service session policy demoKeys events
    (offer s demoKeys ceiling rs now = .allow → RequestAllowed s demoKeys ceiling rs now policy mode facts) ∧
    (offer s demoKeys ceiling rs now = .deny → RequestDenied s demoKeys ceiling rs now policy mode facts) :=
  projected_offer_sound service session demoKeys policy events ceiling rs now mode facts demoKeys_valid

/-! ## Instances of the client ordering theorems -/

theorem intersectingCovers :
    ((Frame.mk (scopeStart.serial + 1) allowReply).intersecting demoKeys ["widgets"]).isEmpty = false := by
  decide

theorem demoCoveringReplyEstablishesFloor :
    SelectionFloor (scopeStart.serial + 1) demoKeys ["widgets"]
      (acceptSnapshot scopeStart scopeTicket allowReply 0 .grantShaped) :=
  covering_reply_establishes_floor scopeStart scopeTicket allowReply 0 .grantShaped demoKeys ["widgets"]
    scopeAccept intersectingCovers

theorem demoEvaluateOfferState :
    (evaluate offerState offerKeys "widgets.get" ["widgets", "w1"] 0).result = .allow := by
  decide

theorem demoNoResurrectedAllow :
    ∃ f, (0 : Nat) ≤ f.serial ∧ winner offerState.history offerKeys ["widgets", "w1"] = some f ∧
      (evaluate offerState offerKeys "widgets.get" ["widgets", "w1"] 0).token = some f.reply.token :=
  no_resurrected_allow (demoSelectionFloor offerKeys ["widgets", "w1"] offerState) [] demoEvaluateOfferState

def allowRootReply : RootReply := ⟨allowReply, false, 1⟩

def rootTicket : RootTicket := ⟨"s", 1, none⟩

def rootTraceStart : RootClient := { service := "widgets.example", session := "s" }

theorem demoRootTraceAllows :
    (runRoot demoKeys rootTraceStart
      [RootEvent.dispatch, RootEvent.receive rootTicket allowRootReply 0]).evaluate
        demoKeys "widgets.get" ["widgets", "w1"] 0 = .allow := by
  decide

theorem demoRootNoResurrection :
    ∃ f, (runRoot demoKeys rootTraceStart
        [RootEvent.dispatch, RootEvent.receive rootTicket allowRootReply 0]).active = some f ∧
      rootTraceStart.generation < f.serial :=
  root_no_resurrection (s := rootTraceStart) (keys := demoKeys) (key := "widgets.get")
    (q := ["widgets", "w1"]) rfl
    (fun now => by
      rw [root_cleared_unloaded rfl demoKeys "widgets.get" ["widgets", "w1"] now]
      intro h
      cases h)
    [RootEvent.dispatch, RootEvent.receive rootTicket allowRootReply 0] demoRootTraceAllows

theorem demoScopeConflictSurvivesExpiry (now : Nat) (maximum : Option Profile := some .scopedClaims) :
    (evaluateScope conflictState conflictKeys "widgets.get" ["widgets", "w2"] now maximum).result = .unloaded :=
  scope_conflict_survives_expiry (d := [[.lit "widgets", .var "w"]]) (scope := ["widgets", "w2"])
    (f := conflictFrame) (known := rfl) (wins := by decide) (conflict := by decide) now maximum

theorem demoConflictSurvivesExpiry (now : Nat) (maximum : Option Profile := some .scopedClaims) :
    (evaluate conflictState conflictKeys "widgets.get" ["widgets", "w2"] now maximum).result = .unloaded :=
  conflict_survives_expiry (s := conflictState) (keys := conflictKeys) (key := "widgets.get")
    (q := ["widgets", "w2"]) (d := [[.lit "widgets", .var "w"]]) (f := conflictFrame)
    (known := rfl) (wins := by decide) (conflict := by decide) now maximum

theorem demoDirectGrantsRejectsCeilingAbove :
    directGrants demoDescriptor [scopedCeiling] [ceilingGrant] = none :=
  directGrants_rejects_ceiling_above (member := List.mem_singleton_self _)
    (ceiling := List.mem_singleton_self _) (above := by
      have h1 : ceilingGrant.site.path = [] := rfl
      have h2 : scopedCeiling.site.path = ["configs", "c"] := rfl
      simp [strictDescendant, h1, h2])
    demoDirectRequirement_member (selected := by decide)
    (reaches := by
      rw [Descriptor.trie_reaches_iff]
      exact ⟨[.lit "configs", .var "_"], by decide, by decide⟩)
    (removed := by decide)

theorem demoNaiveScopedCeilingUnsound :
    decideGrants demoDescriptor ([ceilingGrant].map (narrowGrant [scopedCeiling]))
        demoDirectRequirement ["configs", "c"] = true ∧
      scopedDecision demoDescriptor [scopedCeiling] [ceilingGrant]
        demoDirectRequirement ["configs", "c"] = false :=
  naive_scoped_ceiling_unsound (valid := by decide)
    (permits := by intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl)
    (member := List.mem_singleton_self _) (ceiling := List.mem_singleton_self _)
    (above := List.nil_prefix) (selected := by decide) (removed := by decide)
    (below := List.prefix_rfl)

theorem demoAllowBeforeRowSound (fallback : Facts) :
    decide .failClosed (ServerOptions.available {} ["a", "x"] fallback)
      [{ path := [], keys := ["a.get"], effect := .permit }] "a.get" ["a", "x"] = .allow :=
  allow_before_row_sound (rules := [{ path := [], keys := ["a.get"], effect := .permit }])
    (k := "a.get") (p := ["a", "x"]) (opts := {}) (fallback := fallback) (by decide)

theorem demoDirectClaimSound (mode : Authority) (facts : Facts) :
    decide mode facts [{ path := [], keys := ["widgets.get"], effect := .permit }]
      "widgets.get" ["widgets", "w1"] = .allow :=
  direct_claim_sound (rules := [{ path := [], keys := ["widgets.get"], effect := .permit }])
    (by decide) (by decide)
    (key := "widgets.get") (anchor := []) (d := [[.lit "widgets", .var "w"]])
    (c := ⟨"widgets.get", .allow, [], []⟩) (t := ["widgets", "w1"])
    (hc := by simp [directClaims, directScope, Pattern.reach, Pattern.consume])
    (below := List.nil_prefix) (ok := by decide) mode facts

def demoBinding : TargetBinding :=
  ⟨"widgets.get", ["widgets", "w1"], [[.lit "widgets", .var "w"]], 2, some []⟩

theorem demoWidenNameContainsCanonical :
    Domain.contains (candidates [[.lit "widgets", .var "w"]] ["widgets", "w1"])
      (["widgets", "w1"].take demoBinding.targetLength) = true :=
  widenName_contains_canonical (b := demoBinding) (q := ["widgets", "w1"])
    (dom := [[.lit "widgets", .var "_"]]) (canonical := ["widgets", "w1"])
    (by decide) ⟨[], rfl, rfl, fun i _ => Or.inr rfl⟩
    ⟨[.lit "widgets", .var "w"], List.mem_singleton_self _, by decide, by decide⟩

theorem demoDeniedBindingQuery :
    (["widgets", "w1"] : Path) = demoBinding.source.take demoBinding.targetLength :=
  denied_binding_query (b := demoBinding) (s := denyState) (keys := offerKeys) (now := 0) (q := ["widgets", "w1"])
    (by decide) (by decide)

def demoTargetBinding : TargetBinding :=
  ⟨"configs.get", ["configs", "c1"], [[.lit "configs", .var "config"]], 2, some []⟩

def demoTarget : Nat × TargetBinding := (0, demoTargetBinding)

def demoBoundRequirement : BoundRequirement :=
  { decl := demoDirectRequirement
    targets := [demoTarget]
    unboundItems := []
    wildcard := .concrete }

def diagPredicate (k : String) : Option Bool :=
  if k == "owner" then some true else if k == "classified" then some true else none

def diagFacts : Facts := { predicate := diagPredicate }

def diagOpts : ServerOptions := { factsOf := some (fun _ => diagFacts) }

def diagRules : List Rule :=
  [{ path := [], keys := ["configs.get"], effect := .permit, pred := some "owner" },
   { path := [], keys := ["configs.get"], effect := .forbid, pred := some "classified" }]

def diagPair : Pattern × Pattern := ([.lit "things", .lit "t1"], [.lit "things"])

def nmPlanDiag : ResourceLookupPlan :=
  { method := nmPlan.method, primary := nmPlan.primary, field := nmPlan.field,
    supplied := ["other"], requirements := [demoBoundRequirement], resource := nmPlan.resource,
    catalog := nmPlan.catalog, pairs := [diagPair], indirect := false, upsert := false }

theorem demoInconclusiveLookupDiagnostic :
    ∃ denied, (selectResourceRows nmPlanDiag diagOpts {} = none ∧
        absentFailure demoDescriptor diagRules diagOpts {} nmPlanDiag = some denied) ∧
      completeResourceLookup demoDescriptor Lean.Json.null diagRules {} diagOpts nmPlanDiag =
        nmPlanDiag.denial demoDescriptor diagOpts denied := by
  have selection : selectResourceRows nmPlanDiag diagOpts {} = none := by decide
  obtain ⟨denied, absent⟩ : ∃ denied, absentFailure demoDescriptor diagRules diagOpts {} nmPlanDiag = some denied :=
    ⟨_, rfl⟩
  exact ⟨denied, ⟨selection, absent⟩,
    inconclusive_lookup_diagnostic (pre := by decide) (failure := Or.inl ⟨selection, absent⟩)⟩

def nmPlanReq : ResourceLookupPlan := { nmPlan with requirements := [demoBoundRequirement] }

theorem demoLookupPreflightDenial :
    ∃ entry ∈ lookupTargets nmPlanReq.requirements, ∀ request store,
      completeResourceLookup demoDescriptor request [] store { ceiling := some [] } nmPlanReq =
        nmPlanReq.denial demoDescriptor { ceiling := some [] } entry :=
  lookup_preflight_denial (d := demoDescriptor) (rules := []) (opts := { ceiling := some [] })
    (p := nmPlanReq) (r := demoDirectRequirement) (t := demoTargetBinding)
    (by simp [nmPlanReq, lookupTargets, demoBoundRequirement, demoTarget])
    (Or.inl (by decide))

theorem demoCheckTargetRowComplete :
    checkTarget demoDescriptor [{ path := [], keys := ["configs.get"], effect := .permit }]
        demoBoundRequirement ["configs", "c1"] { factsOf := some (fun _ => {}) } = .ok [] := by
  have cap : Ceiling.permits (none : Ceiling) demoBoundRequirement.decl.info = true := by decide
  have concrete : (["configs", "c1"] : Path).contains "-" = false := by decide
  have deny : policyDeniesBeforeRow [{ path := [], keys := ["configs.get"], effect := .permit }]
      demoBoundRequirement.decl.key ["configs", "c1"] { factsOf := some (fun _ => {}) } = false := by decide
  have failed : attributeReadFailed [{ path := [], keys := ["configs.get"], effect := .permit }]
      demoBoundRequirement.decl.key ["configs", "c1"] { factsOf := some (fun _ => {}) } = false := by decide
  have okay : allowed [{ path := [], keys := ["configs.get"], effect := .permit }]
      demoBoundRequirement.decl ["configs", "c1"] { factsOf := some (fun _ => {}) } = true := by decide
  unfold checkTarget
  rw [ite_eq_right (by simp [cap])]
  rw [ite_eq_right (by simp)]
  rw [ite_eq_right (by simp [deny])]
  rw [ite_eq_right (by simp [failed])]
  rw [ite_eq_left (by simp [okay])]
  rfl

theorem demoCheckTargetFailedRead :
    let opts : ServerOptions := { mode := .failClosed, factsOf := some (fun _ => {}), rowReadFailed := fun _ => true }
    checkTarget demoDescriptor
      [{ path := [], keys := ["configs.get"], effect := .permit, pred := some "owner" }]
      demoBoundRequirement ["configs", "c1"] opts = .error "SERVER_FAULT" := by
  intro opts
  apply checkTarget_failed_read (concrete := by decide) (permitted := by decide)
    (possible := by decide) (failed := by decide)

theorem demoPhaseDenialPrecedesRows (rules : List Rule) (opts : ServerOptions)
    (refused : policyDeniesBeforeRow rules "configs.get" ["configs", "c1"] opts = true) :
    checkBindings demoDescriptor rules opts [demoBoundRequirement] = .error "POLICY" :=
  phase_denial_precedes_rows (rs := [demoBoundRequirement]) (r := demoBoundRequirement) (item := demoTarget)
    (by decide) (List.mem_singleton_self _) (List.mem_singleton_self _) (by decide) refused

theorem demoPartitionTotal (rules : List Rule) (key : String) :
    ∃ c ∈ partition rules key [[]], c.covers [] = true :=
  partition_total rules key [[]] (p := []) (t := []) (List.mem_singleton_self _) List.nil_prefix

theorem demoPartitionClassifies :
    ∃ c ∈ partition ([] : List Rule) "k" (bounds [] "k" [] [[.lit "a", .var "x"]]),
      c.covers ["a", "b"] = true ∧ c.key = "k" ∧
        c.kind = classify (([] : List Rule).filter (applies "k" ["a", "b"])) := by
  let c : Claim := ⟨"k", classify [], [], []⟩
  have hc : c ∈ partition [] "k" (bounds [] "k" [] [[.lit "a", .var "x"]]) := by
    decide
  have ht : c.covers ["a", "b"] = true := by simp [c, Claim.covers]
  have hd : Domain.contains [[.lit "a", .var "x"]] ["a", "b"] = true := by decide
  obtain ⟨hk, hkind⟩ := partition_classifies hc ht hd
  exact ⟨c, hc, ht, hk, hkind⟩

theorem demoPartitionInherits :
    ([] : List Rule).filter (applies "k" ([] : Path)) =
      ([] : List Rule).filter (applies "k" ["a", "b"]) :=
  partition_inherits (rules := []) (key := "k") (anchor := []) (domain := [[.lit "a", .var "x"]])
    (c := ⟨"k", classify [], [], []⟩) (t := ["a", "b"]) (by decide) (by simp [Claim.covers]) (by decide)

def batchItem : Requirement :=
  { key := "widgets.get", info := ⟨"w.example/Widget", "get", .read, false⟩,
    patterns := [[.lit "widgets", .var "w"]] }

def batchMethod : MethodDecl :=
  { name := "BatchGetWidgets", disposition := .requirements, effect := .readOnly,
    requirements := [], batchItemBinding := some batchItem, batchParentType := some "w.example/Widget",
    batchLevel := ["parent"], requestFields := some [("parent", "childType:w.example/Widget")] }

def partialSourceDef : PartialSource :=
  { standard := some false, failedRequests := some false, clientStreaming := some false,
    serverStreaming := some false, imported := some false,
    mode := some (.name "PARTIAL_SUCCESS_ALWAYS"), response := some "Operation" }

def partialItem : Requirement := { batchItem with perItem := true, field := some "names[]" }

def partialMethod : MethodDecl :=
  { name := "BatchGetWidgets", disposition := .requirements, effect := .readOnly,
    requirements := [partialItem], partialSource := some partialSourceDef, partialSuccess := .always }

def partialDescriptor : Descriptor :=
  { service := "w.example", resources := [], methods := [partialMethod] }

def partialRequest : Lean.Json :=
  Lean.Json.mkObj [("names[]", Lean.Json.arr #[Lean.Json.arr #[.str "widgets", .str "w1"],
    Lean.Json.arr #[.str "widgets", .str "w2"]])]

def partialRule : List Rule := [{ path := [], keys := ["widgets.get"], effect := .permit }]

theorem demoAuthorizeRequestPartialProceed :
    let out := authorizeRequest partialDescriptor "BatchGetWidgets" partialRequest partialRule
      { handlerResolvesResiduals := true }
    out.decision = "PROCEED" ∧ out.residuals.any (·.kind == "PARTIAL_BATCH") :=
  authorizeRequest_partial_proceed rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by
      have empty : serverBindings partialDescriptor partialMethod partialRequest
          { handlerResolvesResiduals := true } false = [] := rfl
      rw [empty]
      intro r hr
      cases hr)

def batchDescriptor : Descriptor :=
  { service := "w.example", resources := [], methods := [batchMethod] }

theorem demoDecideRequestAtomicBatch :
    decideRequest batchDescriptor "BatchGetWidgets" (Lean.Json.null) [] {} =
      (if batchRequestStatus batchDescriptor "BatchGetWidgets" (Lean.Json.null) [] {} == .ok
        then "ALLOW" else "DENY") :=
  decideRequest_atomic_batch (d := batchDescriptor) (name := "BatchGetWidgets")
    (request := (Lean.Json.null)) (rules := []) (opts := {}) (m := batchMethod)
    rfl rfl (by rfl) (by rfl) (by decide) (by decide)

theorem demoDeclaredBatchParent :
    "childType:w.example/Widget" = "childType:" ++ batchItem.info.resourceType ∧
      batchMethod.batchParentType = some batchItem.info.resourceType ∧
        "parent" ∈ batchMethod.batchLevel :=
  MethodDecl.declared_batch_parent (m := batchMethod) (item := batchItem)
    (fields := [("parent", "childType:w.example/Widget")]) (kind := "childType:w.example/Widget")
    rfl rfl rfl (by decide)

theorem demoOfferAllowOneSnapshot :
    ∃ token, ([offerReq].flatMap (·.targets)) ≠ [] ∧
      ∀ r ∈ [offerReq], ∀ t ∈ r.targets,
        evaluateBinding offerState offerKeys t 0 (some .scopedClaims) = ⟨.allow, some token⟩ :=
  offer_allow_one_snapshot demoOffer_allow

theorem demoMethodOfferSound (session : String) (policy : PolicyHistory) (events : List ProjectionEvent)
    (method : String) (request : Lean.Json) (now : Nat) (ceiling : Ceiling)
    (unresolved : Path → Option (List Nat)) (guards : GuardBindings) (mode : Authority) (facts : Path → Facts) :
    let keys := Minimal.descriptor.keyDomains
    let st := projectedTrace Minimal.descriptor.service session policy keys events
    let offered := offerRequest Minimal.descriptor st method request now ceiling unresolved guards
    (offered = .single .allow → ∃ m, Minimal.descriptor.method? method = some m ∧
      RequestAllowed st keys ceiling
        ((offerBindings Minimal.descriptor m request unresolved guards).map (·.forClient none)) now policy mode facts) ∧
    (offered = .single .deny → ∃ m, Minimal.descriptor.method? method = some m ∧
      RequestDenied st keys ceiling
        ((offerBindings Minimal.descriptor m request unresolved guards).map (·.forClient none)) now policy mode facts) :=
  method_offer_sound Minimal.descriptor Minimal.descriptor_wellFormed session policy events method request
    now ceiling unresolved guards mode facts

theorem demoPartialOfferSound (mode : Authority) (facts : Path → Facts) (ceiling : Ceiling)
    (operation item : List ActiveRequirement) (now : Nat) :
    let verdict := (offerPartial demoProducedState demoKeys ceiling operation [item] now).items[0]?
    (verdict = some .allow → RequestAllowed demoProducedState demoKeys ceiling (operation ++ item) now demoPolicy mode facts) ∧
    (verdict = some .deny → RequestDenied demoProducedState demoKeys ceiling operation now demoPolicy mode facts ∨
      RequestDenied demoProducedState demoKeys ceiling (operation ++ item) now demoPolicy mode facts) :=
  partial_offer_sound demoProducedState_origin demoKeys_valid mode facts ceiling operation [item] now 0 item rfl

theorem demoMinimalQueryAgreement (subject : String) (left right : Query.World) :
    Minimal.store.QueryAgreement Minimal.store subject demoView left right [] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp [Query.View.indirectAt, PolicyStore.queryView, demoView] at hp
  · intro p site target mapping
    simp [Query.View.indirectAt, PolicyStore.queryView, demoView] at site
  · intro p site target mapping
    simp [Query.View.indirectAt, PolicyStore.queryView, demoView] at site
  · intro anchor member k d known projecting
    simp [Query.resolveNames] at member

theorem demoAdmissibleResponsePrivateTwins (stamp : Query.Stamp) :
    Minimal.store.query demoView demoWorld stamp [] =
      Minimal.store.query demoView { demoWorld with rules :=
        [{ path := [], keys := [], effect := .forbid }] } stamp [] :=
  admissible_response_private_twins Minimal.store_admissible Minimal.store_admissible stamp
    (demoMinimalQueryAgreement stamp.subject _ _)

theorem demoReachableResponsePrivateTwins (stamp : Query.Stamp) :
    Minimal.store.query demoView demoWorld stamp [] =
      Minimal.store.query demoView { demoWorld with rules := [] } stamp [] :=
  reachable_response_private_twins Minimal.store_admissible Minimal.store_admissible [] [] stamp
    (demoMinimalQueryAgreement stamp.subject _ _)

/-! ## One certificate

Conjoining the witnesses makes the inhabited precondition classes auditable in
one place: a change that breaks any of them breaks this theorem. -/

structure Witnessed : Prop where
  wellFormed : Minimal.descriptor.WellFormed
  admissible : Minimal.store.admissible = true
  keyDomains : ValidKeyDomains demoKeys
  claim : demoClaim.WellFormed
  context : contextValid demoKeys .grantShaped demoContext = true
  rootReply : demoRootReply.complete demoKeys "widgets.example" 0 = true
  canonicalFields : GroupedReply.CanonicalFields demoResponse
  produced : ProducedState demoPolicy demoKeys demoProducedState
  mappings : Query.ValidMappings demoView demoWorld
  agreement : demoStore.QueryAgreement demoStore "alice" demoView demoWorld demoWorld []
  completeAuthorization : (⟨"PROCEED", none, none, [], none⟩ : Authorization).complete = true
  rootFresh : RootFresh freshBase freshNext
  offerAllow : offer offerState offerKeys none [offerReq] 0 = .allow
  offerDeny : offer denyState offerKeys none [offerReq] 0 = .deny
  requestAllowed : RequestAllowed offerState offerKeys none [offerReq] 0 demoAllowPolicy .failClosed demoFacts
  requestDenied : RequestDenied offerState offerKeys (some []) [offerReq] 0 demoAllowPolicy .failClosed demoFacts
  directGrantsAccepted : directGrants demoDescriptor [] [demoGrant] = some [demoGrant]
  servedLater : demoFloorRevision.le (fun _ => 0) demoRevision
  monotone : DownwardMonotone [[.lit "widgets", .var "w"]] (AdditiveAllow [GrantSite.serviceRoot])
  factsExtends : Facts.Extends ({} : Facts) {}
  nameable : Nameable ({} : PolicyStore) "alice" []
  floor : SelectionFloor 0 demoKeys [] { service := "", session := "" }

theorem witnessed_preconditions : Witnessed :=
  ⟨Minimal.descriptor_wellFormed, Minimal.store_admissible, demoKeys_valid, demoClaim_wellFormed,
   demoContext_valid, demoRootReply_complete, demoCanonicalFields, demoProducedState_origin,
   demoValidMappings, demoQueryAgreement, demoAuthorization_complete, demoRootFresh,
   demoOffer_allow, demoOffer_deny, demoRequestAllowed, demoRequestDenied,
   demoDirectGrants_accepts, demoServedLater, demoDownwardMonotone, demoFactsExtends {},
   demoNameable {} "alice", demoSelectionFloor demoKeys [] { service := "", session := "" }⟩

end Authz.Inhabitation
