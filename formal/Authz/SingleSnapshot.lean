import Authz.SnapshotOrder

/-! Single-Snapshot Client (§4.4): one service-root query in flight, one active
snapshot replaced whole, a retained session token floor (`lastToken`), and
descriptor ETag tracking (`loadedEtag`/`lastEtag`). -/
namespace Authz

/-- A decoded reply to a service-root query, with the number of contexts the server
sent and whether any of them set `descendants_omitted`. -/
structure RootReply where
  reply : SnapshotReply
  descendantsOmitted : Bool := false
  contextsSent : Nat := 1
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

/-- What the client saved when it sent a query. The floor echoes the retained `lastToken`. -/
structure RootTicket where
  session : String
  generation : Nat
  minToken : Option String := none
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

/-- `generation` is the client-local dispatch counter; `pending` names the only
request whose reply can be accepted. The active frame's serial is the generation
of the request that fetched it. `lastToken` stays retained across `PERMISSION_DENIED`,
incomplete replies, and expiry so fenced replicas cannot roll back revocations, and
clears only on `signIn`. `loadedEtag` records the descriptors/manifest ETag currently
loaded for the service and is preserved across sign-ins. -/
structure RootClient where
  service : String
  session : String
  generation : Nat := 0
  pending : Option Nat := none
  active : Option Frame := none
  lastToken : Option String := none
  loadedEtag : Option String := none
  lastEtag : Option String := none
  deriving DecidableEq, Repr, Lean.FromJson, Lean.ToJson

/-- Each dispatch supersedes whatever request is still in flight and echoes `lastToken`. -/
def RootClient.dispatch (s : RootClient) : RootClient × RootTicket :=
  let g := s.generation + 1
  ({ s with generation := g, pending := some g }, ⟨s.session, g, s.lastToken⟩)

/-- A usable reply is one complete, unexpired Grant-Shaped snapshot of the service root. -/
def RootReply.complete (keys : KeyDomains) (service : String) (now : Nat) (r : RootReply) : Bool :=
  !r.reply.service.isEmpty && r.reply.service == service && !r.reply.descriptorEtag.isEmpty && !r.reply.subject.isEmpty &&
    !r.reply.token.isEmpty && now < r.reply.expires && r.reply.profile == .grantShaped &&
    !r.descendantsOmitted && r.contextsSent == 1 && r.reply.uniqueContexts &&
    match r.reply.contexts with
    | [c] => c.anchor.isEmpty && contextValid keys .grantShaped c
    | _ => false

/-- What completeness demands: non-empty matching service, nothing omitted, exactly one
context sent and kept, at the service root, Grant-Shaped, and unexpired. -/
theorem RootReply.complete_root {keys : KeyDomains} {service : String} {now : Nat} {r : RootReply}
    (h : r.complete keys service now = true) :
    r.reply.service.isEmpty = false ∧ r.descendantsOmitted = false ∧ r.contextsSent = 1 ∧
      r.reply.profile = .grantShaped ∧ now < r.reply.expires ∧
      ∃ c, r.reply.contexts = [c] ∧ c.anchor = [] := by
  unfold RootReply.complete at h
  split at h
  · rename_i c contexts
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_iff] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.1.1.1.2, h.1.1.1.1.1.2, c, contexts, h.2.1⟩
  · simp at h

/-- Whether accepting `r` signals a descriptor or interpretation-manifest refresh (§3.7, §4.2). -/
def RootClient.refreshDescriptors (s : RootClient) (keys : KeyDomains) (t : RootTicket) (r : RootReply) (now : Nat) : Bool :=
  t.session == s.session && s.pending == some t.generation && r.complete keys s.service now &&
    s.loadedEtag.any (· != r.reply.descriptorEtag)

/-- The reply to the live request replaces the active snapshot and updates `lastToken`
and descriptor ETags, or clears `active` (preserving `lastToken` and ETags) when it is
not a complete root snapshot. Every other reply is discarded. -/
def RootClient.receive (s : RootClient) (keys : KeyDomains) (t : RootTicket) (r : RootReply) (now : Nat) : RootClient :=
  if t.session != s.session || s.pending != some t.generation then s
  else if r.complete keys s.service now then
    { s with pending := none,
             active := some ⟨t.generation, r.reply⟩,
             lastToken := some r.reply.token,
             loadedEtag := s.loadedEtag.or (some r.reply.descriptorEtag),
             lastEtag := some r.reply.descriptorEtag }
  else { s with pending := none, active := none }

/-- An authoritative `PERMISSION_DENIED` evicts the active snapshot and abandons the
request in flight, while retaining `lastToken` so the follow-up refresh fences lagging replicas. -/
def RootClient.denied (s : RootClient) : RootClient := { s with pending := none, active := none }

/-- A sign-in change clears active state and `lastToken`, abandons any request in flight,
and keeps `generation` monotonic and `loadedEtag` intact for the service. -/
def RootClient.signIn (s : RootClient) (session : String) : RootClient :=
  { service := s.service, session, generation := s.generation, loadedEtag := s.loadedEtag }

inductive RootEvent where
  | dispatch
  | receive (ticket : RootTicket) (reply : RootReply) (now : Nat)
  | denied
  | signIn (session : String)
  deriving Repr, Lean.FromJson, Lean.ToJson

def RootEvent.apply (keys : KeyDomains) (s : RootClient) : RootEvent → RootClient
  | .dispatch => s.dispatch.1
  | .receive t r n => s.receive keys t r n
  | .denied => s.denied
  | .signIn session => s.signIn session

def runRoot (keys : KeyDomains) (s : RootClient) (events : List RootEvent) : RootClient :=
  events.foldl (RootEvent.apply keys) s

/-- The §4.4 evaluator sees the active snapshot while it is live and nothing after. -/
def RootClient.view (s : RootClient) (now : Nat) : ClientState :=
  { service := s.service, session := s.session, serial := (s.active.map (·.serial)).getD 0,
    subject := s.active.map (·.reply.subject), token := s.active.map (·.reply.token),
    history := s.active.toList.filter (now < ·.reply.expires) }

def RootClient.evaluate (s : RootClient) (keys : KeyDomains) (key : String) (q : Path) (now : Nat) : Verdict :=
  (Authz.evaluate (s.view now) keys key q now (some .grantShaped)).result

def RootClient.offer (s : RootClient) (keys : KeyDomains) (ceiling : Ceiling)
    (requirements : List ActiveRequirement) (now : Nat) : Verdict :=
  Authz.offer (s.view now) keys ceiling requirements now (some .grantShaped)

theorem RootClient.view_single (s : RootClient) (now : Nat) : (s.view now).history.length ≤ 1 := by
  cases h : s.active <;> simp [RootClient.view, h, List.filter_cons] <;> split <;> simp

/-- A reply for another sign-in, a superseded request, or a request already
answered or abandoned changes nothing. -/
theorem root_superseded_discard {s : RootClient} {t : RootTicket}
    (stale : t.session ≠ s.session ∨ s.pending ≠ some t.generation) (keys r now) :
    s.receive keys t r now = s := by
  rcases stale with h | h <;> simp [RootClient.receive, h]

/-- A reply to the live request that is not one complete root snapshot clears the
active snapshot: descendants omitted, another anchor, a second context, a higher
profile, or a malformed or expired envelope. -/
theorem root_incomplete_clears {s : RootClient} {keys : KeyDomains} {t : RootTicket} {r : RootReply} {now : Nat}
    (live : t.session = s.session ∧ s.pending = some t.generation) (bad : r.complete keys s.service now = false) :
    (s.receive keys t r now).active = none ∧ (s.receive keys t r now).pending = none := by
  simp [RootClient.receive, live.1, live.2, bad]

private theorem evaluate_empty {s : ClientState} (h : s.history = []) (keys key q now maximum) :
    (Authz.evaluate s keys key q now maximum).result = .unloaded := by
  simp only [Authz.evaluate, h, winner, List.find?_nil]
  split <;> simp_all

/-- Without a live active snapshot nothing is offered. -/
theorem root_cleared_unloaded {s : RootClient} (h : s.active = none) (keys key q now) :
    s.evaluate keys key q now = .unloaded :=
  evaluate_empty (by simp [RootClient.view, h]) keys key q now _

/-- An expired snapshot is evicted: no older frame exists to fall back to. -/
theorem root_expired_unloaded {s : RootClient} {f : Frame} {now : Nat}
    (h : s.active = some f) (expired : f.reply.expires ≤ now) (keys key q) :
    s.evaluate keys key q now = .unloaded :=
  evaluate_empty (by simp [RootClient.view, h, Nat.not_lt.mpr expired]) keys key q now _

private theorem evaluate_history {a b : ClientState} (same : a.history = b.history) (keys key q now maximum) :
    Authz.evaluate a keys key q now maximum = Authz.evaluate b keys key q now maximum := by
  simp only [Authz.evaluate, same]

theorem RootClient.evaluate_active {s s' : RootClient} (same : s.active = s'.active) (keys key q now) :
    s.evaluate keys key q now = s'.evaluate keys key q now := by
  unfold RootClient.evaluate
  exact congrArg Evidence.result
    (evaluate_history (a := s.view now) (b := s'.view now) (by simp [RootClient.view, same]) keys key q now _)

/-- Relative to a base state: the generation never decreases, any request in flight
was dispatched after the base, and the active snapshot is the base's, none, or one
fetched by a request dispatched after the base. -/
def RootFresh (base s : RootClient) : Prop :=
  base.generation ≤ s.generation ∧ (∀ p, s.pending = some p → base.generation < p) ∧
    (s.active = base.active ∨ s.active = none ∨ ∃ f, s.active = some f ∧ base.generation < f.serial)

theorem root_dispatch_uses_lastToken (s : RootClient) :
    (s.dispatch).2.minToken = s.lastToken := rfl

theorem root_floor_retained_on_denied (s : RootClient) :
    s.denied.lastToken = s.lastToken := rfl

theorem root_floor_retained_on_incomplete {s : RootClient} {keys : KeyDomains} {t : RootTicket} {r : RootReply} {now : Nat}
    (live : t.session = s.session ∧ s.pending = some t.generation) (bad : r.complete keys s.service now = false) :
    (s.receive keys t r now).lastToken = s.lastToken := by
  simp [RootClient.receive, live.1, live.2, bad]

theorem root_floor_cleared_on_signIn (s : RootClient) (session : String) :
    (s.signIn session).lastToken = none := rfl

theorem root_refresh_on_etag_change {s : RootClient} {keys : KeyDomains} {t : RootTicket} {r : RootReply} {now : Nat} {etag : String}
    (live : t.session = s.session ∧ s.pending = some t.generation) (ok : r.complete keys s.service now = true)
    (loaded : s.loadedEtag = some etag) (changed : etag ≠ r.reply.descriptorEtag) :
    s.refreshDescriptors keys t r now = true ∧ (s.receive keys t r now).lastEtag = some r.reply.descriptorEtag := by
  simp [RootClient.refreshDescriptors, RootClient.receive, live.1, live.2, ok, loaded, changed]

private theorem rootFresh_step {base s : RootClient} (h : RootFresh base s) (keys : KeyDomains) (e : RootEvent) :
    RootFresh base (e.apply keys s) := by
  obtain ⟨gen, pend, act⟩ := h
  cases e with
  | dispatch =>
    refine ⟨Nat.le_succ_of_le gen, ?_, act⟩
    intro p hp
    simp [RootEvent.apply, RootClient.dispatch] at hp
    omega
  | receive t r n =>
    simp only [RootEvent.apply, RootClient.receive]
    split
    · exact ⟨gen, pend, act⟩
    · rename_i ok
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at ok
      split
      · exact ⟨gen, by simp, Or.inr (Or.inr ⟨_, rfl, pend _ ok.2⟩)⟩
      · exact ⟨gen, by simp, Or.inr (Or.inl rfl)⟩
  | denied => exact ⟨gen, by simp [RootEvent.apply, RootClient.denied], Or.inr (Or.inl rfl)⟩
  | signIn session => exact ⟨gen, by simp [RootEvent.apply, RootClient.signIn], Or.inr (Or.inl rfl)⟩

private theorem rootFresh_trace {base s : RootClient} (h : RootFresh base s) (keys : KeyDomains)
    (events : List RootEvent) : RootFresh base (events.foldl (RootEvent.apply keys) s) := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (rootFresh_step h keys e)

/-- Replace-all ordering: starting from a state with no request in flight (just after
a reply is accepted or a `PERMISSION_DENIED` eviction), every later active snapshot
is that state's own, none, or fetched by a request dispatched afterwards. -/
theorem root_trace_fresh {s : RootClient} (idle : s.pending = none) (keys : KeyDomains) (events : List RootEvent) :
    RootFresh s (runRoot keys s events) := by
  have start : RootFresh s s := ⟨Nat.le_refl _, by simp [idle], Or.inl rfl⟩
  exact rootFresh_trace start keys events

/-- Non-resurrection without retained history. If the client holds no request in flight
and its active snapshot never allows a key at a target (a revocation, an empty
snapshot, or none at all), any later `ALLOW` comes from a reply to a request
dispatched afterwards. An older reply can never return, and expiry never falls
back to anything. -/
theorem root_no_resurrection {s : RootClient} (idle : s.pending = none) {keys : KeyDomains} {key : String} {q : Path}
    (revoked : ∀ now, s.evaluate keys key q now ≠ .allow) (events : List RootEvent) {now : Nat}
    (allowed : (runRoot keys s events).evaluate keys key q now = .allow) :
    ∃ f, (runRoot keys s events).active = some f ∧ s.generation < f.serial := by
  obtain ⟨_, _, same | none | fresh⟩ := root_trace_fresh idle keys events
  · exact absurd ((RootClient.evaluate_active same keys key q now).symm.trans allowed) (revoked now)
  · rw [root_cleared_unloaded none] at allowed; cases allowed
  · exact fresh

/-- Every `ALLOW` comes from the active snapshot while it is live. -/
theorem root_allow_provenance {s : RootClient} {keys key q now} (h : s.evaluate keys key q now = .allow) :
    ∃ f, s.active = some f ∧ now < f.reply.expires ∧ winner [f] keys q = some f := by
  obtain ⟨f, wins, _⟩ := evaluated_provenance h
  have mem := List.mem_of_find?_eq_some wins
  cases ha : s.active with
  | none => simp [RootClient.view, ha] at mem
  | some g =>
    by_cases live : now < g.reply.expires
    · simp only [RootClient.view, ha, Option.toList_some, List.filter_cons, List.filter_nil, live,
        decide_true, ↓reduceIte, List.mem_singleton] at mem wins
      subst mem
      exact ⟨f, rfl, live, wins⟩
    · simp [RootClient.view, ha, live] at mem

/-- A concrete request is offered only from the active snapshot while it is live. -/
theorem root_offer_provenance {s : RootClient} {keys ceiling rs now} (h : s.offer keys ceiling rs now = .allow) :
    ∃ f, s.active = some f ∧ now < f.reply.expires := by
  obtain ⟨_, nonempty, all⟩ := offer_allow_one_snapshot h
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨r, hr, tr⟩ := List.mem_flatMap.mp ht
  have evidence := all r hr t tr
  unfold evaluateBinding at evidence
  split at evidence
  · cases evidence
  · rename_i q _
    simp only at evidence
    have base : (Authz.evaluate (s.view now) keys t.key q now (some .grantShaped)).result = .allow := by
      split at evidence
      · simp at evidence
      · rw [evidence]
    obtain ⟨f, wins, rest⟩ := root_allow_provenance (s := s) (now := now) base
    exact ⟨f, wins, rest.1⟩

/-- A server reply conforms to a Single-Snapshot dispatch ticket when its token encodes
a revision and honors the sent `min_snapshot_token` floor (with external authority
retirement witnessed by `rank`, matching `Authz.ConformingReply`). -/
def RootConformingReply (rank : String → Nat) (t : RootTicket) (r : SnapshotReply) : Prop :=
  ∃ server : RevisionServer, decodeSnapshotToken r.token = some server.revision ∧
    ∀ floorToken, t.minToken = some floorToken →
      ∃ floor, decodeSnapshotToken floorToken = some floor ∧ server.serves floor ∧
        (floor.authority ≠ server.revision.authority → rank floor.authority < rank server.revision.authority)

/-- Within one sign-in, `lastToken` stays at or above `rev`, and `active` is either
unchanged from `base`, cleared, or a snapshot decoded at or above `rev`. -/
structure RootRevisionBarrier (rank : String → Nat) (rev : Revision) (base s : RootClient) : Prop where
  token : ∃ tok parsed, s.lastToken = some tok ∧ decodeSnapshotToken tok = some parsed ∧ rev.le rank parsed
  active : s.active = base.active ∨ s.active = none ∨
    ∃ f parsed, s.active = some f ∧ decodeSnapshotToken f.reply.token = some parsed ∧ rev.le rank parsed

private theorem rootRevisionBarrier_step {rank rev keys} {base s : RootClient}
    (h : RootRevisionBarrier rank rev base s) (e : RootEvent)
    (conforming : match e with
      | .dispatch | .denied => True
      | .signIn _ => False
      | .receive t r _ =>
        t.session = s.session → s.pending = some t.generation →
          t.minToken = s.lastToken ∧ RootConformingReply rank t r.reply) :
    RootRevisionBarrier rank rev base (e.apply keys s) := by
  cases e with
  | dispatch => exact ⟨h.token, h.active⟩
  | denied => exact ⟨h.token, Or.inr (Or.inl rfl)⟩
  | signIn _ => exact False.elim conforming
  | receive t r now =>
    simp only [RootEvent.apply, RootClient.receive]
    split
    · exact h
    · rename_i ok
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at ok
      obtain ⟨sent, server, produces, floors⟩ := conforming ok.1 ok.2
      obtain ⟨tok, old, cur, dec, lower⟩ := h.token
      obtain ⟨fl, decFl, served, fenced⟩ := floors tok (sent.trans cur)
      have eqFl : old = fl := Option.some.inj (dec.symm.trans decFl)
      have ordered : rev.le rank server.revision := Revision.le_trans lower (eqFl ▸ served_later served fenced)
      split
      · exact ⟨⟨r.reply.token, server.revision, rfl, produces, ordered⟩,
          Or.inr (Or.inr ⟨⟨t.generation, r.reply⟩, server.revision, rfl, produces, ordered⟩)⟩
      · exact ⟨h.token, Or.inr (Or.inl rfl)⟩

/-- A fenced Single-Snapshot trace within one sign-in: arbitrary dispatches,
`PERMISSION_DENIED` evictions, and replies where every live receive carries the
client's retained `lastToken` floor and a conforming fenced server reply. -/
def RootFencedTrace (rank : String → Nat) (keys : KeyDomains) : RootClient → List RootEvent → Prop
  | _, [] => True
  | s, e :: es =>
    (match e with
     | .dispatch | .denied => True
     | .signIn _ => False
     | .receive t r _ =>
       t.session = s.session → s.pending = some t.generation →
         t.minToken = s.lastToken ∧ RootConformingReply rank t r.reply) ∧
    RootFencedTrace rank keys (e.apply keys s) es

private theorem rootRevisionBarrier_trace {rank rev keys} {base s : RootClient}
    (h : RootRevisionBarrier rank rev base s) (events : List RootEvent)
    (fenced : RootFencedTrace rank keys s events) :
    RootRevisionBarrier rank rev base (runRoot keys s events) := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (rootRevisionBarrier_step h e fenced.1) fenced.2

/-- Non-rollback against fenced replicas across `PERMISSION_DENIED`, incomplete replies,
and expiry: once `lastToken` holds revision `rev` and `s` withholds `key` at `q`, every
later `ALLOW` in a fenced trace comes from an active snapshot at revision `rev` or newer. -/
theorem root_fenced_no_rollback {rank keys key q now tok rev} {s : RootClient}
    (last : s.lastToken = some tok) (decoded : decodeSnapshotToken tok = some rev)
    (revoked : ∀ t, s.evaluate keys key q t ≠ .allow)
    (events : List RootEvent) (fenced : RootFencedTrace rank keys s events)
    (allowed : (runRoot keys s events).evaluate keys key q now = .allow) :
    ∃ f parsed, (runRoot keys s events).active = some f ∧
      decodeSnapshotToken f.reply.token = some parsed ∧ rev.le rank parsed := by
  have start : RootRevisionBarrier rank rev s s :=
    ⟨⟨tok, rev, last, decoded, Revision.le_refl ..⟩, Or.inl rfl⟩
  obtain ⟨_, same | none | fresh⟩ := rootRevisionBarrier_trace start events fenced
  · exact absurd ((RootClient.evaluate_active same keys key q now).symm.trans allowed) (revoked now)
  · rw [root_cleared_unloaded none] at allowed; cases allowed
  · exact fresh

end Authz
